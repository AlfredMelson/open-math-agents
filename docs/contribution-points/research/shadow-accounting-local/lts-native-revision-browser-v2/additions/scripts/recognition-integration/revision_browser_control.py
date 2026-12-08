"""Private, fixed synthetic revision sequence. Reuse qualified private-file primitives."""
from copy import deepcopy
import re
from continuous_browser_control import directory, read_private, publish_file, require, encode

# stage: (current original amount, total current amounts, current heads, journal movements)
STAGES = {1:(1000,1000,1,1),2:(1000,1300,2,2),3:(300,600,2,3),4:(300,600,2,4),5:(1000,1300,2,5),6:(0,300,2,6)}
ACTIONS = {1:'advance-successor',2:'settle-decrease',3:'transfer-ownership',4:'restore-amount',5:'reverse-award',6:'withdraw',7:'finish'}
SHARES = {1:[('github:101',500),('github:202',500)],2:[('github:101',500),('github:202',500)],3:[('github:101',150),('github:202',150)],4:[('github:101',300)],5:[('github:101',1000)],6:[]}
HEX = re.compile(r'[0-9a-f]{64}\Z')

def pairs(row):
    shares=row['valuation']['allocations']
    require(all(type(s['amountMinor']) is int and s['amountMinor']>0 for s in shares),'Invalid current share')
    result=sorted((s['contributorId'],s['amountMinor']) for s in shares)
    require(len({x[0] for x in result})==len(result),'Duplicate current share')
    return result

def snapshot(stage,records,cut,audit,work):
    require(stage in STAGES,'Unexpected revision browser stage')
    amount,total,count,movements=STAGES[stage]
    require(audit['earned'] is False and audit['movements']==movements and audit['totalMinor']==total and len(records)==count,'Actual independent journal replay differs from stage expectation')
    by={r['id']:r for r in records};require(len(by)==count and work in by,'Duplicate or missing head')
    head=by[work];v=head['valuation'];require(v['amountMinor']==amount and pairs(head)==SHARES[stage],'Incorrect current original allocation')
    require(head['status']==('recognized' if stage<=2 else 'corrected') and (v['band']=='reversed')==(stage==6),'Wrong head state')
    history=head['evidence'];explanation=v['explanation']
    require(len(history)==(0 if stage<=2 else stage-1),'Wrong retained history length')
    if stage>=3:
        require({a['id'] for a in head['contributors']}=={'github:101','github:202'},'Historical attribution lost')
        require(len(explanation)==stage and explanation[-1]['label']=='Point status','Wrong history explanation length')
        for i,(ev,ex) in enumerate(zip(history,explanation[:-1])):
            label='Original hypothetical award' if i==0 else f'Revision {i}'
            historic_stage=1 if i==0 else i+2
            old_amount=STAGES[historic_stage][0];share_text=', '.join(f'{a}={m//100}.{m%100:02d}' for a,m in SHARES[historic_stage]) or 'none'
            require(ex=={'label':label,'detail':f'{old_amount//100}.{old_amount%100:02d} hypothetical points; allocations: {share_text}.'},'Incorrect historical allocation')
            require(ev['label']==label and ev['url'] is None and bool(HEX.fullmatch(ev['id'])) and re.fullmatch(r'Exact movement '+ev['id']+r'; valuation [0-9a-f]{64}\.',ev['summary']),'Wrong exact history reference')
        require(len({e['id'] for e in history})==len(history) and history[-1]['summary'].endswith('valuation '+v['resultDigest']+'.'),'Missing or duplicate current history reference')
    balances={};seen=set();sum_minor=0
    for r in records:
        a=r['valuation'];n=a['amountMinor'];shares=pairs(r)
        require(r['earned'] is False and r['provenance']=='synthetic' and type(n) is int and n>=0 and sum(m for _,m in shares)==n,'Invalid public record or conservation')
        require(bool(HEX.fullmatch(a['resultDigest'])) and a['resultDigest'] not in seen,'Duplicate public result')
        seen.add(a['resultDigest']);sum_minor+=n
        require(set(x for x,_ in shares)<={x['id'] for x in r['contributors']},'Allocation outside attribution')
        if r['id']!=work:require(n==300 and r['status']=='recognized' and a['band']!='reversed','Unrelated current head changed')
        for x,m in shares:balances[x]=balances.get(x,0)+m
    require(sum_minor==total and balances==audit['balances'],'Public head sum differs from independent journal replay')
    require(type(cut['epoch']) is int and cut['epoch']>0 and type(cut['generation']) is int and cut['generation']>0 and bool(HEX.fullmatch(cut['digest'])),'Invalid cut identity')
    return {'stage':stage,'cut':cut,'records':records,'recordCount':count,'totalMinor':total,'movements':movements,'balances':balances,'workId':work,'earned':False}

class RevisionControl:
    def __init__(self,path):
        self.path=directory(path);require(not any(self.path.iterdir()),'Control directory is not fresh');self.stage=0;self.advanced=False;self.last=None
    def announce(self,payload):
        stage=payload['stage'];require(stage==self.stage+1 and (self.stage==0 or self.advanced) and stage<=7,'Out-of-order stage acknowledgement')
        if stage<=6:
            require(payload['earned'] is False and (payload['totalMinor'],payload['recordCount'],payload['movements'])==STAGES[stage][1:],'Wrong stage result')
            if self.last:
                before=self.last;require(payload['workId']==before['workId'] and payload['cut']['epoch']>before['cut']['epoch'] and payload['cut']['digest']!=before['cut']['digest'],'Successor did not advance exact scope')
                current={r['id']:r for r in payload['records']};prior={r['id']:r for r in before['records']};work=payload['workId']
                require(set(prior)<=set(current) and all(current[k]==v for k,v in prior.items() if k!=work),'Unrelated record removed or changed')
                new=current[work];old=prior[work]
                require(all(new[k]==old[k] for k in ('id','targetId','category','capturedAt')),'Original identity changed')
                if stage==2:require(new==old,'Prepared revision became visible too early')
                else:
                    require(new['valuation']['resultDigest']!=old['valuation']['resultDigest'],'New revision not visible')
                    require(new['evidence'][:len(old['evidence'])]==old['evidence'],'Existing historical reference changed')
                    if old['evidence']:require(new['valuation']['explanation'][:len(old['evidence'])]==old['valuation']['explanation'][:len(old['evidence'])],'Historical explanation changed')
            self.last=deepcopy(payload)
        else:require(payload=={'stage':7,'status':'withdrawn','earned':False},'Invalid withdrawal acknowledgement')
        require(not any((self.path/f'{ACTIONS[i]}.request').exists() or (self.path/f'{ACTIONS[i]}.request').is_symlink() for i in ACTIONS if i>=stage),'Premature stage request')
        publish_file(self.path/f'stage-{stage}.json',encode(payload)+'\n');self.stage=stage;self.advanced=False
    def poll(self):
        require(self.stage in ACTIONS and not self.advanced,'No active qualification stage')
        require(not any((self.path/f'{ACTIONS[i]}.request').exists() or (self.path/f'{ACTIONS[i]}.request').is_symlink() for i in ACTIONS if i>self.stage),'Out-of-order future command')
        try:raw=read_private(self.path/f'{ACTIONS[self.stage]}.request',64)
        except FileNotFoundError:return False
        require(raw==f'{ACTIONS[self.stage]}\n'.encode(),'Invalid qualification command');self.advanced=True;return True
    def finish(self):
        require(self.stage==7 and self.advanced,'Incomplete revision browser sequence')
        publish_file(self.path/'finished.json',encode({'status':'finished','stages':7,'earned':False})+'\n')
