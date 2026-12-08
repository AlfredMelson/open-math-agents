"""Private fixed-stage controls for the certified ownership rehearsal only."""
from pathlib import Path
from datetime import datetime, timezone
import json, os, re, stat, tempfile

MAX=2*1024*1024
ACTIONS=('start','withdraw','finish')
FAMILIES={'expanded','mathematical','e02','e01m'}
HEX=re.compile(r'[a-f0-9]{64}\Z')

def require(ok,message):
    if not ok: raise ValueError(message)

def digest(x):return isinstance(x,str) and HEX.fullmatch(x) is not None

def private_directory(path):
    p=Path(path);s=p.lstat()
    require(p.is_absolute() and p.resolve()==p and stat.S_ISDIR(s.st_mode) and s.st_uid==os.getuid() and not s.st_mode&0o077,'Expected owned resolved private control directory')
    return p

def read_private(path,limit=MAX):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,'rb') as f:
        s=os.fstat(f.fileno());require(stat.S_ISREG(s.st_mode) and s.st_uid==os.getuid() and s.st_nlink==1 and not s.st_mode&0o077 and 0<s.st_size<=limit,'Unsafe private control file')
        data=f.read(limit+1);require(len(data)==s.st_size and len(data)<=limit,'Changed private control file');return data

def publish_file(path,data):
    path=Path(path);data=data.encode() if isinstance(data,str) else data
    require(0<len(data)<=MAX,'Invalid private output size')
    fd,tmp=tempfile.mkstemp(prefix='.ownership-',dir=path.parent)
    try:
        with os.fdopen(fd,'wb') as f:f.write(data);f.flush();os.fsync(f.fileno())
        os.link(tmp,path,follow_symlinks=False)
    finally:os.unlink(tmp)

def wire(v):return json.dumps(v,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)+'\n'

def points(n):return f'{n//100}.{n%100:02d}'

def snapshot(records,cut,audit):
    """Independent census from actual settled-journal replay, not HTTP observations."""
    require(audit['earned'] is False and audit['movements']==56 and audit['totalMinor']==20130,'Unexpected independent journal replay')
    require(len(records)==52 and len({r['id'] for r in records})==52,'Wrong current record census')
    require(type(cut['epoch']) is int and cut['epoch']>0 and type(cut['generation']) is int and cut['generation']>0 and digest(cut['digest']),'Wrong certificate identity')
    require(datetime.fromisoformat(cut['expiresAt'].replace('Z','+00:00'))>datetime.now(timezone.utc),'Certificate expired')
    totals={};families=set();moves=set();results=set();corrected=0;shares_count=0;former=set();current=set()
    for r in records:
        v=r['valuation'];amount=v['amountMinor'];shares=v['allocations'];ids=[a['contributorId'] for a in shares];is_corrected=r['status']=='corrected';n=2 if is_corrected else 1
        require(r['earned'] is False and r['provenance']=='synthetic' and r['status']==('corrected' if is_corrected else 'recognized') and r['accounting']==('corrected' if is_corrected else 'disabled'),'Wrong hypothetical status')
        require(type(amount) is int and amount>0 and 1<=len(shares)<=20 and len(ids)==len(set(ids)) and ids==sorted(ids) and all(type(a['amountMinor']) is int and a['amountMinor']>0 for a in shares) and sum(a['amountMinor'] for a in shares)==amount,'Wrong current allocations')
        require([p['id'] for p in r['contributors']]==ids and all(p['handle']=='fixture-'+p['id'][7:] and p['role']=='Current synthetic beneficiary' for p in r['contributors']),'Current index differs')
        require(digest(v['resultDigest']) and v['resultDigest'] not in results and len(r['evidence'])==n and len(v['explanation'])==n+1,'Wrong history shape');results.add(v['resultDigest'])
        historical=[]
        for i,e in enumerate(r['evidence']):
            label=('Original ownership allocation','Corrected ownership allocation')[i];detail=v['explanation'][i]
            require(digest(e['id']) and e['id'] not in moves and e['label']==label and e['url'] is None and detail['label']==label,'Wrong history reference');moves.add(e['id'])
            m=re.fullmatch(r'Exact movement '+e['id']+r'; valuation ([a-f0-9]{64})\.',e['summary']);require(m is not None and (i!=n-1 or m[1]==v['resultDigest']),'Wrong historical valuation binding')
            prefix=f'{points(amount)} hypothetical points; allocations: ';text=detail['detail'];require(text.startswith(prefix) and text.endswith('.'),'Changed economic value')
            items=text[len(prefix):-1].split(', ');old={}
            for item in items:
                x=re.fullmatch(r'(github:[1-9][0-9]{0,19})=(0|[1-9][0-9]*)\.([0-9]{2})',item);require(x is not None and x[1] not in old,'Wrong historical allocation');old[x[1]]=int(x[2])*100+int(x[3])
            require(sum(old.values())==amount and all(m>0 for m in old.values()),'Nonconserving history');historical.append(old)
        wanted={a['contributorId']:a['amountMinor'] for a in shares};require(historical[-1]==wanted,'History is not current head')
        require(v['explanation'][-1]=={'label':'Point status','detail':'Synthetic shadow movement. No award was issued.'},'Earned status not hypothetical')
        if is_corrected:
            corrected+=1;family=r['id'].split(':',1)[0];require(family in FAMILIES and family not in families,'Wrong correction family census');families.add(family)
            old=set(historical[0]);new=set(ids);require(old-new and new-old,'Ownership did not change');former.update(old-new);current.update(new)
        for a in shares:totals[a['contributorId']]=totals.get(a['contributorId'],0)+a['amountMinor'];shares_count+=1
    require(corrected==4 and families==FAMILIES and len(moves)==56 and shares_count==104 and sum(totals.values())==20130 and totals==audit['balances'],'Journal, history or current index census differs')
    return {'stage':1,'cut':cut,'records':records,'recordCount':52,'corrected':4,'movements':56,'currentShares':104,'totalMinor':20130,'balances':totals,'formerActors':sorted(former),'currentActors':sorted(current),'earned':False}

class Control:
    def __init__(self,path):
        self.path=private_directory(path);require(not any(self.path.iterdir()),'Control directory not fresh');self.stage=0;self.advanced=False
    def poll(self):
        require(self.stage in range(3) and not self.advanced,'No active ownership browser transition')
        require(not any(os.path.lexists(self.path/(a+'.request')) for a in ACTIONS[self.stage+1:]),'Premature ownership browser command')
        action=ACTIONS[self.stage]
        try:raw=read_private(self.path/(action+'.request'),64)
        except FileNotFoundError:return False
        require(raw==(action+'\n').encode(),'Invalid ownership browser command');self.advanced=True;return True
    def announce(self,payload):
        require(self.stage<2 and self.advanced and payload['stage']==self.stage+1,'Out-of-order ownership browser acknowledgement')
        if self.stage==0:require(payload['earned'] is False and (payload['recordCount'],payload['corrected'],payload['movements'],payload['currentShares'],payload['totalMinor'])==(52,4,56,104,20130),'Unexpected certified ownership census')
        else:require(payload=={'stage':2,'status':'withdrawn','earned':False},'Wrong withdrawal acknowledgement')
        require(not any(os.path.lexists(self.path/(a+'.request')) for a in ACTIONS[self.stage+1:]),'Premature ownership browser command')
        publish_file(self.path/f'stage-{self.stage+1}.json',wire(payload));self.stage+=1;self.advanced=False
    def finish(self):
        require(self.stage==2 and self.advanced,'Incomplete ownership browser lifecycle');publish_file(self.path/'finished.json',wire({'status':'finished','stages':2,'earned':False}))
