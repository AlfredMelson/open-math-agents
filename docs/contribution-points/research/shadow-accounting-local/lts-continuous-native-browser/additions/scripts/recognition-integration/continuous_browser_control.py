"""Private fixture-only stage controller. No PID input, process discovery, or arbitrary commands."""
from pathlib import Path
import json
import os
import stat
import tempfile

STAGES = {1:(49,18830), 2:(50,19130), 3:(52,20130)}
ACTIONS = {1:'advance-successor',2:'settle-outstanding',3:'withdraw',4:'finish'}
MAX_FILE = 2*1024*1024

def require(ok, message):
    if not ok: raise ValueError(message)

def encode(value):
    return json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False)

def directory(path):
    p=Path(path)
    info=p.lstat()
    require(p.is_absolute() and p.resolve()==p and stat.S_ISDIR(info.st_mode) and info.st_uid==os.getuid() and info.st_mode&0o077==0,
            'Expected an owned, private, resolved browser-control directory')
    return p

def read_private(path,limit=MAX_FILE):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,'rb') as stream:
        info=os.fstat(stream.fileno())
        require(stat.S_ISREG(info.st_mode) and info.st_uid==os.getuid() and info.st_nlink==1 and not info.st_mode&0o077 and 0<info.st_size<=limit,
                'Unsafe stage control file')
        content=stream.read(limit+1)
        require(len(content)==info.st_size and len(content)<=limit,'Changed or oversized stage control file')
        return content

def publish_file(path, content):
    raw=content.encode('utf-8') if isinstance(content,str) else content
    require(0<len(raw)<=MAX_FILE,'Invalid stage output size')
    # A complete file becomes visible atomically, never overwriting an earlier stage.
    fd,tmp=tempfile.mkstemp(prefix='.stage-',dir=path.parent)
    try:
        with os.fdopen(fd,'wb') as stream:
            stream.write(raw);stream.flush();os.fsync(stream.fileno())
        os.link(tmp,path,follow_symlinks=False)
    finally:os.unlink(tmp)


def snapshot(stage,records,cut,audit,all_ids):
    require(stage in STAGES,'Unexpected publication stage')
    count,total=STAGES[stage]
    require(audit['movements']==count and audit['totalMinor']==total and len(records)==count,'Actual independent journal replay differs from stage expectation')
    ids=[r['id'] for r in records]
    require(len(set(ids))==count and len(all_ids)==52 and len(set(all_ids))==52 and set(ids)<=set(all_ids),'Unexpected catalogue census')
    balances={};seen=set();minor=0
    for record in records:
        v=record['valuation']; amount=v['amountMinor']
        require(record['earned'] is False and record['provenance']=='synthetic' and record['status']=='recognized' and type(amount) is int and amount>0,'Expected only recognized hypothetical records')
        require(v['resultDigest'] not in seen,'Duplicate public result')
        seen.add(v['resultDigest']);minor+=amount
        shares=v['allocations']; actors=[a['contributorId'] for a in shares]
        require(len(actors)==len(set(actors)) and set(actors)=={a['id'] for a in record['contributors']} and all(type(a['amountMinor']) is int and a['amountMinor']>0 for a in shares) and sum(a['amountMinor'] for a in shares)==amount,'Public allocation mismatch')
        for a in shares:balances[a['contributorId']]=balances.get(a['contributorId'],0)+a['amountMinor']
    require(minor==total and balances==audit['balances'],'Public record sum differs from independently replayed journal')
    require(type(cut['epoch']) is int and cut['epoch']>0 and type(cut['generation']) is int and cut['generation']>0 and len(cut['digest'])==64,'Invalid cut identity')
    return {'stage':stage,'cut':cut,'records':records,'recordCount':count,'totalMinor':total,'balances':balances,'pendingIds':sorted(set(all_ids)-set(ids)), 'earned':False}

class StageControl:
    def __init__(self,path):
        self.path=directory(path)
        require(not any(self.path.iterdir()),'Control directory is not fresh')
        self.stage=0;self.advanced=False;self.last=None

    def announce(self, payload):
        stage=payload['stage']
        require(stage==self.stage+1 and (self.stage==0 or self.advanced) and stage<=4,'Out-of-order stage acknowledgement')
        if stage<=3:
            require(payload['earned'] is False and payload['recordCount']==STAGES[stage][0] and payload['totalMinor']==STAGES[stage][1],'Wrong stage result')
            if self.last:
                require(payload['cut']['epoch']>self.last['cut']['epoch'] and payload['cut']['digest']!=self.last['cut']['digest'],'Successor did not advance publication scope')
                prior={r['id']:r for r in self.last['records']};current={r['id']:r for r in payload['records']}
                require(all(current.get(key)==value for key,value in prior.items()),'Previously posted public record changed')
            self.last=payload
        else:require(payload=={'stage':4,'status':'withdrawn','earned':False},'Invalid withdrawal acknowledgement')
        require(not any(os.path.lexists(self.path/f'{ACTIONS[i]}.request') for i in ACTIONS if i>=stage),'Premature stage request')
        publish_file(self.path/f'stage-{stage}.json',encode(payload)+'\n')
        self.stage=stage;self.advanced=False

    def poll(self):
        require(self.stage in ACTIONS,'No active qualification stage')
        require(not self.advanced,'Control request already consumed')
        require(not any(os.path.lexists(self.path/f'{ACTIONS[i]}.request') for i in ACTIONS if i>self.stage),'Out-of-order future command')
        p=self.path/f'{ACTIONS[self.stage]}.request'
        try:raw=read_private(p,64)
        except FileNotFoundError:return False
        require(raw==f'{ACTIONS[self.stage]}\n'.encode(),'Invalid qualification command')
        self.advanced=True
        return True

    def finish(self):
        require(self.stage==4 and self.advanced,'Incomplete browser qualification control sequence')
        # Called only after the actual test fixture has returned and its DB cleaned up.
        publish_file(self.path/'finished.json',encode({'status':'finished','stages':4,'earned':False})+'\n')
