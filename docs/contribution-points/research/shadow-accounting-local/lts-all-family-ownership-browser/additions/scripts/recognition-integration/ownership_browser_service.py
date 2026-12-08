"""Actual qualified 059 database lifecycle, paused at real certified and withdrawn reads."""
from pathlib import Path
import argparse, contextlib, json, os, secrets, sys, tempfile, time, traceback
from datetime import datetime, timezone
from unittest.mock import patch
from continuous_browser_service import LiveScenario, ROOT
from ownership_browser_control import Control, snapshot, require, publish_file

MODEL_PATHS=('lib/recognition/read-model.ts','lib/recognition/expansion/marginal-public-read.ts')

def verified_prepare(prepare,root):
    """Run the exact inherited model patch on original bytes, compare built inputs.
    The actual site is already built from those inputs. Never bypass model tests.
    """
    source=json.loads((root/'scripts/recognition-integration/ownership-browser-originals.json').read_text())
    require(set(source)==set(MODEL_PATHS),'Wrong original model membership')
    with tempfile.TemporaryDirectory(prefix='ownership-model-check-') as tmp:
        copy=Path(tmp)
        for rel in MODEL_PATHS:
            p=copy/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(source[rel])
        prepare(copy)
        for rel in MODEL_PATHS:require((copy/rel).read_bytes()==(root/rel).read_bytes(),'Built model differs from qualified exact patch: '+rel)

class Live(LiveScenario):
    def wait_boundary(self,deadline,serve=False):
        while not self.stopped:
            if time.monotonic()>=deadline:raise TimeoutError('Ownership browser boundary expired (no certificate renewal)')
            if self.control.poll():return
            if serve:self.server.handle_request()
            else:time.sleep(.1)
        raise InterruptedError('Local ownership browser service stopped')
    def certified(self,reader,plan,audit):
        status,body=reader.read('/recognition/v1/records?view=list&limit=1')
        require(status==200 and body['schema']=='lts.recognition.public.v4' and body['records']==plan['records'][:1],'Expected real exact native certified record')
        payload=snapshot(plan['records'],body['cut'],audit)
        expires=datetime.fromisoformat(body['cut']['expiresAt'].replace('Z','+00:00'))
        remaining=(expires-datetime.now(timezone.utc)).total_seconds();require(remaining>30,'Insufficient remaining certificate lifetime for browser rehearsal')
        self.certificate_expires=expires
        self._serve(reader);self.control.announce(payload)
        print('OWNERSHIP_BROWSER_CERTIFIED '+json.dumps({'records':52,'corrected':4,'currentShares':104,'totalMinor':20130,'remainingCertificateSeconds':remaining,'earned':False}),flush=True)
        self.wait_boundary(time.monotonic()+remaining,serve=True)
    def withdrawn(self,reader):
        require(datetime.now(timezone.utc)<self.certificate_expires,'Withdrawal occurred after certificate expiry; cannot qualify withdrawal separately')
        code,body=reader.read('/recognition/v1/records?view=list&limit=1');require(code==503 and body=={'status':'unavailable'},'Actual database withdrawal did not withhold native read')
        self.control.announce({'stage':2,'status':'withdrawn','earned':False});print('OWNERSHIP_BROWSER_WITHDRAWN',flush=True)
        self.wait_boundary(time.monotonic()+120,serve=True)

def main():
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('token-file','scratch','pg-bin','node','control-dir'):p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--port',type=int,required=True);args=p.parse_args();require(1024<=args.port<=65535,'Invalid local reader port')
    args.scratch.mkdir(mode=0o700)
    os.environ['CPV1_PG_BINDIR']=str(args.pg_bin);os.environ['LTS_EXPANSION_PG_SCRATCH']=str(args.scratch);os.environ['PATH']=str(args.node.parent)+os.pathsep+os.defpath
    control=Control(args.control_dir);live=Live(args,control);token=secrets.token_hex(32).encode()
    # Site preparation consumes the random token but cannot read any award yet.
    # Start the actual database only after the isolated site is built and ready.
    try:
        publish_file(args.token_file,token+b'\n')
        with (control.path/'service.log').open('x') as log, contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
            try:
                live.wait_boundary(time.monotonic()+900)
                from test_recognition_ownership_native_release_postgres import NativeReleasePostgres, rr, prepare
                original_prepare=prepare.prepare
                class Case(NativeReleasePostgres):
                    def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
                        a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
                        if label=='settled':
                            moves,activity,balances,heads=rr.independent_journal(ex)
                            self.release_reader.token=token
                            live.certified(self.release_reader,self.stage_plan,{'movements':len(moves),'totalMinor':sum(balances.values()),'balances':balances,'earned':False})
                        return a,b,ex
                Case.setUpClass();require(Case.node.resolve()==args.node.resolve(),'Node runtime changed')
                case=Case('test_all_family_originals_and_protected_legacy_cross_successor')
                try:
                    with patch.object(prepare,'prepare',side_effect=lambda root:verified_prepare(original_prepare,Path(root))):
                        case.test_all_family_originals_and_protected_legacy_cross_successor()
                    live.withdrawn(case.release_reader)
                finally:
                    if not case.doCleanups():raise RuntimeError('Private PostgreSQL cleanup failed')
                control.finish()
            except BaseException:
                traceback.print_exc(file=log);log.flush();publish_file(control.path/'failed.json','{"status":"failed"}\n');raise
    finally:live.close()

if __name__=='__main__':main()
