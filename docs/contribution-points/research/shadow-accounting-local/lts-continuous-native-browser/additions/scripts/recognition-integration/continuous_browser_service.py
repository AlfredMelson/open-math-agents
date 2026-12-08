"""Serve the actual qualified overlap PostgreSQL scenario, paused at its checked publication boundaries.
Only fixed synthetic fixture transitions are possible. No production services or credentials.
"""
from pathlib import Path
import argparse
import os
import signal
import sys
import time
from http.server import HTTPServer
from continuous_browser_control import StageControl, snapshot, require, publish_file

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'tests'))

class LiveScenario:
    def __init__(self,args,control):
        self.args=args;self.control=control;self.server=None;self.stopped=False
        signal.signal(signal.SIGTERM,self.stop);signal.signal(signal.SIGINT,self.stop)
    def stop(self,*_):self.stopped=True
    def _serve(self,reader):
        from records import handler
        # No background thread can keep reading the preceding mutable publication
        # during activation. Use the existing authenticated record HTTP handler.
        if self.server is None:
            self.server=HTTPServer(('127.0.0.1',self.args.port),handler(reader));self.server.timeout=.2
        else:self.server.RequestHandlerClass=handler(reader)
    def wait(self,publication=None):
        start=time.monotonic();renew_at=start+35
        while not self.stopped:
            if self.control.poll():return
            if time.monotonic()-start>1200:raise TimeoutError('No browser stage transition within qualification deadline')
            if publication is not None and time.monotonic()>=renew_at:
                if not publication.renew():raise RuntimeError('Independent same-scope renewal failed')
                renew_at=time.monotonic()+35
            self.server.handle_request()
        raise InterruptedError('Local browser service stopped')
    def stage(self,reader,publication,records,audit,all_ids):
        status,body=reader.read('/recognition/v1/records?view=list&limit=1')
        require(status==200 and body['schema']=='lts.recognition.public.v4','Expected actual available v4 record cut')
        payload=snapshot(self.control.stage+1,records,body['cut'],audit,all_ids)
        self._serve(reader)
        self.control.announce(payload)
        if payload['stage']==1:
            # Launcher's existing fixture-only secret handoff; browser never reads it.
            publish_file(self.args.token_file,reader.token+b'\n')
        print(f"Actual browser stage {payload['stage']}: {payload['recordCount']} movements, {payload['totalMinor']} minor units, epoch {payload['cut']['epoch']}",flush=True)
        self.wait(publication)
    def withdrawn(self,reader):
        status,body=reader.read('/recognition/v1/records?view=list&limit=1')
        require(status==503 and body['status']=='unavailable','Actual database withdrawal did not withhold the reader')
        self._serve(reader)
        self.control.announce({'stage':4,'status':'withdrawn','earned':False})
        print('Actual overlapping journal withdrawn; serving unavailable until browser verification finishes.',flush=True)
        self.wait()
    def close(self):
        if self.server:self.server.server_close()
        self.args.token_file.unlink(missing_ok=True)

def main():
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('token-file','scratch','pg-bin','node','control-dir'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--port',type=int,required=True);args=p.parse_args()
    require(1024<=args.port<=65535,'Invalid local reader port')
    args.scratch.mkdir(mode=0o700)
    os.environ['CPV1_PG_BINDIR']=str(args.pg_bin)
    os.environ['LTS_EXPANSION_PG_SCRATCH']=str(args.scratch)
    os.environ['PATH']=str(args.node.parent)+os.pathsep+os.defpath
    # The preserved test class is the exact PostgreSQL fixture. Its new optional
    # observers only pause after a previously verified state; ordinary tests do not pause.
    from test_recognition_overlap_postgres import OverlapPostgres
    OverlapPostgres.setUpClass();require(OverlapPostgres.node.resolve()==args.node.resolve(),'Node runtime changed')
    case=OverlapPostgres('test_full_mixed_native_read_across_unsettled_originals')
    control=StageControl(args.control_dir);live=LiveScenario(args,control)
    case.native_stage_observer=live.stage;case.native_withdraw_observer=live.withdrawn
    try:
        case.test_full_mixed_native_read_across_unsettled_originals()
        if not case.doCleanups():raise RuntimeError('Private PostgreSQL cleanup failed')
        control.finish()
    finally:
        try:
            if not case.doCleanups():raise RuntimeError('Private PostgreSQL cleanup failed')
        finally:live.close()

if __name__=='__main__':main()
