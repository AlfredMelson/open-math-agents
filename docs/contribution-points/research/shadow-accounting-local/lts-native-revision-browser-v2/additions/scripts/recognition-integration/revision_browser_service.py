"""Expose the actual PostgreSQL revision test through the existing authenticated reader.
No alternate scoring, API mock, synthetic browser response, or production connection.
"""
import argparse, os, secrets
from pathlib import Path
from continuous_browser_service import LiveScenario, ROOT
from continuous_browser_control import publish_file, require
from revision_browser_control import RevisionControl, snapshot

class RevisionLive(LiveScenario):
    def stage(self,reader,pub,model,records,work):
        status,body=reader.read('/recognition/v1/records?view=list&limit=1')
        require(status==200 and body['schema']=='lts.recognition.public.v3','Expected actual available v3 record cut')
        actual,audit=model.snapshot();require(actual==records,'Publication head changed before browser observation')
        payload=snapshot(self.control.stage+1,actual,body['cut'],audit,work)
        self._serve(reader);self.control.announce(payload)
        if payload['stage']==1:publish_file(self.args.token_file,reader.token+b'\n')
        print(f"Actual revision browser stage {payload['stage']}: {payload['recordCount']} current heads, {payload['totalMinor']} minor units, epoch {payload['cut']['epoch']}",flush=True)
        self.wait(pub)
    def withdrawn(self,reader):
        status,body=reader.read('/recognition/v1/records?view=list&limit=1')
        require(status==503 and body['status']=='unavailable','Actual database withdrawal did not withhold the reader')
        self._serve(reader);self.control.announce({'stage':7,'status':'withdrawn','earned':False});self.wait()

def main():
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('token-file','scratch','pg-bin','node','control-dir'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--port',type=int,required=True);args=p.parse_args();require(1024<=args.port<=65535,'Invalid local reader port')
    args.scratch.mkdir(mode=0o700)
    os.environ['CPV1_PG_BINDIR']=str(args.pg_bin);os.environ['LTS_EXPANSION_PG_SCRATCH']=str(args.scratch);os.environ['PATH']=str(args.node.parent)+os.pathsep+os.defpath
    from test_recognition_revision_publication_postgres import RevisionPublicationPostgres
    class Case(RevisionPublicationPostgres):
        def scenario(self):
            data=super().scenario();self.work=data[2]['original']['workId'];return data
        def publish(self,pub,model,want_minor,want_count):
            reader,records=super().publish(pub,model,want_minor,want_count);self.last_reader=reader
            live.stage(reader,pub,model,records,self.work);return reader,records
    Case.setUpClass();require(Case.node.resolve()==args.node.resolve(),'Node runtime changed')
    case=Case('test_native_head_revisions_across_successor_and_reversal');case.native_browser_token=secrets.token_hex(32)
    control=RevisionControl(args.control_dir);live=RevisionLive(args,control)
    try:
        case.test_native_head_revisions_across_successor_and_reversal();live.withdrawn(case.last_reader)
        if not case.doCleanups():raise RuntimeError('Private PostgreSQL cleanup failed')
        control.finish()
    finally:
        try:
            if not case.doCleanups():raise RuntimeError('Private PostgreSQL cleanup failed')
        finally:live.close()
if __name__=='__main__':main()
