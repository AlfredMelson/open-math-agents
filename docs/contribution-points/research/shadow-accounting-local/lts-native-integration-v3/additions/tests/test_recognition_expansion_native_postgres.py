"""Actual frozen + expansion mixed-journal/native reader qualification.
Requires a fresh local PostgreSQL 16 cluster. Never skips or connects remotely.
"""
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from urllib.parse import urlencode
ROOT=Path(__file__).resolve().parents[1]

def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

class NativeExpansionPostgres(unittest.TestCase):
    def test_exact_mixed_journal_read_and_withdrawal(self):
        pg=os.environ.get('CPV1_PG_BINDIR');node=shutil.which('node')
        if not pg or not node or not (Path(pg)/'postgres').is_file():raise RuntimeError('NOT RUN: PostgreSQL 16 and Node 22 required')
        self.assertTrue(subprocess.run([str(Path(pg)/'postgres'),'--version'],check=True,capture_output=True,text=True).stdout.startswith('postgres (PostgreSQL) 16.'))
        self.assertNotEqual(os.getuid(),0,'Use a normal non-root local account')
        service=load('native_review_service',ROOT/'scripts/recognition-integration/review_service.py')
        from shadow_publication import quote, WRITER
        parent=Path(os.environ.get('LTS_EXPANSION_PG_SCRATCH','/tmp'))
        with tempfile.TemporaryDirectory(prefix='e-pg-native-',dir=parent) as scratch:
            with service.review_publication(Path(scratch),Path(pg),Path(node),expansion=True) as (reader,pub,records,moves):
                self.assertEqual(moves,51)
                self.assertEqual(len(records),53)
                self.assertEqual(sum(r['valuation']['amountMinor'] for r in records if r['status']=='recognized'),19430)
                result=json.loads((Path(scratch)/'expansion-native-result.json').read_text())
                self.assertEqual(result['totalMinor'],19430)
                self.assertEqual(len(result['directCategories']),50)
                self.assertEqual(set(result['balances'].values()),{9715})
                self.assertTrue(result['fenced']);self.assertFalse(result['earned'])
                print('Qualified mixed fixture totals:',json.dumps(result,sort_keys=True),flush=True)
                page=[];cursor=None
                while True:
                    args={'view':'list','limit':'20'}
                    if cursor:args['cursor']=cursor
                    status,payload=reader.read('/recognition/v1/records?'+urlencode(args))
                    self.assertEqual(status,200);self.assertEqual(payload['schema'],'lts.recognition.public.v3')
                    self.assertEqual(len(payload['expansionPolicies']),1);self.assertEqual(len(payload['mathematicalPolicies']),2)
                    page.extend(payload['records']);cursor=payload['nextCursor']
                    if not cursor:break
                    self.assertLessEqual(len(page),53)
                self.assertEqual({r['id']:r for r in page},{r['id']:r for r in records})
                expanded=[r for r in page if r['id'].startswith('expanded:')];self.assertEqual(len(expanded),45)
                self.assertTrue(all(any(x['label']=='Submission priority' for x in r['valuation']['explanation']) for r in expanded))
                e01=next(r for r in expanded if r['category']['id']=='E01')
                self.assertTrue(any(x['label']=='Normalized proof length' and '1118 to 878' in x['detail'] for x in e01['valuation']['explanation']))
                for r in expanded:
                    status,detail=reader.read('/recognition/v1/records?'+urlencode({'view':'work','id':r['id'],'limit':1}))
                    self.assertEqual(status,200);self.assertEqual(detail['records'],[r])
                db=pub.db;sample=expanded[0]
                # Actual SQL exact-membership guard: no new amount or target
                # may be substituted even if an otherwise valid record shape.
                def in_cut(r):
                    statement=f"select lts_recognition_records.expansion_record_in_cut({quote(json.dumps(r))}::jsonb,c) from lts_recognition_delta.cuts c where c.generation={int(pub.previous['generation'])}"
                    return db.command('lts_local_publication_owner',statement)
                self.assertEqual(in_cut(sample),'t')
                for field,value in [('targetId','wrong-target'),('earned',True),('provenance','retained'),('status','held')]:
                    r=deepcopy(sample);r[field]=value;self.assertEqual(in_cut(r),'f',field)
                for field,value in [('amountMinor',301),('resultDigest','0'*64),('policyDigest','1'*64),('ruleId','expansion-f99-v1')]:
                    r=deepcopy(sample);r['valuation'][field]=value;self.assertEqual(in_cut(r),'f',field)
                r=deepcopy(sample);r['category']['id']='F10' if r['category']['id']!='F10' else 'A02';self.assertEqual(in_cut(r),'f')
                self.assertEqual(db.psql('-c',f'select count(*) from {WRITER}.movements'),'51')
                self.assertEqual(db.psql('-c','select count(*) from lts_recognition_projection.outbox'),'51')
                # No changes: the independent mixed renewal must preserve totals.
                self.assertTrue(pub.renew())
                active=json.loads(db.call('lts_recognition_snapshot_reconciler',WRITER,'expansion_journal_export',()))['activeCut']
                self.assertEqual(db.call('lts_recognition_shadow_custodian',WRITER,'withdraw_expansion_cut',(active,)),'t')
                status,_=reader.read('/recognition/v1/records?'+urlencode({'view':'work','id':sample['id'],'limit':1}))
                self.assertEqual(status,503)
                pub.withdraw()
                self.assertEqual(reader.read('/recognition/v1/records?view=list&limit=20')[0],503)

class Result(unittest.TextTestResult):
    def addError(self,test,err):
        super().addError(test,err)
        if isinstance(err[1],subprocess.CalledProcessError): self.stream.writeln((err[1].stderr or '')[-8000:])
if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=Result))
