"""Actual PostgreSQL 16 original settlement + read-only correction preparation.
Inherit exactly the existing live settlement test, and add an independently
reconciled nonposting audit at the fully settled stage. No new SQL is installed.
"""
from pathlib import Path
import json,tempfile,unittest
import test_recognition_all_family_settlement_postgres as settled
import test_recognition_unified_postgres as old
import test_recognition_overlap_postgres as overlap
import test_recognition_legacy_bridge_postgres as legacy
import journal_reconcile as jr
import all_family_correction_preflight as af

class CorrectionPreflightPostgres(settled.AllFamilySettlementPostgres):
    def audit(self,db,chain,pins,expected,marginal,posted,authorized,label):
        a,b,ex=super().audit(db,chain,pins,expected,marginal,posted,authorized,label)
        if label!='settled':return a,b,ex
        entries=[e for c in chain for e in overlap.rows(c)]
        opening=af.opening_items(entries,expected,ex)
        self.assertEqual(len(opening['items']),52);self.assertEqual(opening['totalMinor'],20130);self.assertEqual(opening['balances'],a['balances'])
        # Select one original from each family for a first ownership correction.
        # Synthetic recipient IDs must be unused in this exact opening ledger.
        owners=[f'github:{i}' for i in range(999001,999020) if f'github:{i}' not in opening['balances']][:2];self.assertEqual(len(owners),2)
        req=[]
        for p in af.FAMILIES:
            items=sorted((r for r in opening['items'].values() if r['head']['purposeId']==p),key=lambda r:r['head']['workId'])
            self.assertTrue(items);req.append({**items[0],'beneficiaries':owners})
        before=legacy.owner_sql(db,f'select {settled.W}.strict_journal_digest()')
        with tempfile.TemporaryDirectory(dir=db.path) as d:
            f=Path(d)/'requests.json';f.write_text(jr.canonical(req));plans=old.cli(self.node,'tests/fixtures/recognition-ownership-correction-preflight.mjs',f)
        r=af.simulate(opening,req,plans)
        self.assertEqual((r['correctedWorks'],r['unchangedWorks'],r['totalMinor']),(4,48,20130));self.assertEqual(r['families'],sorted(af.FAMILIES));self.assertFalse(r['postingAuthorized']);self.assertEqual(r['reservationDigest'],opening['reservationDigest']);self.assertEqual(r['unitDigest'],opening['unitDigest'])
        self.assertEqual(sum(r['balances'][o] for o in owners),r['grossReattributedMinor'])
        # Independent final-head recomputation: no summing only the deltas.
        replacements={p['workId']:json.loads(p['candidateWire']) for p in r['plans']};totals={}
        for w,item in opening['items'].items():
            v=replacements.get(w,json.loads(item['originalWire']))
            for s in v['allocations']:totals[s['beneficiaryId']]=totals.get(s['beneficiaryId'],0)+s['minor']
        self.assertEqual(r['balances'],totals)
        doc=jr.exact_json(marginal['wire']);effects=[v['effectDigest'] for v in doc['rows']];cascade=af.marginal_invalidation_sensitivity(marginal,{effects[0]})
        self.assertEqual([v['beforeMinor'] for v in cascade['rows']],[300,0,0,700]);self.assertEqual([v['afterMinor'] for v in cascade['rows']],[0,50,250,700]);self.assertEqual(cascade['newlyPositive'],2);self.assertFalse(cascade['postingAuthorized'])
        self.assertEqual(legacy.owner_sql(db,f'select {settled.W}.strict_journal_digest()'),before);self.assertEqual(settled.stable(overlap.export(db)),settled.stable(ex));self.assertEqual(self.legacy_audit(db),b)
        print('ALL_FAMILY_CORRECTION_PREFLIGHT_OK '+jr.canonical({'settledOriginals':52,'preparedOwnershipOnly':4,'unchangedOriginals':48,'hypotheticalTotalMinor':20130,'grossReattributedMinor':r['grossReattributedMinor'],'originalMarginalMinor':[300,0,0,700],'counterfactualMarginalMinor':[0,50,250,700],'newlyPositiveMarginalRows':2,'actualRevisionMovements':0,'postingAuthorized':False,'earned':False}),flush=True)
        return a,b,ex

if __name__=='__main__':unittest.main(testRunner=unittest.TextTestRunner(verbosity=2,resultclass=old.Result))
