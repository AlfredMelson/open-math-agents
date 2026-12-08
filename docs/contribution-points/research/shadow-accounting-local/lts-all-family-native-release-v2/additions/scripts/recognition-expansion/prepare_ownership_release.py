from pathlib import Path

def replace(s,old,new):
    if s.count(old)!=1: raise ValueError('Expected unique ownership native model anchor: '+old[:100])
    return s.replace(old,new,1)

def prepare(root):
    root=Path(root);model=root/'lib/recognition/read-model.ts';marginal=root/'lib/recognition/expansion/marginal-public-read.ts'
    s=model.read_text();s='import { isOwnershipRecord, validOwnershipRecord } from "./expansion/ownership-public-read.ts";\n'+s
    s=replace(s,'  return hasValuation(value.valuation, ids, value, value.category.id, mathematicalPolicies, expansionPolicies, marginalPolicies);','  if (isOwnershipRecord(value) && !validOwnershipRecord(value)) return false;\n  return hasValuation(value.valuation, ids, value, value.category.id, mathematicalPolicies, expansionPolicies, marginalPolicies);')
    ms=marginal.read_text();ms='import { isOwnershipRecord, validOwnershipRecord } from "./ownership-public-read.ts";\n'+ms
    ms=replace(ms,'record.status !== "recognized" || record.accounting !== "disabled" ||','!((record.status === "recognized" && record.accounting === "disabled") || (record.status === "corrected" && record.accounting === "corrected" && isOwnershipRecord(record) && validOwnershipRecord(record))) ||')
    model.write_text(s);marginal.write_text(ms)
