"""Independent nonposting audit of an all-family original settlement scenario.
The retained valuation bytes, authorized set and expected movement set are inputs,
not discovered by trusting the journal being audited. Uses integer minor units.
"""
from collections import Counter, defaultdict
import hashlib, json

FAMILIES = ('expanded-recognition-shadow', 'mathematical:verified-impact',
            'e02:checking-efficiency', 'e01:marginal-shortening-shadow')


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def values(entries, expected):
    require(isinstance(entries, list), 'invalid retained entries')
    by_digest = {}
    for e in entries:
        d = e['valuationDigest']
        require(d not in by_digest and d in expected, 'duplicate or missing retained entry')
        r = expected[d]
        raw = r['payload']
        require(hashlib.sha256(raw.encode()).hexdigest() == d, 'changed retained bytes')
        v = json.loads(raw)
        require(e['purposeId'] in FAMILIES and (v['workId'], v['purposeId'], v['policyDigest'], r['accountingDigest']) ==
                (e['workId'], e['purposeId'], e['policyDigest'], e['accountingDigest']), 'retained identity changed')
        amount = v['amountMinor']
        require(type(amount) is int and amount > 0, 'invalid original amount')
        shares = {}
        for a in v['allocations']:
            actor, minor = a['beneficiaryId'], a['minor']
            require(actor not in shares and type(minor) is int and minor > 0, 'invalid original allocation')
            shares[actor] = minor
        require(bool(shares) and sum(shares.values()) == amount, 'allocation conservation differs')
        by_digest[d] = (e['purposeId'], amount, shares)
    require(set(by_digest) == set(expected), 'retained census differs')
    return by_digest


def choose_deferred(entries, expected):
    """One original per family, keeping the 3.00 marginal predecessor posted."""
    vs = values(entries, expected)
    selected = {}
    for family in FAMILIES:
        choices = sorted(d for d, (p, amount, _) in vs.items()
                         if p == family and (p != FAMILIES[-1] or amount == 700))
        require(bool(choices), 'missing deferred family')
        selected[family] = choices[0]
    require(len(set(selected.values())) == 4, 'deferred identities overlap')
    return selected


def unique_by(rows, key, reason):
    out = {}
    for row in rows:
        k = key(row)
        require(k not in out, reason)
        out[k] = row
    return out


def preserved(before, after):
    """No predecessor reservation, unit or existing authorization can disappear or mutate."""
    for field, key in (
        ('reserved_entries', lambda r: r['valuation_digest']),
        ('reserved_units', lambda r: (r['cut_digest'], r['unit_digest'], r['valuation_digest'])),
        ('bound_authorizations', lambda r: r['authorization_id']),
    ):
        a = unique_by(before[field], key, 'duplicate old '+field)
        b = unique_by(after[field], key, 'duplicate new '+field)
        require(all(b.get(k) == v for k, v in a.items()), 'prior '+field+' changed')


def audit(entries, expected, actual, independent_replay, posted, authorized):
    vs = values(entries, expected)
    require(set(posted) <= set(authorized) <= set(vs), 'invalid expected settlement sets')
    ms = unique_by(actual['movements'], lambda r: r['valuation_digest'], 'duplicate movement')
    rs = unique_by(actual['reserved_entries'], lambda r: r['valuation_digest'], 'duplicate reservation')
    au = unique_by(actual['bound_authorizations'], lambda r: r['valuation_digest'], 'duplicate authorization for fixture')
    require(set(ms) == set(posted) and set(au) == set(authorized) and set(rs) == set(vs), 'movement, authorization or reservation census differs')
    for d, row in au.items():
        require(row['cut_digest'] == rs[d]['cut_digest'], 'authorization cut substitution')
    for d, m in ms.items():
        require(m['purpose_id'] == vs[d][0] and m['payload'] == expected[d]['payload'], 'movement purpose or bytes differ')
        require(m['authorization']['id'] == au[d]['authorization_id'], 'movement authorization substituted')
    totals = {p: 0 for p in FAMILIES}
    pending = {p: 0 for p in FAMILIES}
    balances = defaultdict(int)
    for d, (p, amount, shares) in vs.items():
        if d in posted:
            totals[p] += amount
            for actor, minor in shares.items(): balances[actor] += minor
        else:
            pending[p] += amount
    require(independent_replay['earned'] is False and independent_replay['movements'] == len(posted)
            and independent_replay['reserved'] == len(vs) and independent_replay['pending'] == len(vs)-len(posted)
            and independent_replay['totalMinor'] == sum(totals.values())
            and independent_replay['balances'] == dict(balances), 'independent journal replay differs from retained entitlement totals')
    return {'movements': len(posted), 'pending': len(vs)-len(posted), 'authorized': len(authorized),
            'postedMinorByFamily': totals, 'outstandingMinorByFamily': pending,
            'totalMinor': sum(totals.values()), 'balances': dict(sorted(balances.items())), 'earned': False}
