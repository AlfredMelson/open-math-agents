import {createPublicKey,createPrivateKey} from 'node:crypto';
import {distinctKeys, hash, verifyReceipt, requireThat, digest, encode, hex} from './protocol.mjs';
import {DAY, ZERO, link, scopeOf} from './store.mjs';

export function health(s,deep=false) {
  // A bounded status projection, never identifiers, free text, credentials, paths or client fields.
  const totals=s.get(`SELECT count(*) AS accepted,
    SUM(j.state IS NULL OR (o.id IS NULL AND e.id IS NULL)) AS missing,
    SUM(j.state IN ('queued','checking','retry','review') AND r.received<?) AS overdue,
    SUM(j.state='review') AS review, SUM(j.state='retry') AS retry,
    SUM(j.state='checking' AND j.until_ms<=?) AS lapsed,
    SUM(j.state='invalid') AS invalid, SUM(j.state='published') AS published,
    SUM((p.id IS NOT NULL)!=(j.state='published')) AS releaseMismatch
    FROM receipts r LEFT JOIN jobs j USING(id) LEFT JOIN objects o USING(id)
    LEFT JOIN expired e USING(id) LEFT JOIN releases p USING(id)`,Date.now()-DAY,Date.now());
  const out={...totals,held:s.get('SELECT COUNT(*) AS n FROM legacy_holds').n,errors:0,deep};
  for(const key of Object.keys(out)) out[key]??=0;
  out.ready=false;
  try {
    const c=s.catalog();
    const publicFrom=k=>createPublicKey(createPrivateKey(k)).export({format:'pem',type:'spki'});
    out.ready=!!s.config.images?.length && publicFrom(s.config.signing)===c.signing &&
      publicFrom(s.config.decrypt[digest(c.encryption)])===c.encryption;
  } catch { /* a suspended or mismatched service must never report ready */ }
  if(deep) {
    let seq=0,chain=ZERO;
    s.guard();
    for(const row of s.db.prepare(`SELECT r.*,j.state,j.evidence,o.envelope,e.at AS expired
      FROM receipts r LEFT JOIN jobs j USING(id) LEFT JOIN objects o USING(id)
      LEFT JOIN expired e USING(id) ORDER BY seq`).iterate()) {
      try {
        const receipt=JSON.parse(row.receipt);
        const e=row.envelope && JSON.parse(row.envelope);
        verifyReceipt(receipt,s.catalogAt(row.catalog),s.config.root,e);
        requireThat(receipt.id===row.id && row.seq===++seq && row.seq===receipt.seq &&
          row.account===receipt.account && row.rid===receipt.receiptId && receipt.prev===chain &&
          row.problem===receipt.target.problem && row.received===receipt.received &&
          row.leaf===hash('leaf',receipt) && row.chain===link(seq,chain,row.leaf));
        requireThat(s.get('SELECT state FROM events WHERE id=? ORDER BY serial DESC LIMIT 1',row.id).state===row.state);
        if(e) {
          requireThat(!row.expired && Buffer.byteLength(encode(e))===row.bytes);
          const {files}=s.read(row.id);
          const kind=files[0].path.split('/')[0];
          requireThat(s.fingerprint(e,files)===row.fingerprint &&
            row.scope===(row.problem===null ? row.id : scopeOf(e.target,kind)));
          if(['published','verified'].includes(row.state)) {
            const evidence=JSON.parse(row.evidence);
            if(s.config.requireValidation || s.config.worker?.requireValidation) requireThat(hex(evidence.validation));
            requireThat(evidence.result==='verified' && evidence.leaf===row.leaf &&
              s.get("SELECT 1 FROM events WHERE id=? AND attempt=? AND state='verified' AND evidence=?",row.id,evidence.token,row.evidence));
          }
        } else requireThat(row.expired && ['invalid','withdrawn'].includes(row.state));
        if(row.state==='published') s.publication(row.id);
      } catch { out.errors++; }
      chain=row.chain;
    }
    out.errors+=s.all('PRAGMA foreign_key_check').length;
    if(s.get('PRAGMA quick_check').quick_check!=='ok') out.errors++;
  }
  if(out.errors || out.missing || out.releaseMismatch) out.ready=false;
  return out;
}

export function readiness(config) {
  const roles=[config.root,config.review,config.release,config.catalog.signing];
  distinctKeys(...roles);
  requireThat(roles.every(x=>typeof x==='string' && x.startsWith('-----BEGIN PUBLIC KEY-----')) &&
    new Set(roles.map(digest)).size===roles.length && config.floor && (config.floor.actions || config.floor.seq===0) && config.indexKey &&
    Array.isArray(config.images) && config.images.every(x=>/@sha256:[0-9a-f]{64}$/.test(x)));
}
