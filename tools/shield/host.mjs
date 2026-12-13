// Private ingress. Socket accessible ONLY by the authenticated service gateway.
// No client listener for operators, worker callbacks, diagnostics or recovery.
import {createServer} from 'node:http';
import {Readable} from 'node:stream';
import {chmodSync,readFileSync,lstatSync} from 'node:fs';
import {readLimited} from '../../lib/submitcore.ts';
import {reserved,scopes} from '../../lib/shield.ts';
import {encode, exact, hash, requireThat} from './protocol.mjs';
import {handle,github} from './service.mjs';

// Internal binding only. Withhold the acknowledgement if a caller would replace
// a held ledger key, including a different path in the same mixed request.
async function guardWriters(req,store) {
  const body=JSON.parse(await readLimited(req,4_000_000));
  exact(body,'scopes held ready nonce');
  const {held,ready,nonce}=body;
  requireThat(typeof nonce==='string' && /^[0-9a-f-]{36}$/.test(nonce) &&
    Array.isArray(held) && Array.isArray(ready) && held.length+ready.length<=2000 &&
    Array.isArray(body.scopes) && body.scopes.every(s=>typeof s==='string' && !s.includes(',')));
  const set=scopes({SHIELD_SCOPES:body.scopes.join(',')});
  const positive=x=>Number.isSafeInteger(x) && x>0;
  const conflict=store.transaction(()=>{
    store.guard();
    requireThat(store.config.witnessUntil===undefined || Date.now()<=store.config.witnessUntil);
    requireThat(store.config.catalog.targets.every(t=>t.problem===null || set.has(t.problem)));
    for(const table of ['receipts','legacy_holds']) {
      // Older reservations survive catalog rotation and rollback.
      for(const row of store.db.prepare('SELECT DISTINCT problem FROM '+table+' WHERE problem IS NOT NULL').iterate())
        requireThat(reserved(set,row.problem));
    }
    for(const row of held) {
      requireThat(typeof row.id==='string' && reserved(set,row.id));
      if(row.source==='verdict') {
        exact(row,'source id pr receipt');
        requireThat(row.pr===null ? positive(row.receipt) : positive(row.pr) && row.receipt===null);
      } else {
        requireThat(positive(row.pr) && typeof row.path==='string' &&
          row.path.match(/^(?:proofs|statements|reductions)\/([^/]+)\.lean$/)?.[1]===row.id);
      }
      store.run('INSERT OR IGNORE INTO legacy_holds VALUES(?,?,?,?)',hash('legacy',row),row.id,encode(row),Date.now());
    }
    requireThat(ready.every(positive));
    return store.get(`SELECT 1 FROM legacy_holds
      WHERE json_extract(entry,'$.pr') IN (SELECT value FROM json_each(?)) LIMIT 1`,encode(ready));
  });
  return conflict ? new Response(null,{status:409}) : new Response(null,{status:204,headers:{'x-shield-ack':nonce}});
}

export async function gateway(req,store,lookup) {
  const url=new URL(req.url);
  if(url.pathname==='/hold' && req.method==='POST') return guardWriters(req,store);
  if(req.method==='POST' || (req.method==='GET' && !url.search)) {
    const scopes=new Set((req.headers.get('x-shield-scopes')??'').split(','));
    if(!store.config.catalog.targets.every(t=>t.problem===null || scopes.has(t.problem))) {
      if(req.method==='GET') throw Error('unreserved');
      return handle(req,store,lookup,false);
    }
  }
  return handle(req,store,lookup);
}

// File refreshed by the trusted installation-token supplier. No token in the checker environment.
export function identityLookup(path,fetcher=fetch) {
  let resume=0;
  return (handle,account)=>github(handle,account,async (url,options)=>{
    requireThat(Date.now()>=resume && url.startsWith('https://api.github.com/users/'));
    const stat=lstatSync(path);
    requireThat(stat.isFile() && stat.uid===process.getuid() && !(stat.mode&0o077) && stat.size<=8192);
    const token=readFileSync(path,'utf8').trim();
    requireThat(token.length>0);
    const response=await fetcher(url,{...options,headers:{...options.headers,authorization:'Bearer '+token}});
    if(response.status===429 || response.status===403) {
      const after=Number(response.headers.get('retry-after'));
      const reset=Number(response.headers.get('x-ratelimit-reset'));
      resume=Math.max(Date.now()+1000*(after>0?after:60),Number.isFinite(reset)?reset*1000:0);
    }
    return response;
  });
}
export function listen(socket,store) {
  const identity=identityLookup(store.config.identityFile);
  const server=createServer({requestTimeout:120000,headersTimeout:10000},async (req,res)=>{
    try {
      const request=new Request('http://shield.internal'+req.url,{headers:req.headers,method:req.method,
        ...(req.method==='POST'?{body:Readable.toWeb(req),duplex:'half'}:{})});
      const result=await gateway(request,store,identity);
      res.writeHead(result.status,Object.fromEntries(result.headers));
      res.end(Buffer.from(await result.arrayBuffer()));
    } catch {
      res.writeHead(503,{'cache-control':'no-store','content-type':'application/json'});
      res.end('{"error":"unavailable"}');
    }
  });
  server.on('error',()=>{console.error('Shield socket unavailable');process.exitCode=1;});
  server.maxConnections=32;
  server.listen(socket,()=>chmodSync(socket,0o600));
  return server;
}
