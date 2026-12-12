// Private ingress. Socket accessible ONLY by the authenticated service gateway.
// No client listener for operators, worker callbacks, diagnostics or recovery.
import {createServer} from 'node:http';
import {Readable} from 'node:stream';
import {chmodSync,readFileSync,lstatSync} from 'node:fs';
import {readLimited} from '../../lib/submitcore.ts';
import {encode, hash, requireThat} from './protocol.mjs';
import {handle,github} from './service.mjs';

export async function gateway(req,store,lookup) {
  const url=new URL(req.url);
  // Only the already authenticated site ledger writer can reach /hold over the binding.
  if(url.pathname==='/hold' && req.method==='POST') {
    const rows=JSON.parse(await readLimited(req,4_000_000));
    requireThat(Array.isArray(rows) && rows.length<=2000);
    store.transaction(()=>{
      for(const row of rows) {
        requireThat(typeof row.path==='string' && Number.isSafeInteger(row.pr));
        const problem=row.path.replace(/^[^/]+\//,'').replace(/\.lean$/,'');
        store.run('INSERT OR IGNORE INTO legacy_holds VALUES(?,?,?,?)',hash('legacy',row),problem,encode(row),Date.now());
      }
    });
    return new Response(null,{status:204});
  }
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
