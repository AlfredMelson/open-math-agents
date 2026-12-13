// The public surface contains no worker/admin verbs. Never relay exception or provider bodies.
import {HANDLE_RE, parseKeys, parseSshSig, readLimited, verifySshSig} from '../../lib/submitcore.ts';
import {accountId, exact, hash, hex, requestText, requireThat} from './protocol.mjs';
import {Refusal} from './store.mjs';

const reply = (data,status=200) => Response.json(data,{status,headers:{
  'cache-control':'private, no-store', 'x-robots-tag':'noindex, nofollow', 'x-content-type-options':'nosniff',
  'content-security-policy':"default-src 'none'; frame-ancestors 'none'", 'referrer-policy':'no-referrer',
}});
export async function github(handle,account,fetcher=fetch) {
  const get = async suffix => {
    const response=await fetcher('https://api.github.com/users/'+handle+suffix,{
      redirect:'error',cache:'no-store',signal:AbortSignal.timeout(10000),
      headers:{accept:'application/vnd.github+json','user-agent':'lefttosolve-shield'},
    });
    if(!response.ok) throw new Refusal(503,'identity_unavailable');
    const body=await readLimited(response,256000);
    if(!body) throw new Refusal(503,'identity_unavailable');
    return JSON.parse(body);
  };
  const same = async () => {
    const user=await get('');
    return Number.isSafeInteger(user.id) && String(user.id)===account && user.login.toLowerCase()===handle.toLowerCase();
  };
  if(!await same()) return [];
  const keys=await get('/keys?per_page=100');
  if(!await same()) return [];
  return parseKeys(keys.map(k=>k.key).join('\n'));
}
async function authenticate(req,store,lookup) {
  const text=await readLimited(req,13_500_000);
  if(!text) throw new Refusal(413,'bad_size');
  const input=JSON.parse(text);
  exact(input,'handle account time nonce action data signature');
  const {signature,...body}=input;
  const {handle,account,time,nonce}=body;
  requireThat(typeof handle==='string' && HANDLE_RE.test(handle) && accountId(account) &&
    hex(nonce) && typeof signature==='string' && signature.length<16384 &&
    Number.isSafeInteger(time) && Math.abs(time-Date.now())<=300000);
  const ssh=parseSshSig(signature);
  if(!await verifySshSig(ssh,Buffer.from(requestText(body)),'lefttosolve-shield')) throw new Refusal(401,'unauthorized');
  let keys;
  try { keys=await lookup(handle,account); } catch { throw new Refusal(503,'identity_unavailable'); }
  if(!keys?.some(k=>Buffer.from(k).equals(ssh.publicKey))) throw new Refusal(401,'unauthorized');
  return {...body,requestDigest:hash('authenticated',input)};
}

export async function handle(request,store,lookup=github,reserved=true) {
  try {
    const url=new URL(request.url);
    if(url.pathname!=='/api/shield') throw new Refusal(404,'unknown');
    const query=[...url.searchParams];
    if(request.method==='GET') {
      if(!query.length) {
        if(store.config.witnessUntil!==undefined && !(Date.now()<=store.config.witnessUntil)) throw new Refusal(503,'suspended');
        return reply(store.catalog());
      }
      requireThat(query.length===1);
      const [[key,value]]=query;
      if(key==='catalog' && hex(value)) {
        const c=store.config.catalog;
        return reply(hash('catalog-id',c)===value ? c : store.catalogAt(value));
      }
      if(key==='problem' && /^[A-Za-z0-9_.'-]{1,200}$/.test(value)) return reply(store.activity(value));
      if(key==='new' && value==='1') return reply(store.activity(null));
      if(key==='after' && /^\d{1,15}$/.test(value)) return reply(store.log(Number(value)));
      if(key==='published' && hex(value)) return reply(store.publication(value));
      if(key==='releases' && /^[A-Za-z0-9_.'-]{1,200}$/.test(value)) return reply(store.published(value));
      throw new Refusal(404,'unknown');
    }
    if(query.length || request.method!=='POST') throw new Refusal(405,'unsupported');
    const session=await authenticate(request,store,lookup);
    const {action,account,data,requestDigest}=session;
    if(action==='submit') {
      if(!reserved || (store.config.witnessUntil!==undefined && !(Date.now()<=store.config.witnessUntil)))
        throw new Refusal(503,'suspended');
      requireThat(data.account===account);
      return reply(store.admit(data,requestDigest,session));
    }
    store.transaction(()=>store.consume(session));
    if(action==='history') {
      exact(data,Object.hasOwn(data,'before')?'before':'');
      requireThat(data.before===undefined || (Number.isSafeInteger(data.before) && data.before>0));
      return reply(store.history(account,data.before));
    }
    exact(data,'id');
    requireThat(hex(data.id));
    if(action==='status') return reply(store.status(account,data.id));
    if(action==='withdraw') return reply(store.withdraw(account,data.id,requestDigest));
    throw new Refusal(400,'unsupported');
  } catch(e) {
    if(e instanceof Refusal) return reply(e.body,e.status);
    if(e.code?.startsWith('ERR_SQLITE')) return reply({error:'temporarily_unavailable'},503);
    return reply({error:'request_not_confirmed'},400);
  }
}
