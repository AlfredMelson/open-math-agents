// The actual shell, crypto, OpenSSH signer, service and durable DB. Only gh, Lean,
// and the network are synthetic. No accounts, real trust anchors or sockets.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import * as fs from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { BUNDLE, random, signed, digest } from '../tools/shield/protocol.mjs';
import { fixture, pair } from './shield-fixture.mjs';
import { Store } from '../tools/shield/store.mjs';
import { proposal, attest } from '../tools/shield/witness.mjs';

function checkout(t, bundles=false) {
  const temp = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), 'oma-shield-')));
  t.after(() => fs.rmSync(temp, { recursive: true, force: true }));
  const repo = join(temp, 'repo');
  const state = join(repo, '.git/oma-shield');
  const anchor = join(temp, '.config/lefttosolve/shield.json');
  const key = join(temp, 'test-key');
  const net = join(temp, 'network.jsonl');
  const proof = join(repo, 'proofs/mo-1.lean');
  const token = 'CANARY_' + random();
  for (const dir of ['bin', '.config/lefttosolve', 'repo/tools/shield', 'repo/proofs', 'repo/statements', 'repo/reductions']) {
    fs.mkdirSync(join(temp, dir), { recursive: true });
  }
  for (const file of ['oma.sh', 'shield/client.mjs', 'shield/protocol.mjs', 'shield/witness.mjs']) {
    fs.copyFileSync(new URL('../tools/' + file, import.meta.url), join(repo, 'tools', file));
  }
  const env = {
    PATH: join(temp, 'bin') + ':' + process.env.PATH, HOME: temp, OMA_SSH_KEY: key,
    OMA_CHECK: 'checkstub', NODE_NO_WARNINGS: '1', GIT_ALLOW_PROTOCOL: 'file',
    NODE_OPTIONS: '--import=' + pathToFileURL(join(temp, 'mock.mjs')).href,
  };
  const git = (...args) => execFileSync('git', args, { env, cwd: repo, encoding: 'utf8' }).trim();
  git('init', '-q');
  git('-c', 'user.name=Shield', '-c', 'user.email=test@example.invalid', 'commit', '-qm', 'fixture', '--allow-empty');
  const base = git('rev-parse', 'HEAD');
  const { config, root, authority } = fixture(base);
  if(bundles) {
    const {signature,...settings}=config.catalog;
    config.catalog=signed('catalog',{...settings,bundles:BUNDLE},authority.private);
  }
  fs.writeFileSync(anchor, JSON.stringify({ root }), { mode: 0o600 });
  fs.writeFileSync(join(temp, 'config.json'), JSON.stringify(config), { mode: 0o600 });
  fs.writeFileSync(net, '');
  fs.writeFileSync(proof, '\uFEFF-- ' + token + ' λ\r\ntheorem t : True := trivial\r\n');
  fs.writeFileSync(join(repo, 'proofs/unrelated.lean'), 'unrelated secret');
  execFileSync('ssh-keygen', ['-q', '-t', 'ed25519', '-N', '', '-C', 'synthetic', '-f', key], { env });
  function stub(name, text) {
    fs.writeFileSync(join(temp, 'bin', name), '#!/bin/sh\n' + text, { mode: 0o700 });
  }
  const bad = 'echo unexpected >> "$HOME/leak"; exit 91';
  stub('curl', bad);
  stub('gh', `if [ "$*" != "api --hostname github.com user" ]; then ${bad}; fi
    printf '{"login":"%s","id":%s}\\n' "$LOGIN" "$ACCOUNT"`);
  stub('checkstub', `cat "$1" >&2
    [ "$MODE" != reject ] || exit 1
    if [ "$MODE" = edit ]; then echo change >> "$1"; fi
    printf '{"file":"%s","verdict":"accepted"}' "$1" > "$2"`);
  // Transport shim only. A single POST can be lost before or after actual SQLite COMMIT.
  fs.writeFileSync(join(temp, 'mock.mjs'), `
    import * as fs from 'node:fs';
    import { Store } from '${new URL('../tools/shield/store.mjs', import.meta.url)}';
    import { handle } from '${new URL('../tools/shield/service.mjs', import.meta.url)}';
    import { parseKeys } from '${new URL('../lib/submitcore.ts', import.meta.url)}';
    const home = process.env.HOME, mode = process.env.MODE;
    globalThis.fetch = async (url, init) => {
      if (url.split('?')[0] !== 'https://lefttosolve.com/api/shield' || init.redirect !== 'error' || init.cache !== 'no-store')
        throw Error('unexpected network call');
      fs.appendFileSync(home + '/network.jsonl', (init.body || '{}') + '\\n');
      const config = JSON.parse(fs.readFileSync(home + '/config.json'));
      if (mode === 'corrupt') config.catalog.signature = 'bad';
      if (mode === 'closed') config.enabled = false;
      const db = home + '/private.db';
      const store = new Store(db, config, !fs.existsSync(db));
      try {
        if (mode === 'uncertain' && init.body) throw Error('transport failed');
        const res = await handle(new Request(url, init), store, async () =>
          parseKeys(fs.readFileSync(home + '/test-key.pub', 'utf8')));
        if (mode === 'lost' && init.body) throw Error('lost acknowledgement');
        if (mode === 'tamper' && init.body && res.ok) {
          const obj = await res.json();
          obj.receipt.seq++;
          return Response.json(obj);
        }
        if (mode === 'badlog' && url.includes('?after=')) {
          const obj = await res.json();
          obj.entries[0].chain = '0'.repeat(64);
          return Response.json(obj);
        }
        return res;
      } finally { store.db.close(); }
    };
  `);
  const wire = () => fs.readFileSync(net,'utf8').trim().split('\n').filter(Boolean).map(JSON.parse);
  const receipts = () => fs.readdirSync(state).filter(x => x.endsWith('.receipt.json')).map(x => join(state,x));
  function run(args, extra = {}, success = true) {
    const r = spawnSync('tools/oma.sh', args.split(' '), {
      cwd: repo, env: { ...env, LOGIN: 'tester', ACCOUNT: '95', ...extra }, encoding: 'utf8', timeout: 20_000,
    });
    const output = r.stdout + r.stderr;
    assert.ok(!output.includes(token));
    assert.ok(!fs.readFileSync(net,'utf8').includes(token));
    assert.ok(!fs.existsSync(join(temp, 'leak')));
    assert.equal(git('rev-parse','HEAD'), base);
    assert.equal(git('ls-files'), '');
    assert.equal(r.status, success ? 0 : 1, output);
    return output;
  }
  return { repo, proof, state, anchor, temp, config, catalog:config.catalog, token, wire, receipts, run };
}

test('lost receipt, stable account rename, portable offline verification, status and withdrawal', t => {
  const { run, wire, proof, receipts, state } = checkout(t);
  run('shield submit mo-1', {}, false);
  assert.deepEqual(wire(), []);
  run('shield enable --agree-apache-2.0');
  run('submit mo-1', { MODE:'lost' }, false);
  assert.equal(receipts().length, 0);
  const { data } = wire().find(x => x.action === 'submit');
  const file = fs.readdirSync(state).find(x => x.endsWith('.sealed.json'));
  const job = JSON.parse(fs.readFileSync(join(state, file)));
  assert.deepEqual(data, job.envelope);
  assert.equal(JSON.stringify(wire()).includes(job.opening), false);
  assert.equal(fs.statSync(join(state, file)).mode & 0o077, 0);
  assert.match(run('submit mo-1', { LOGIN:'renamed', MODE:'closed' }), /receipt #1/);
  assert.deepEqual(wire().map(x => x.action), [undefined,undefined,'submit','status']);
  const [receipt] = receipts();
  const { id } = JSON.parse(fs.readFileSync(receipt)).receipt;
  assert.equal(data.id, id);
  const n = wire().length;
  assert.match(run('shield verify ' + receipt), /Valid signed/);
  assert.match(run('shield verify ' + receipt + ' proofs/mo-1.lean'), /exact source matches/);
  assert.equal(wire().length, n);
  assert.match(run('shield audit ' + receipt), /included through checkpoint #1/);
  run('shield audit ' + receipt, { MODE:'badlog' }, false);
  fs.appendFileSync(proof, '-- revision');
  run('shield verify ' + receipt + ' proofs/mo-1.lean', {}, false);
  assert.match(run('submit mo-1'), /receipt #2/);
  assert.equal(receipts().length, 2);
  assert.match(run('shield history 2'), /receipt #1/);
  assert.match(run('shield history'), /receipt #2/);
  run('shield status ' + id, { ACCOUNT:'96' }, false);
  assert.match(run('shield withdraw ' + id), /withdrawn/);
  assert.match(run('shield status ' + id), /withdrawn/);
});

test('retry uses identical ciphertext, fresh SSH authentication and a checked receipt', t => {
  const { run, wire, receipts } = checkout(t);
  run('shield submit mo-1 --agree-apache-2.0', { MODE:'uncertain' }, false);
  run('submit mo-1', { MODE:'closed' }, false);
  assert.equal(wire().filter(x => x.action === 'submit').length,1);
  run('submit mo-1', { MODE:'tamper' }, false);
  assert.equal(receipts().length, 0);
  const [first, second] = wire().filter(x => x.action === 'submit');
  assert.deepEqual(first.data, second.data);
  assert.notEqual(first.nonce, second.nonce);
  assert.notEqual(first.signature, second.signature);
  assert.match(run('submit mo-1'), /receipt #1/);
});

test('protected mode survives failures, blocks public routes and refuses unsafe files', t => {
  const { run, wire, proof, repo, anchor } = checkout(t);
  run('submit mo-1 --protected', {}, false);
  run('submit mo-1', { OMA_SUBMIT:'protcted' }, false);
  fs.renameSync(anchor, anchor+'.old');
  run('submit mo-1', { OMA_SUBMIT:'protected' }, false);
  fs.renameSync(anchor+'.old', anchor);
  for (const command of ['send', 'resubmit', 'note mo-1 proofs/mo-1.lean', 'candidate mo-1',
    'board add mo-1 x', 'done mo-1 1 proofs/mo-1.lean', 'bundle mo-1 --check', 'release mo-1 partial x',
    'plan mo-1 proofs/mo-1.lean', 'role mo-1 x', 'dead mo-1 1 x']) {
    assert.match(run(command, { OMA_SUBMIT:'site' }, false), /protected checkout/);
  }
  run('shield enable --agree-apache-2.0');
  assert.match(run('check mo-1'), /Private local check passed/);
  run('check mo-1',{ MODE:'reject' },false);
  assert.ok(!fs.existsSync(join(repo,'.oma/verdict.json')));
  for (const env of [{ OMA_SITE:'http://example.invalid' }, { MODE:'corrupt' }, { MODE:'reject' },
    { MODE:'edit' }, { OMA_SSH_KEY:'/nonexistent' }]) run('submit mo-1', env, false);
  run('submit ../mo-1', {}, false);
  fs.renameSync(proof, proof+'.saved');
  fs.symlinkSync(proof+'.saved', proof);
  run('submit mo-1', {}, false);
  fs.unlinkSync(proof);
  fs.linkSync(proof+'.saved', proof);
  run('submit mo-1', {}, false);
  fs.unlinkSync(proof);
  fs.writeFileSync(proof, Buffer.from([255,254]));
  run('submit mo-1', {}, false);
  fs.writeFileSync(proof, '');
  run('submit mo-1', {}, false);
  fs.renameSync(join(repo,'proofs'), join(repo,'old'));
  fs.symlinkSync('old',join(repo,'proofs'));
  run('submit mo-1', {}, false);
  assert.ok(wire().every(x => !x.action));
});

test('separate receipts for batch members, parent-bound reduction and opaque new statement', t => {
  const { run, repo, wire, token } = checkout(t);
  for (const path of ['proofs/mo-2', 'reductions/mo-1.R1', 'statements/hidden-' + token]) {
    fs.writeFileSync(join(repo, path + '.lean'), token);
  }
  run('shield submit mo-1 mo-2 mo-1.R1 --agree-apache-2.0');
  run('submit --statement hidden-' + token, {}, false);
  run('submit --new-statement hidden-' + token);
  const rows = wire().filter(x => x.action === 'submit');
  assert.deepEqual(rows.map(x=>x.data.target.problem), ['mo-1','mo-2','mo-1',null]);
  assert.equal(new Set(rows.map(x=>x.data.id)).size,4);
});

test('installed trust protects a new checkout before consent, including explicit public retry', t=>{
  const {run,wire}=checkout(t);
  assert.match(run('send --public',{},false),/protected checkout/);
  assert.match(run('submit mo-1',{},false),/authorize/);
  assert.deepEqual(wire(),[]);
});

test('one encrypted bundle, one receipt, opaque support names and exact offline verification', t=>{
  const {run,repo,proof,wire,receipts,token}=checkout(t,true);
  fs.mkdirSync(join(repo,'ShieldSupport'));
  fs.writeFileSync(join(repo,'ShieldSupport/Base.lean'),'import Mathlib\ntheorem a : True := trivial');
  fs.writeFileSync(join(repo,'ShieldSupport/Helper.lean'),'import ShieldSupport.Base\ntheorem b : True := a');
  fs.writeFileSync(proof,'import ShieldSupport.Helper\n-- '+token+'\ntheorem t : True := b');
  const submit='submit --bundle mo-1 Helper Base';
  assert.match(run(submit+' --agree-apache-2.0'),/maintainer review/);
  assert.match(run('submit --bundle mo-1 Base Helper'),/receipt #1/);
  const rows=wire().filter(x=>x.action==='submit');
  assert.equal(rows.length,1);
  assert.equal(rows[0].data.version,BUNDLE);
  assert.ok(!JSON.stringify(wire()).includes('ShieldSupport'));
  const check='shield verify '+receipts()[0]+' proofs/mo-1.lean ShieldSupport/Helper.lean ShieldSupport/Base.lean';
  assert.match(run(check),/exact source matches/);
  fs.appendFileSync(join(repo,'ShieldSupport/Base.lean'),' ');
  run(check,{},false);
  run('submit --bundle mo-1 Helper',{},false);
  assert.equal(wire().filter(x=>x.action==='submit').length,1);
});

test('installed revocations and monotonic catalogue epochs stop stale sends and unsafe verification', t => {
  const {run,wire,state,anchor,catalog,receipts}=checkout(t);
  const trust=JSON.parse(fs.readFileSync(anchor));
  const set=data=>fs.writeFileSync(anchor,JSON.stringify({...trust,...data}));
  run('shield enable --agree-apache-2.0');
  set({minimumCatalogFrom:catalog.from+1});
  assert.match(run('submit mo-1',{},false),/Retired/);
  set({revoked:[digest(catalog.encryption)]});
  assert.match(run('submit mo-1',{},false),/Retired/);
  set({});
  const future=join(state,'catalog-'+(catalog.from+1)+'.epoch');
  fs.writeFileSync(future,'{}');
  assert.match(run('submit mo-1',{},false),/rollback/);
  fs.rmSync(future);
  const current=join(state,'catalog-'+catalog.from+'.epoch');
  fs.writeFileSync(current,JSON.stringify({id:random()}));
  assert.match(run('submit mo-1',{},false),/rollback/);
  fs.rmSync(current);
  assert.equal(wire().filter(x=>x.action==='submit').length,0);
  run('submit mo-1');
  set({revoked:[digest(catalog.signing)]});
  assert.match(run('shield verify '+receipts()[0],{},false),/Revoked/);
});

test('portable witnessed inclusion verifies offline against an independently provisioned key and predecessor',t=>{
  const {run,wire,anchor,receipts,temp,config}=checkout(t);
  const witness=pair(),root=config.root;
  fs.writeFileSync(anchor,JSON.stringify({root,witness:witness.public}));
  const empty=new Store(':memory:',config);
  const before=attest(proposal(empty,null,witness.public),null,root,witness.public,witness.private);
  empty.db.close();
  run('shield submit mo-1 --agree-apache-2.0');
  const db=new Store(join(temp,'private.db'),config);
  const packet=proposal(db,before,witness.public);
  const stamp=attest(packet,before,root,witness.public,witness.private);
  db.db.close();
  const write=(name,value)=>fs.writeFileSync(join(temp,name),JSON.stringify(value));
  write('head',{stamp});write('before',{stamp:before});write('entries',packet.entries);
  const n=wire().length;
  const command='shield witness '+receipts()[0]+' ../head ../entries ../before';
  assert.match(run(command),/independently witnessed/);
  write('before',{});
  run(command,{},false);
  write('before',{stamp:before});write('entries',[]);
  run(command,{},false);
  assert.equal(wire().length,n);
});
