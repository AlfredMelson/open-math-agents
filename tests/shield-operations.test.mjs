import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,writeFileSync,readFileSync,statSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {identityLookup} from '../tools/shield/host.mjs';
import {fixture,pair} from './shield-fixture.mjs';
import {attest} from '../tools/shield/witness.mjs';
import {hash} from '../tools/shield/protocol.mjs';

test('private operator initialization, health and checkpoint outputs',t=>{
  const dir=mkdtempSync(join(tmpdir(),'shield-ops-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const file=join(dir,'config'), checkpoint=join(dir,'head');
  const {config}=fixture();
  Object.assign(config,{database:join(dir,'isolated.db'),socket:join(dir,'private.sock'),floor:{seq:0,chain:'0'.repeat(64)}});
  function run(action,expected,...args) {
    writeFileSync(file,JSON.stringify(config),{mode:0o600});
    const result=spawnSync(process.execPath,['tools/shield/operator.mjs',action,file,...args],{encoding:'utf8'});
    assert.equal(result.status,expected);
    assert.ok(!result.stderr.includes(dir) && !result.stdout.includes(dir));
    return result.stdout;
  }
  run('health',1);
  run('initialize',0);
  run('initialize',1);
  run('checkpoint',0,checkpoint);
  run('checkpoint',1,checkpoint);
  assert.equal(statSync(checkpoint).mode & 0o777,0o600);
  config.floor=JSON.parse(readFileSync(checkpoint));
  assert.equal(JSON.parse(run('health',2)).witnessed,false);
  const witness=pair(),packet=join(dir,'packet');
  config.witness=witness.public;
  run('propose',0,packet);
  config.stamp=attest(JSON.parse(readFileSync(packet)),null,config.root,witness.public,witness.private);
  config.last=hash('witness-id',config.stamp);
  assert.equal(JSON.parse(run('health',0)).ready,true);
  assert.equal(JSON.parse(run('audit',0)).errors,0);
  config.enabled=false;
  assert.equal(JSON.parse(run('health',2)).ready,false);
});

test('server-only provider identity and pause on rate limit',async t=>{
  const dir=mkdtempSync(join(tmpdir(),'shield-provider-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const file=join(dir,'token');
  writeFileSync(file,'fixture-only',{mode:0o600});
  let attempts=0;
  const lookup=identityLookup(file,async (url,options)=>{
    attempts++;
    assert.equal(url,'https://api.github.com/users/sample');
    assert.equal(options.headers.authorization,'Bearer fixture-only');
    assert.equal(options.redirect,'error');
    return new Response(null,{status:429,headers:{'retry-after':'60'}});
  });
  await assert.rejects(lookup('sample','1'));
  await assert.rejects(lookup('sample','1'));
  assert.equal(attempts,1);
});
