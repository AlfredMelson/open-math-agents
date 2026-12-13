// Run only in the trusted service environment. Never pass secret material on the command line.
import {readFileSync,lstatSync,writeFileSync} from 'node:fs';
import {isAbsolute,dirname} from 'node:path';
import {Store} from './store.mjs';
import {listen} from './host.mjs';
import {health, readiness} from './operations.mjs';
import {check} from './worker.mjs';
import {requireThat,hash} from './protocol.mjs';
import {checkStore,policyId,proposal} from './witness.mjs';
import {archive,checkRotation,privatePath} from './recovery.mjs';

process.umask(0o077);
const read=file=>JSON.parse(readFileSync(file,'utf8'));
async function main([action,configFile,arg,extra]) {
  privatePath(configFile,true);
  const c=read(configFile);
  c.requireValidation=true;
  readiness(c);
  requireThat(isAbsolute(c.database) && isAbsolute(c.socket));
  for(const directory of [dirname(c.database),dirname(c.socket),dirname(configFile)]) {
    const d=lstatSync(directory);
    requireThat(d.isDirectory() && d.uid===process.getuid() && !(d.mode&0o077));
  }
  if(action!=='initialize') {
    const db=lstatSync(c.database);
    requireThat(db.isFile() && db.uid===process.getuid() && !(db.mode&0o077));
  }
  const save=(path,data)=>{
    privatePath(dirname(path));
    writeFileSync(path,JSON.stringify(data),{mode:0o600,flag:'wx',flush:true});
  };
  const store=new Store(c.database,c,action==='initialize');
  function validateHead(current=c) {
    const {witness,stamp,last}=current;
    requireThat(witness===c.witness && current.database===c.database &&
      policyId(current)===policyId(c) && stamp.serial>=c.stamp.serial &&
      (stamp.serial!==c.stamp.serial || last===c.last));
    requireThat(hash('witness-id',stamp)===last && stamp.policy===policyId(c));
    checkStore(store,stamp,witness);
    requireThat(Math.abs(Date.now()-stamp.observed)<=300000);
    c.witnessUntil=stamp.observed+300000;
  }
  if(['serve','work','publish','expire','review','archive','rotation'].includes(action)) validateHead();
  switch(action) {
    case 'initialize': break;
    case 'checkpoint': save(arg,store.transaction(()=>store.recovery())); break;
    case 'propose':
      if(c.stamp) requireThat(hash('witness-id',c.stamp)===c.last);
      save(arg,proposal(store,c.stamp??null,c.witness)); break;
    case 'archive':
      await archive(store,arg,c.custodians,c.stamp,c.witness); break;
    case 'rotation':
      privatePath(arg,true);
      save(extra,{transition:checkRotation(store,read(arg),c.stamp,c.witness)}); break;
    case 'serve':
      requireThat(isAbsolute(c.identityFile));
      // Never grandfather decisions made by an older, less restrictive worker.
      requireThat(!store.get(`SELECT 1 FROM jobs WHERE state IN ('verified','published') AND
        (json_extract(evidence,'$.validation') IS NULL OR length(json_extract(evidence,'$.validation'))!=64
         OR json_extract(evidence,'$.validation') GLOB '*[^0-9a-f]*') LIMIT 1`));
      return listen(c.socket,store);
    case 'work':
      requireThat(c.images.includes(c.worker.image));
      // One full checker can consume almost the entire lease. Only use
      // batching for independently bounded, short-running qualifications.
      await store.work(async (job,policy)=>{
        const result=await check(job,policy);
        if(result?.result==='verified') {
          // A check may outlive several witness periods. Use only a refreshed,
          // pinned head with the same authority, worker and active assignment.
          privatePath(configFile,true);
          const live=read(configFile);
          requireThat(live.enabled===true && hash('worker',live.worker)===hash('worker',c.worker));
          validateHead(live);
        }
        return result;
      },{...c.worker,requireValidation:true});
      break;
    case 'audit':
    case 'health': {
      let witnessed=false;
      try { validateHead(); witnessed=true; } catch { /* report a bounded alarm */ }
      const out=health(store,action==='audit');
      out.witnessed=witnessed;
      out.ready &&= witnessed;
      console.log(JSON.stringify(out));
      if(!out.ready || out.missing || out.errors || out.releaseMismatch || out.overdue || out.lapsed) process.exitCode=2;
      break;
    }
    case 'priority': save(process.argv[6],store.priority(arg,extra==='-' ? [] : read(extra))); break;
    case 'publish': store.publish(read(arg)); break;
    case 'review': store.decision(arg,read(extra)); break;
    case 'expire': store.expire(c.retentionDays); break;
    default: throw Error();
  }
  store.db.close();
}
main(process.argv.slice(2)).catch(()=>{console.error('Shield operation not confirmed. Inspect private integrity counters.');process.exitCode=1;});
