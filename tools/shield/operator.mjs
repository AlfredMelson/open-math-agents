// Run only in the trusted service environment. Never pass secret material on the command line.
import {readFileSync,lstatSync,writeFileSync} from 'node:fs';
import {isAbsolute,dirname} from 'node:path';
import {Store} from './store.mjs';
import {listen} from './host.mjs';
import {health, readiness} from './operations.mjs';
import {check} from './worker.mjs';
import {requireThat} from './protocol.mjs';

process.umask(0o077);
const read=file=>JSON.parse(readFileSync(file,'utf8'));
async function main([action,configFile,arg,extra]) {
  const stat=lstatSync(configFile);
  requireThat(stat.isFile());
  requireThat(!(stat.mode & 0o077) && stat.uid===process.getuid());
  const c=read(configFile);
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
  const save=(path,data)=>writeFileSync(path,JSON.stringify(data),{mode:0o600,flag:'wx',flush:true});
  const store=new Store(c.database,c,action==='initialize');
  switch(action) {
    case 'initialize': break;
    case 'checkpoint': save(arg,store.transaction(()=>store.recovery())); break;
    case 'serve': requireThat(isAbsolute(c.identityFile)); return listen(c.socket,store);
    case 'work':
      requireThat(c.images.includes(c.worker.image));
      await store.work(check,c.worker);
      break;
    case 'audit':
    case 'health': {
      const out=health(store,action==='audit');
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
