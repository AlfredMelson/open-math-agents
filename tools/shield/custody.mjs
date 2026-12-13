// Run offline outside the service. Configuration is never accepted from a proposal.
import {readFileSync,writeFileSync} from 'node:fs';
import {dirname} from 'node:path';
import {hash,hex,requireThat} from './protocol.mjs';
import {privatePath,restore} from './recovery.mjs';
import {recordWitness} from './witness.mjs';

process.umask(0o077);
async function main([action,configFile,input,output,...other]) {
  requireThat(!other.length);
  privatePath(dirname(configFile));
  privatePath(configFile,true);
  const c=JSON.parse(readFileSync(configFile,'utf8'));
  if(action==='witness') {
    requireThat(hex(c.policy));
    privatePath(input,true);
    privatePath(dirname(output));
    const packet=JSON.parse(readFileSync(input,'utf8'));
    const result=recordWitness(c.directory,packet,c);
    writeFileSync(output,JSON.stringify(result),{mode:0o600,flag:'wx',flush:true});
  } else if(action==='restore') {
    requireThat(hash('witness-id',c.stamp)===c.last);
    await restore(input,output,c.policy,c.keys,c.stamp,c.witness);
  } else throw Error();
}
main(process.argv.slice(2)).catch(()=>{
  console.error('Custody operation unconfirmed. Preserve the journal and compare the latest independent head.');
  process.exitCode=1;
});
