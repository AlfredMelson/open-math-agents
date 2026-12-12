// Ephemeral keys, generated in memory. Never accepted by a configured service.
import {generateKeyPairSync} from 'node:crypto';
import {digest, random, signed, POLICY, VERSION} from '../tools/shield/protocol.mjs';

export function pair(type = 'ed25519') {
  const {publicKey, privateKey} = generateKeyPairSync(type, type === 'rsa' ? {modulusLength:3072} : {});
  return {public:publicKey.export({type:'spki',format:'pem'}), private:privateKey.export({type:'pkcs8',format:'pem'})};
}
let wrapping;
export function fixture(base = 'a'.repeat(40)) {
  wrapping ??= pair('rsa');
  const authority = pair(), signing = pair(), release = pair(), review = pair();
  const target = {problem:'mo-1',statement:digest('v1'),proposition:digest('mock'),base};
  const targets = [target, {...target,problem:'mo-2'}, {...target,problem:null,statement:digest('new'),proposition:digest('new')}];
  const catalog = signed('catalog', {version:VERSION,policy:POLICY,from:Date.now()-60000,until:Date.now()+2*3600000,
    encryption:wrapping.public,signing:signing.public,targets},authority.private);
  const root = authority.public;
  const config = {root, catalog, decrypt:{[digest(wrapping.public)]:wrapping.private}, signing:signing.private,
    release:release.public, review:review.public, images:["synthetic@sha256:"+digest("image")], enabled:true, publishing:true, revoked:[], indexKey:random()};
  return {catalog, root, config, target, authority, release, review};
}
