// Use under "lake env" when a deep Windows checkout hits MAX_PATH.
import path from 'node:path';
import { spawnSync } from 'node:child_process';

if (!process.env.LEAN_PATH) throw new Error('Use lake env node scripts/lean.mjs <file.lean>');
const env={...process.env};
if (process.platform==='win32') {
  env.LEAN_PATH=env.LEAN_PATH.split(path.delimiter).filter(Boolean)
    .map(s=>path.toNamespacedPath(path.resolve(s))).join(path.delimiter);
}
const result=spawnSync('lean',process.argv.slice(2),{env,stdio:'inherit',windowsHide:true});
if(result.error) throw result.error;
process.exitCode=result.status??1;
