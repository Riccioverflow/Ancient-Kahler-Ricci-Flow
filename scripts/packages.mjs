// A shallow checkout of each locked revision avoids copying Mathlib's history.
// Existing checkouts must already be at the expected revision.
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';

const lock=JSON.parse(fs.readFileSync('lake-manifest.json','utf8'));
for(const {name,rev,url} of lock.packages) {
  assert.match(name,/^\w+$/);
  assert.match(rev,/^[a-f0-9]{40}$/);
  assert.match(url,/^https:\/\/github\.com\/[\w-]+\/[\w.-]+$/);
  const dir=path.join('.lake','packages',name);
  const git=(...args)=>execFileSync('git',['-C',dir,...args],
    {encoding:'utf8',stdio:['ignore','pipe','inherit'],windowsHide:true}).trim();
  if(!fs.existsSync(dir)) {
    fs.mkdirSync(dir,{recursive:true});
    git('init','--quiet');
    git('remote','add','origin',url);
    git('fetch','--no-tags','--depth=1','origin',rev);
    git('checkout','--quiet','--detach',rev);
  }
  assert.equal(git('rev-parse','HEAD'),rev,name);
  assert.equal(git('diff','--name-only','HEAD','--','*.lean','lakefile.toml','lake-manifest.json','lean-toolchain'),'',name);
  console.log(name+' '+rev);
}
