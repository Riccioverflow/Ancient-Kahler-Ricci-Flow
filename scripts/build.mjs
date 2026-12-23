// Build the paper in dependency order, then run the independent check files.
// Only Node built-ins are used. All paths are relative to the checkout.
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { spawn, execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

process.chdir(fileURLToPath(new URL('..', import.meta.url)));
const root = process.cwd();
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const hash = file => sha(fs.readFileSync(file));
const read = file => fs.readFileSync(file, 'utf8').replaceAll('\r\n','\n');
const command = (cmd,args) => execFileSync(cmd,args,{encoding:'utf8',windowsHide:true}).trim();
const options = ['-DautoImplicit=false','-DwarningAsError=true','-DmaxSynthPendingDepth=3'];
const lock = '6fe4d706be94122f4ce2ab4e3a1323059a1dbe30664c0377d35d0acaa31ce7c8';
assert.equal(hash('lake-manifest.json'),lock);
assert.equal(read('lean-toolchain').trim(),'leanprover/lean4:v4.36.0');
const packages = JSON.parse(read('lake-manifest.json')).packages;
const jobs = Number(process.env.KRF_JOBS || 2);
assert(Number.isSafeInteger(jobs) && jobs > 0);
const argv = process.argv.slice(2);
const stage = argv[0]==='--stage' ? Number(argv[1]) : 0;
const stages = 4;
assert(['','--check','--audit','--resume','--stage 1','--stage 2','--stage 3','--stage 4'].includes(argv.join(' ')),
       'Usage: node scripts/build.mjs [--check | --audit | --resume | --stage 1..4]');
const scan = dir => fs.readdirSync(dir,{recursive:true})
  .filter(f=>f.endsWith('.lean')).map(f=>dir+'/'+f.replaceAll('\\','/'));
const all = read('docs/sources.tsv').trimEnd().split('\n').slice(1).map(row=>{
  const [file,digest,count] = row.split('\t');
  assert.match(file,/^(src|checks)\/[\w/]+\.lean$/);
  assert.equal(hash(file),digest,file+' differs from the verified source manifest');
  assert(!fs.lstatSync(file).isSymbolicLink(),file);
  const s = read(file);
  assert(!/\b(sorry|admit|native_decide|implemented_by)\b|^\s*(?:private\s+)?axiom\s/m.test(s),file);
  const mod = file.slice(4,-5).replaceAll('/','.');
  const imports = [...s.matchAll(/^[\t ]*(?:public[\t ]+)?import[\t ]+(?:all[\t ]+)?([\w.]+)/gm)].map(m=>m[1]);
  return {file,digest,count,mod,imports};
});
const aggregate = 'src/AncientKRF.lean';
const checks = all.filter(f=>f.file.startsWith('checks/'));
const modules = new Map(all.filter(f=>f.file.startsWith('src/')).map(f=>[f.mod,f]));
assert.equal(checks.length,74);
assert.equal(modules.size,3188);
assert.equal(all.length,3262);
assert.deepEqual([...scan('src'),...scan('checks')].sort(),[...all.map(f=>f.file),aggregate].sort());
const heads = read(aggregate).trim().split('\n').filter(l=>l.startsWith('import ')).map(l=>l.slice(7));
const imported = new Set([...modules.values()].flatMap(f=>f.imports));
assert.deepEqual([...modules.keys()].filter(m=>!imported.has(m)).sort(),[...heads].sort());
const entry = {file:aggregate,digest:hash(aggregate),mod:'AncientKRF',imports:heads};
const ordered = [];
const visit = f=>{
  if(f.key) return;
  assert(!f.busy,'Cyclic import '+f.mod);
  f.busy=true;
  f.parents=f.imports.filter(n=>/^(KRF|FullKRF)/.test(n)).map(n=>{
    assert(modules.has(n),'Missing local module '+n);
    return modules.get(n);
  });
  f.parents.forEach(visit);
  f.key=sha([lock,...options,f.mod,f.digest,...f.parents.map(p=>p.key)].join(' '));
  f.priority=0;
  ordered.push(f);
};
for (const f of modules.values()) visit(f);
visit(entry);
for (const f of [...ordered].reverse()) {
  for(const p of f.parents) p.priority=Math.max(p.priority,f.priority+1);
}
const limit = i=>Math.ceil(i*ordered.length/stages);
console.log('Verified 3,188 source modules, 74 check files, all imports and the lockfile.');
if(argv[0]==='--check') process.exit(0);

const lean = process.env.KRF_LEAN || 'lean';
const version = command(lean,['--version']);
assert.match(version,/version 4\.36\.0,.*611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/);
console.log(version);
const pkg = path.resolve(process.env.KRF_PACKAGES || '.lake/packages');
const build = path.resolve(process.env.KRF_BUILD || '.lake/build');
const obj = path.join(build,'lib','lean');
const reports = path.join(build,'verification');
const log = path.join(reports,'receipts.jsonl');
const libs = [];
for(const p of packages) {
  const dir=path.join(pkg,p.name);
  const rev=command('git',['-c','safe.directory='+dir.replaceAll('\\','/'),'-C',dir,'rev-parse','HEAD']);
  assert.equal(rev,p.rev,p.name+' is not at the locked commit');
  const lib=path.join(dir,'.lake','build','lib','lean');
  if(!fs.existsSync(lib)) {assert.equal(p.name,'Cli','Missing compiled library '+lib); continue;}
  const collision=fs.readdirSync(lib).find(f=>/^(KRF|FullKRF|AncientKRF)/i.test(f));
  assert(!collision,'Shadowed local module '+collision);
  libs.push(lib);
}
fs.mkdirSync(obj,{recursive:true});
fs.mkdirSync(reports,{recursive:true});
const env={...process.env};
for(const k of Object.keys(env)) if(/^(LEAN|LAKE)/i.test(k)) delete env[k];
env.LEAN_PATH=[obj,...libs].map(p=>path.toNamespacedPath(p)).join(path.delimiter);
env.LEAN_NUM_THREADS='2';
const outfile = f=>path.join(obj, f.file.slice(4,-5)+'.olean');
const complete = new Set();
const previous = new Map();
const auditOnly = argv[0]==='--audit';
if(!auditOnly && fs.existsSync(log)) {
  assert(stage>1 || argv[0]==='--resume','Found a prior build. Use --resume to validate and continue, or select an empty KRF_BUILD.');
  for(const row of read(log).trim().split('\n').filter(Boolean)) {
    const record=JSON.parse(row);
    assert(!previous.has(record.mod),record.mod);
    previous.set(record.mod,record);
  }
}
for(const f of ordered) {
  const out=outfile(f);
  if(auditOnly) {
    assert(fs.existsSync(out),'Missing '+out);
  } else if(previous.has(f.mod)) {
    const record=previous.get(f.mod);
    assert.equal(record.input,f.key,f.file);
    assert.equal(hash(out),record.olean,f.file);
    assert(f.parents.every(p=>complete.has(p.mod)),f.file);
    complete.add(f.mod);
  } else {
    assert(!fs.existsSync(out),'Untracked build product '+out+'. Choose a new KRF_BUILD.');
  }
}
assert.equal(previous.size,complete.size);
if(stage>0) {
  assert.equal(complete.size,limit(stage-1));
  for(const f of ordered.slice(0,limit(stage-1))) assert(complete.has(f.mod),f.mod);
}
function run(args,cwd,file) {
  return new Promise((resolve,reject)=>{
    const fd=fs.openSync(file,'w');
    const cp=spawn(lean,[...options,...args],{cwd,env,windowsHide:true,stdio:['ignore',fd,fd]});
    fs.closeSync(fd);
    cp.on('error',reject);
    cp.on('close',code=>resolve(code));
  });
}
async function compile(f) {
  const dest=outfile(f),report=path.join(reports,f.mod+'.txt');
  fs.mkdirSync(path.dirname(dest),{recursive:true});
  const start=Date.now();
  const code=await run(['-o',dest,f.file.slice(4)],path.join(root,'src'),report);
  if(code!==0) throw new Error(f.mod+' exited '+code+'\n'+read(report).slice(-4500));
  assert.equal(hash(f.file),f.digest);
  const record={mod:f.mod,input:f.key,olean:hash(dest),ms:Date.now()-start};
  fs.appendFileSync(log,JSON.stringify(record)+'\n');
  complete.add(f.mod);
  if(complete.size%25===0 || complete.size===ordered.length) console.log(complete.size+'/'+ordered.length+' '+f.mod);
}
async function buildProofs() {
  const pending=ordered.slice(0,stage?limit(stage):ordered.length).filter(f=>!complete.has(f.mod))
    .sort((a,b)=>b.priority-a.priority || a.mod.localeCompare(b.mod));
  const active=new Map();
  let failure;
  const heavy=f=>f.mod==='KRFSplitting.BundleHeat';
  while(active.size || (pending.length && !failure)) {
    if(!failure && ![...active.keys()].some(heavy)) {
      const ready=pending.filter(f=>f.parents.every(p=>complete.has(p.mod)));
      for(const f of ready) {
        if(active.size>=jobs || (active.size && (heavy(f) || os.freemem()<2*1024**3))) break;
        pending.splice(pending.indexOf(f),1);
        active.set(f,compile(f).then(()=>f,err=>{failure??=err;return f;}));
        if(heavy(f)) break;
      }
    }
    if(!active.size) throw new Error('No buildable module left');
    active.delete(await Promise.race(active.values()));
  }
  if(failure) throw failure;
  assert.equal(complete.size,stage?limit(stage):ordered.length);
  console.log('Compiled and verified '+complete.size+' modules including any verified checkpoints.');
}
if (!auditOnly) await buildProofs();
if(stage && stage<stages) process.exit(0);
const files=[...checks.map(f=>f.file),'Audit.lean'];
for(const [i,file] of files.entries()) {
  const dest=path.join(reports,file.replaceAll('/','-').replace(/\.lean$/,'.txt'));
  console.log('Check '+(i+1)+'/'+files.length+' '+file);
  const code=await run([file],root,dest);
  if(code!==0) throw new Error(file+' exited '+code+'\n'+read(dest).slice(-4500));
}
const {verifyOutput}=await import('./report.mjs');
verifyOutput(reports);
