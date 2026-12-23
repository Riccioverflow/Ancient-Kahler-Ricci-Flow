// Cross-check the manuscript index, the actual #check output, and every
// module count from the independent Lean audit.
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
const read = f=>fs.readFileSync(f,'utf8').replaceAll('\r\n','\n');
const clean = s=>s.replace(/\s+/g,' ').trim();
const source = read('checks/Paper/Audit.lean');
const names = [...source.matchAll(/^#check (\S+)\n#print axioms \1$/gm)].map(m=>m[1]);
const forms = [...source.matchAll(/^#print (AncientKRF\.\S+)$/gm)].map(m=>m[1]);
const snapshot = read('docs/signatures.txt');
const coverage = JSON.parse(read('docs/coverage.json'));
assert.equal(names.length,914);
assert.equal(new Set(names).size,914);
assert.equal(forms.length,82);
const expected = [
  'Theorem Theorem',
  'Definition Definition Lemma Lemma Definition Lemma Lemma Remark Lemma Theorem Lemma Definition Lemma Remark Theorem Corollary',
  'Definition Lemma Theorem Definition Lemma Lemma Definition Lemma Lemma Lemma Lemma Proposition Theorem Lemma Theorem Proposition Corollary'
].flatMap((s,i)=>s.split(' ').map((label,j)=>label+' '+(i+1)+'.'+(j+1)));
assert.deepEqual(coverage.map(e=>e.label),expected);

function inspect(text) {
  const axs=[...text.matchAll(/^'([^']+)' depends on axioms: \[([^\]]+)\]/gm)];
  assert.deepEqual(axs.map(m=>m[1]),names);
  for(const m of axs) assert.deepEqual(m[2].split(',').map(x=>x.trim()).sort(),
    ['Classical.choice','Quot.sound','propext'],m[1]);
  const expanded = [...text.matchAll(/^(?:def|structure|inductive|class) (AncientKRF\.[\w.]+?)(?:\.\{| |$)/gm)];
  assert.deepEqual(expanded.map(m=>m[1]),forms);
  const line = i=>text.slice(0,i).split('\n').length;
  const locations = new Map();
  let start = 0;
  for(const m of axs) {
    const i = text.indexOf(m[1],start);
    assert(i>=start && i<m.index,'No type for '+m[1]);
    locations.set(m[1],{start:line(i),end:line(m.index+m[0].length)});
    start=m.index+m[0].length;
  }
  for(const m of expanded) locations.get(m[1]).definition=line(m.index);
  return locations;
}
function paper() {
  const loc=inspect(snapshot), seen=new Set();
  const lines=['# From the paper to Lean','',
    'The numbering and printed pages refer to the [revised manuscript](https://riccioverflow.github.io/files/research/ancient-solutions-kahler-ricci-flow-revised.pdf). Each declaration links to its source. **Type** opens the exact Lean statement and its axiom list. **Definition** opens the expanded definition or structure when available. Names below omit the common `AncientKRF.` prefix.','',
    '[Conventions and scope](scope.md) · [Machine-readable index](coverage.json) · [All 914 checks](signatures.txt) · [Audit procedure](verification.md)',''];
  for (const e of coverage) {
    const [num,sub]=e.label.split(' ')[1].split('.');
    if(sub==='1') lines.push('## '+['','1. Classification theorems','2. Riemannian case','3. Kähler case'][+num],'',
      '| Paper | Mathematical content | Lean declaration |','|---|---|---|');
    assert(e.items.length && e.summary.length && e.page,e.label);
    const links=e.items.map(({name,file,line})=>{
      assert.match(file,/^src\/[\w/]+\.lean$/);
      assert(read(file).split('\n')[line-1]?.includes(name.split('.').at(-1)),name+' source line');
      const pos=loc.get(name);
      assert(pos,name);
      seen.add(name);
      const link='signatures.txt#L';
      return '[`'+name.slice('AncientKRF.'.length)+'`](../'+file+'#L'+line+') · [Type]('+link+pos.start+'-L'+pos.end+')'+
        (pos.definition?' · [Definition]('+link+pos.definition+')':'');
    });
    lines.push('| **'+e.label+'**<br>p. '+e.page+' | '+e.summary+' | '+links.join('<br>')+' |');
    if(['Theorem 1.2','Corollary 2.16'].includes(e.label)) lines.push('');
  }
  assert.equal(seen.size,70);
  return lines.join('\n')+'\n';
}
export function checkIndex(write=false) {
  const generated=paper();
  if(write) fs.writeFileSync('docs/paper.md',generated);
  else assert(read('docs/paper.md')===generated,'Regenerate docs/paper.md with node scripts/report.mjs --write');
  console.log('PASS 35 numbered entries, 70 distinct mapped declarations, 914 signatures and 82 expanded definitions');
}
export function verifyOutput(dir) {
  const result=read(path.join(dir,'checks-Paper-Audit.txt'));
  const begin=result.indexOf(names[0]+'.{');
  assert(begin>=0);
  const printed=result.slice(begin);
  inspect(printed);
  assert(clean(printed)===clean(snapshot),'The checked signatures or definitions differ from docs/signatures.txt');
  const output=read(path.join(dir,'Audit.txt'));
  const counted=[...output.matchAll(/^([\w.]+)  (\d+) declarations$/gm)].map(m=>m[1]+' '+m[2]);
  const manifest=read('docs/sources.tsv').trimEnd().split('\n').slice(1)
    .filter(l=>l.startsWith('src/')).map(line=>{
      const [f,,n]=line.split('\t');
      return f.slice(4,-5).replaceAll('/','.')+' '+n;
    });
  assert.equal(counted.length,3188);
  assert.deepEqual(counted.sort(),manifest.sort());
  const pass='PASS 3188 modules, 41151 entries, 41090 names, 40 shared names, 101 shared proofs';
  assert(output.includes(pass));
  checkIndex();
  console.log(pass);
}
if (path.resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  if(process.argv[2]==='--results') verifyOutput(process.argv[3]||'.lake/build/verification');
  else checkIndex(process.argv[2]==='--write');
}
