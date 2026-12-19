// Offline data and layout check for the generated dependency page.
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const html=fs.readFileSync("dependencies.html","utf8");
const found=html.match(/<script type="application\/json" id="index">([\s\S]*?)<\/script>/);
assert(found);
const dataset=JSON.parse(found[1]), source=fs.readFileSync("Verification/explorer/layout.js","utf8");
const app=fs.readFileSync("Verification/explorer/app.js","utf8"), logic=app.slice(app.indexOf('function reach('),app.indexOf('function render('));
assert(html.includes(source)); assert(html.includes(app)); new vm.Script(source+'\n'+app);
const proof=new Map(Object.entries(dataset.proof));
const modules=new Map(Object.entries(dataset.modules).map(([id,[path,current,deps]])=>[id,{id,path,current,deps}]));
const states={"closed":0,"conditional":0,"hypothesis":0};
for(const [id,n] of proof) {
  assert(n.s in states);states[n.s]++;assert.equal(n.id,id);
  assert(modules.has(n.module));assert(fs.existsSync(n.pp));assert(n.decl.length>0);
  assert.equal(n.s==='hypothesis',id==='Classification');
  assert(!/\bM[12345]\b/.test(n.title));
}
assert.equal(proof.get('Main').decl,'GI.single_exponential_joint_of_cfsg');
assert.deepEqual(states,{closed:31,conditional:10,hypothesis:1});
for(const n of modules.values()) {
  assert.equal(n.current,true,n.id);assert(fs.existsSync(n.path),n.id);
}
function connect(items) {
 for(const n of items.values())n.out=[];
 for(const n of items.values()) for(const d of n.deps)items.get(d).out.push(n.id);
}
connect(proof);connect(modules);
const scope={index:proof,page:"proof"};
vm.runInNewContext(source+'\n'+logic+'\nglobalThis.api={CARD,arrange,reach,reduced};',scope);
const {CARD,arrange,reach,reduced}=scope.api;
const nodes=Array.from(proof.values());
const paths=reach('Main','deps');
assert.equal(paths.size,42);
let count=0, widest=0, allbox;
function test(ns,full=false){
 const {slots,edges,box}=arrange(ns);
 assert.equal(slots.size,ns.length);
 const row=new Map();
 for(const p of slots.values()){
  assert(Number.isFinite(p.x+p.y));assert(p.x>=box.x&&p.x<=box.x+box.w);
  const r=row.get(p.y)||[];r.push(p.x);row.set(p.y,r);
 }
 for(const xs of row.values()){
  xs.sort((a,b)=>a-b);
  for(let i=1;i<xs.length;i++)assert(xs[i]-xs[i-1]>=CARD.w);
  widest=Math.max(widest,xs.length);
 }
 for(const e of edges){
  assert(slots.get(e.a).y>slots.get(e.b).y,e.a+' -> '+e.b);
  for(const p of e.via)assert(Number.isFinite(p.x+p.y));
 }
 if(full){assert.equal(edges.length,58);allbox=box;}
 count++;
}
test(nodes,true);test(reduced(nodes),true);
for(const n of nodes){
  for(const dir of ['deps','out']){
    const ids=reach(n.id,dir);
    const sub=nodes.filter(x=>ids.has(x.id));
    test(sub);test(reduced(sub));
  }
}
console.log('Proof states',states,'with 58 upward links.');
console.log('Checked',count,'proof layouts without card overlap. Full bounds',allbox,'maximum row length',widest);
scope.index=modules;scope.page='imports';
const all=Array.from(modules.values());
const raw=arrange(all),compact=arrange(reduced(all));
for(const layout of [raw,compact]){
 assert.equal(layout.slots.size,modules.size);
 for(const e of layout.edges)assert(layout.slots.get(e.a).y>layout.slots.get(e.b).y);
}
const checked=reach(proof.get('Main').module,'deps');
assert.equal(checked.size,modules.size);
console.log('Every displayed module is reachable by imports from the main module.');
console.log(modules.size,'verified modules,',raw.edges.length,'import arrows,',compact.edges.length,'after transitive reduction.');
