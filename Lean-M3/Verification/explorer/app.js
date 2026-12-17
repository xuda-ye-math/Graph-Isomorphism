"use strict";
const $ = id => document.getElementById(id);
const all = q => [...document.querySelectorAll(q)];
const data = JSON.parse($("index").textContent);
const esc = s => String(s).replaceAll("&","&amp;").replaceAll('"',"&quot;")
    .replaceAll("<","&lt;").replaceAll(">","&gt;");
const icon = name => '<svg class="ic" aria-hidden="true"><use href="#ic-'+name+'"/></svg>';
const numeral = x => x.toLocaleString("en-US");
const groups = {
  GIModel:["MD","#255888","#e8f1fb"], GITheory:["TH","#5745a0","#f0eefa"],
  GIReduce:["RD","#006453","#e2f4ec"], GIMachine:["RM","#905816","#fff1dc"],
  Isomorphism:["GI","#0a595c","#e1f1f2"], GraphIso:["EX","#834678","#fae8f5"],
  TauCeti:["TC","#575e6d","#ebedf1"], CFSG:["CF","#884b3e","#f9ebe6"]
};
const stateNames = {closed:"Checked", conditional:"Checked under a hypothesis",
    hypothesis:"External hypothesis", open:"Open", stale:"Build evidence pending"};
const proof = new Map(Object.entries(data.proof));
const modules = new Map(Object.entries(data.modules).map(([id, [path, built, deps]])=>{
  const parts=id.split(".");
  return [id, {id, path, g:parts[0], title:parts.slice(-2).join("."), module:id, deps,
               s:built?"closed":"stale"}];
}));
const lookup = id => proof.get(id) || modules.get(id);
const layer = name => name==="imports"?modules:proof;
const normalized = s => s.trim().toLowerCase().replaceAll(/[\s.\/_\\-]+/g,"");
for(const group of [proof,modules]){
  for(const n of group.values()){
    n.out=[]; n.search=normalized([n.title,n.id,n.g,n.module,n.decl,n.pp].join(" "));
  }
  for(const n of group.values())for(const k of n.deps)group.get(k).out.push(n.id);
}
const chip = n => {
  const [label,ink,fill]=groups[n.g];
  return '<span class="code" style="--accent:'+ink+';--light:'+fill+'">'+label+'</span>';
};
const dot = n => '<span class="status '+n.s+'" aria-hidden="true"></span>';
const world=$("world"), canvas=$("canvas"), cards=$("cards"), wires=$("wires");
let page="proof", index=proof, key="Main", scope="all", library="", dense=false;
let selectedProof="Main", selectedSource=null, view, zoom=1, left=0, topY=0;
let focusMode="fit", hoverKey=null, hovered=[], deferredTip=null;
const mapHome = () => {go("Main",{scope:"all",library:"",dense:false});fit()};
$("nf").textContent=numeral(proof.size);
$("ni").textContent=numeral(modules.size);
$("stamp").textContent="Last refreshed "+data.updated+". The Lean files open from the local project.";
function url(){
  const p=new URLSearchParams();
  if(scope!==(page==="proof"?"all":"local"))p.set("scope",scope);
  if(library)p.set("library",library);
  if(dense)p.set("edges","all");
  return "#"+page+"/"+encodeURIComponent(key)+(p.size?"?"+p:"");
}
function restore(){
  const [path,args]=location.hash.slice(1).split("?");
  let id;
  try{id=decodeURIComponent(path.split("/").at(-1))}catch(_){id="Main"}
  if(!lookup(id))id=path==="imports"?"GIModel.Enumeration":"Main";
  const options=new URLSearchParams(args);
  go(id,{scope:options.get("scope")||(proof.has(id)?"all":"local"),
         library:options.get("library")||"",dense:options.get("edges")==="all",
         restore:true});
}
function go(id,opts={}){
  const n=lookup(id);
  if(!n)return;
  const newPage=proof.has(id)?"proof":"imports";
  const switchPage=page!==newPage;
  const old={key,scope,library,dense};
  page=newPage; index=layer(page); key=id;
  if(page==="proof")selectedProof=key; else selectedSource=key;
  scope=opts.scope??(switchPage?(page==="proof"?"all":"local"):scope);
  if(!["all","local","deps","users"].includes(scope))scope=page==="proof"?"all":"local";
  library=opts.library??(switchPage?"":library);
  if(!Object.hasOwn(groups,library) || (n.g!==library && !opts.filter))library="";
  dense=opts.dense??dense;
  const sameView=!switchPage&&view&&old.scope===scope&&old.library===library&&old.dense===dense
      &&(scope==="all"||old.key===key);
  hideMatches();clearHover();
  if(url()!==location.hash)history[opts.restore?"replaceState":"pushState"](null,"",url());
  for(const b of all("[data-layer]"))b.setAttribute("aria-pressed",String(b.dataset.layer===page));
  $("scope").value=scope; $("dense").checked=dense; $("dense").disabled=scope==="local";
  $("legend-gray").textContent=page==="imports"?"Pending":
    [...index.values()].some(n=>n.s==="open"||n.s==="stale")?"Hypothesis / pending":"Hypothesis";
  const available=new Set([...index.values()].map(n=>n.g));
  $("chapter").innerHTML='<option value="">All libraries</option>'+Object.keys(groups)
      .filter(g=>available.has(g)).map(g=>'<option>'+g+'</option>').join("");
  $("chapter").value=library;
  if(!sameView)render();
  else{
    for(const b of cards.querySelectorAll(".selected")){b.classList.remove("selected");b.removeAttribute("aria-current")}
    if(!view.large){
      const el=view.buttons.get(key);
      if(el){el.classList.add("selected");el.setAttribute("aria-current","true")}
    }
    if(opts.center || !onScreen(key))center();
    else if(view.large)paint();
  }
  panel();
}
function reach(root,dir){
  const used=new Set(), todo=[root];
  while(todo.length){
    const id=todo.pop();
    if(used.has(id))continue;
    used.add(id);
    for(const d of index.get(id)[dir])todo.push(d);
  }
  return used;
}
// One bit set per visible node keeps the reduction practical for a full source tree.
function reduced(selected){
  const seen=new Map(), numbers=new Map(selected.map((n,i)=>[n.id,i]));
  const size=Math.ceil(selected.length/32);
  function collect(n){
    if(seen.has(n.id))return seen.get(n.id);
    const set=new Uint32Array(size);
    seen.set(n.id,set);
    for(const id of n.deps)if(numbers.has(id)){
      const prev=collect(index.get(id)), k=numbers.get(id);
      set[k>>5]|=1<<(k&31);
      for(let i=0;i<size;++i)set[i]|=prev[i];
    }
    return set;
  }
  return selected.map(n=>{
    const ds=n.deps.filter(k=>numbers.has(k));
    return {...n,deps:ds.filter(k=>{
      const i=numbers.get(k);
      return !ds.some(p=>p!==k&&(collect(index.get(p))[i>>5]&(1<<(i&31))));
    })};
  });
}
function render(){
  const n=index.get(key);
  const ids=scope==="all"?new Set(index.keys()):scope==="local"?
      new Set([key,...n.deps,...n.out]):reach(key,scope==="deps"?"deps":"out");
  let list=[...ids].map(k=>index.get(k)).filter(v=>!library||v.g===library);
  if(scope==="local"){
    list=list.map(v=>({...v,deps:v.deps.filter(id=>v.id===key||id===key)}));
  }else if(!dense)list=reduced(list);
  const dag=scope==="local"&&list.length>7 ? directLayout(list) : arrange(list);
  view={...dag,large:list.length>750,buttons:new Map(),paths:new Map(),list};
  world.classList.toggle("crowded",list.length>150);
  $("overview").hidden=!view.large;
  cards.replaceChildren();wires.replaceChildren();
  if(!view.large){
    const paths=view.edges.map(e=>'<path class="dep" data-from="'+esc(e.a)+'" data-to="'+esc(e.b)+'" d="'+drawPath(e)+'"/>');
    wires.innerHTML=paths.join("");
    for(const p of wires.children)for(const id of [p.dataset.from,p.dataset.to]){
      if(!view.paths.has(id))view.paths.set(id,[]);
      view.paths.get(id).push(p);
    }
    renderCards([...view.slots.values()]);
  }
  const count=list.length;
  $("stats").textContent=numeral(count)+" "+(page==="proof"?"step":"module")+(count===1?"":"s")
    +" · "+numeral(view.edges.length)+" arrow"+(view.edges.length===1?"":"s");
  fit();
}
function renderCards(slots){
  const html=[];
  for(const {node:n,x,y} of slots){
    const ann=n.module&&page==="imports"?n.module:n.title;
    const content=page==="proof"?chip(n):'<span class="meta">'+chip(n)
         +'<small>'+esc(n.id.split(".").slice(0,-2).join(".")||n.g)+'</small></span>';
    const style="left:"+(x-CARD.w/2)+"px;top:"+(y-CARD.h/2)+"px;width:"+CARD.w+"px;height:"+CARD.h+"px";
    html.push('<button class="node'+(page==="imports"?" item":"")+(n.id===key?" selected":"")+
      '" data-id="'+esc(n.id)+'" data-state="'+n.s+'" style="'+style+'" aria-label="'+esc(ann+", "+stateNames[n.s])+'"'+
      (key===n.id?' aria-current="true"':'')+'>'+content+dot(n)+'<span class="label">'+esc(n.title)+'</span></button>');
  }
  cards.innerHTML=html.join("");
  view.buttons=new Map([...cards.children].map(el=>[el.dataset.id,el]));
}
function row(n){
  const sub=n.path?n.id:n.g+" · "+stateNames[n.s];
  return '<button class="row" data-go="'+esc(n.id)+'">'+chip(n)+'<span class="label">'+esc(n.title)
      +'<small>'+esc(sub)+'</small></span>'+icon("right")+'</button>';
}
function group(label,ids){
  if(!ids.length)return "";
  return '<details open class="group"><summary>'+icon("down")+esc(label)+' <span>'+numeral(ids.length)+'</span></summary>'+
      ids.map(id=>row(lookup(id))).join("")+"</details>";
}
// Open executable source links on GitHub Pages and local files in a downloaded checkout.
const sourceLink = path => location.hostname === "xuda-ye-math.github.io"
  ? "https://github.com/xuda-ye-math/Graph-Isomorphism/blob/main/Lean-M3/"+path : path;
function outlineLink(n){
  // The graph theorem of the current paper has a stronger cost and larger output.
  // Link this proof to the enumeration step within the paper's graph chapter.
  const target=n.id==="Main" ? "12_graph/1_main::thm::first" : n.pp.split("/").slice(-2).join("/");
  return "../Pseudo-Proofs/dependencies.html#"+encodeURIComponent(target);
}
function panel(){
  const n=index.get(key), m=modules.get(n.module);
  const link=(href,label)=>'<a target="_blank" rel="noopener" href="'+esc(href)+'">'+label+icon("open")+'</a>';
  const heading=page==="imports"?'<div class="path">'+esc(n.id)+'</div>':"";
  const rate=n.id==="Main"?'<div class="formula" aria-label="2 to the power a times d times ceiling log base two of d plus two, times n plus two to the power b">2<sup>a d ⌈log(d + 2)⌉</sup> (n + 2)<sup>b</sup></div>':"";
  const rel=page==="imports"?[...proof.values()].filter(k=>k.module===key).map(k=>k.id):[];
  $("panel").innerHTML='<div class="eyebrow">'+chip(n)+esc(n.g)+'</div><h2>'+esc(n.title)+'</h2>'+heading+
    '<div class="badge">'+dot(n)+stateNames[n.s]+'</div>'+rate+
    (n.text?'<p>'+esc(n.text)+'</p>':"")+
    (n.decl?'<div class="anchor">'+esc(n.decl)+'</div>':"")+
    '<div class="actions">'+(m?link(sourceLink(m.path),"Lean source"):"")+
    (n.pp?link(outlineLink(n),"Proof outline"):"")+(key==="Main"?link(sourceLink("PLAN-M3.md"),"Plan"):"")+'</div>'+
    (m&&page==="proof"?'<button class="jump" data-go="'+esc(m.id)+'">Explore module imports '+icon("right")+'</button>':"")+
    group(page==="imports"?"Imports":"Prerequisites",n.deps)+group(page==="imports"?"Imported by":"Used by",n.out)+
    group("Proof steps",rel);
  $("inspector").scrollTop=0;
}
function clearHover(){
  clearTimeout(deferredTip); $("tooltip").hidden=true;
  for(const el of hovered)el.classList.remove("near","usedby","hit","prev");
  hovered=[];hoverKey=null;world.classList.remove("focused");
}
function highlight(id){
  if(id===hoverKey)return;
  clearHover();
  if(!id)return;
  hoverKey=id;
  world.classList.add("focused");
  for(const path of view.paths.get(id)||[]){
    const prior=path.dataset.to===id;
    path.classList.add("hit");
    if(!prior)path.classList.add("prev");
    hovered.push(path);
    const btn=view.buttons.get(prior?path.dataset.from:path.dataset.to);
    if(btn){btn.classList.add(prior?"near":"usedby");hovered.push(btn)}
  }
  deferredTip=setTimeout(()=>{
    const el=view.buttons.get(id);
    if(!el||!canvas.contains(el))return;
    const r=el.getBoundingClientRect(), p=canvas.getBoundingClientRect(), tip=$("tooltip");
    const n=index.get(id);
    tip.innerHTML="<small>"+esc(n.g+" · "+stateNames[n.s])+"</small>"+esc(n.path?n.id:n.title);
    tip.hidden=false;
    tip.style.left=Math.max(5,Math.min(r.x-p.x,p.width-tip.offsetWidth-6))+"px";
    const y=r.top-p.top-tip.offsetHeight-7;
    tip.style.top=(y>=4?y:Math.min(r.bottom-p.top+7,p.height-tip.offsetHeight-5))+"px";
  },410);
}
cards.addEventListener("pointerover",e=>{if(e.pointerType==="mouse"&&!pointers.size)highlight(e.target.closest(".node")?.dataset.id)});
cards.addEventListener("pointerout",e=>{if(!e.target.closest(".node")?.contains(e.relatedTarget))clearHover()});
cards.addEventListener("focusin",e=>highlight(e.target.closest(".node")?.dataset.id));
cards.addEventListener("focusout",clearHover);
let pending=0;
function paint(){
  world.style.transform="translate("+left+"px,"+topY+"px) scale("+zoom+")";
  $("percent").textContent=(zoom<.01?(zoom*100).toFixed(1):Math.round(zoom*100))+"%";
  if(view.large&&!pending)pending=requestAnimationFrame(()=>{pending=0;if(view.large)paintLarge()});
}
// For large import closures rasterize the overview, then restore real cards in the viewport.
function paintLarge(){
  const sheet=$("overview"), ratio=Math.min(2,window.devicePixelRatio||1);
  const w=canvas.clientWidth,h=canvas.clientHeight;
  sheet.width=Math.ceil(w*ratio);sheet.height=Math.ceil(h*ratio);
  sheet.style.width=w+"px";sheet.style.height=h+"px";
  const cx=sheet.getContext("2d");
  cx.setTransform(zoom*ratio,0,0,zoom*ratio,left*ratio,topY*ratio);
  const visible=(x,y)=>x*zoom+left>-CARD.w*zoom&&x*zoom+left<w+CARD.w*zoom&&y*zoom+topY>-CARD.h*zoom&&y*zoom+topY<h+CARD.h*zoom;
  cx.lineWidth=Math.max(1.5,.5/zoom);
  cx.strokeStyle=zoom<.15?"#80969b38":"#80969b99";
  for(const e of view.edges){
    const a=e.via[0],b=e.via.at(-1);
    if(b.y*zoom+topY>h||a.y*zoom+topY<0)continue;
    cx.stroke(e.path??=new Path2D(drawPath(e)));
    if(zoom>=.22){
      cx.fillStyle="#728389";cx.beginPath();const bottom=b.y+CARD.h/2+2;
      cx.moveTo(b.x,bottom);cx.lineTo(b.x-4,bottom+9);cx.lineTo(b.x+4,bottom+9);cx.fill();
    }
  }
  const live=[...view.slots.values()].filter(v=>visible(v.x,v.y));
  if(zoom>=.25&&live.length<=750){renderCards(live);return}
  cards.replaceChildren(); view.buttons.clear();
  for(const {node:n,x,y} of live){
    const x0=x-CARD.w/2,y0=y-CARD.h/2;
    cx.fillStyle=n.id===key?"#183f43":"#ffffff";cx.strokeStyle="#9bb0b2";
    cx.beginPath();cx.roundRect(x0,y0,CARD.w,CARD.h,8);cx.fill();cx.stroke();
    cx.fillStyle=n.id===key?"#cdf3e0":groups[n.g][2];cx.fillRect(x0+9,y0+9,38,23);
    cx.fillStyle=n.s==="closed"?"#178259":"#85969e";cx.beginPath();cx.arc(x+CARD.w/2-12,y0+10,5,0,Math.PI*2);cx.fill();
    if(zoom>.09){
      cx.fillStyle=n.id===key?"white":"#223940";cx.font="600 15px system-ui";
      cx.fillText(n.title,x0+9,y0+52,CARD.w-18);
    }
  }
}
function fit(){
  clearHover();
  const r=view.box, w=canvas.clientWidth,h=canvas.clientHeight;
  zoom=Math.max(.001,Math.min((w-28)/r.w,(h-32)/r.h,1.25));
  left=w/2-(r.x+r.w/2)*zoom; topY=h/2-(r.y+r.h/2)*zoom;
  focusMode="fit";paint();
}
function center(z=Math.max(.95,zoom)){
  const v=view.slots.get(key);
  if(!v){fit();return}
  clearHover();zoom=z;
  left=canvas.clientWidth/2-v.x*zoom;topY=canvas.clientHeight/2-v.y*zoom;
  focusMode="center";paint();
}
function onScreen(id){
  const v=view.slots.get(id);
  return v&&(v.x-CARD.w/2)*zoom+left>=0&&(v.x+CARD.w/2)*zoom+left<=canvas.clientWidth
      &&(v.y-CARD.h/2)*zoom+topY>=0&&(v.y+CARD.h/2)*zoom+topY<=canvas.clientHeight;
}
function scale(z,x=canvas.clientWidth/2,y=canvas.clientHeight/2){
  clearHover();z=Math.min(4,Math.max(.001,z));
  left=x-(x-left)*z/zoom;topY=y-(y-topY)*z/zoom;
  focusMode="free";zoom=z;paint();
}
function at(e){
  const r=canvas.getBoundingClientRect();return {x:e.clientX-r.left,y:e.clientY-r.top};
}
function under(e){
  const btn=e.target.closest(".node");
  if(btn)return btn.dataset.id;
  if(!view.large)return null;
  const p=at(e),x=(p.x-left)/zoom,y=(p.y-topY)/zoom;
  for(const v of view.slots.values())if(Math.abs(v.x-x)<=CARD.w/2&&Math.abs(v.y-y)<=CARD.h/2)return v.node.id;
  return null;
}
const pointers=new Map();
let drag=false, first, pinch=null, suppress=false;
function pair(){
  const [a,b]=pointers.values();
  return {x:(a.x+b.x)/2,y:(a.y+b.y)/2,d:Math.max(1,Math.hypot(a.x-b.x,a.y-b.y))};
}
canvas.addEventListener("pointerdown",e=>{
  if(e.button!==0||e.target.closest(".zoom"))return;
  const p=at(e);
  pointers.set(e.pointerId,p);
  if(pointers.size===1){first={...p,id:under(e)};drag=suppress=false}
  if(pointers.size===2){pinch=pair();suppress=true}
  canvas.setPointerCapture(e.pointerId);
});
canvas.addEventListener("pointermove",e=>{
  if(!pointers.has(e.pointerId))return;
  const old=pointers.get(e.pointerId),p=at(e);pointers.set(e.pointerId,p);
  if(pointers.size===2&&pinch){
    const next=pair();
    left+=next.x-pinch.x;topY+=next.y-pinch.y;
    scale(zoom*next.d/pinch.d,next.x,next.y);pinch=next;return;
  }
  if(pointers.size!==1||(!drag&&Math.hypot(p.x-first.x,p.y-first.y)<4))return;
  clearHover();drag=true;focusMode="free";canvas.classList.add("drag");
  left+=p.x-old.x;topY+=p.y-old.y;paint();
});
function finish(e){
  if(!pointers.delete(e.pointerId))return;
  pinch=null;canvas.classList.remove("drag");
  if(!pointers.size&&!drag&&!suppress&&first.id&&e.type==="pointerup")go(first.id);
}
canvas.addEventListener("pointerup",finish); canvas.addEventListener("pointercancel",finish);
canvas.addEventListener("lostpointercapture",finish);
cards.addEventListener("click",e=>{if(e.detail===0&&e.target.closest(".node"))go(e.target.closest(".node").dataset.id)});
canvas.addEventListener("wheel",e=>{
  if(e.target.closest(".zoom"))return;
  e.preventDefault();const pt=at(e);
  scale(zoom*Math.exp(-Math.max(-160,Math.min(160,e.deltaY))*.0022),pt.x,pt.y);
},{passive:false});
$("minus").onclick=()=>scale(zoom/1.24);
$("plus").onclick=()=>scale(zoom*1.24);
$("center").onclick=()=>center(); $("percent").onclick=()=>center(1);
$("fit").onclick=fit; $("home").onclick=mapHome;
$("scope").onchange=()=>go(key,{scope:$("scope").value});
$("chapter").onchange=()=>{
  const g=$("chapter").value, n=index.get(key);
  const id=(g&&g!==n.g)?[...index.values()].find(v=>v.g===g).id:key;
  go(id,{library:g,filter:true,scope:"all"});
};
$("dense").onchange=()=>go(key,{dense:$("dense").checked});
for(const b of all("[data-layer]"))b.onclick=()=>{
  if(b.dataset.layer===page)return;
  if(page==="proof")go(proof.get(key).module||selectedSource||"GIModel.Enumeration");
  else go([...proof.values()].find(n=>n.module===key)?.id||selectedProof);
};
document.addEventListener("click",e=>{
  const b=e.target.closest("[data-go]");
  if(b){$("helpbox").close();go(b.dataset.go)}
  if(!e.target.closest("#finder"))hideMatches();
});
$("help").onclick=()=>$("helpbox").showModal();
$("helpbox").querySelector("[data-close]").onclick=()=>$("helpbox").close();
$("helpbox").onclick=e=>{if(e.target===$("helpbox"))$("helpbox").close()};
const search=$("search"), matches=$("matches");
let results=[], cursor=0;
function hideMatches(){
  matches.hidden=true;search.setAttribute("aria-expanded","false");search.removeAttribute("aria-activedescendant");
}
function mark(){
  for(const item of matches.querySelectorAll(".row"))item.setAttribute("aria-selected",String(Number(item.dataset.hit)===cursor));
  const current=$("result-"+cursor);
  if(current){search.setAttribute("aria-activedescendant",current.id);current.scrollIntoView({block:"nearest"})}
}
function find(){
  const q=normalized(search.value).replace(/lean$/,"");
  if(!q){hideMatches();return}
  const chosen=[], blocks=[];
  const scan=(label,source,cap)=>{
    const hits=[];
    for(const n of source.values())if(n.search.includes(q)){
      const exact=normalized(n.id)===q||normalized(n.decl||"")===q;
      const score=exact?0:normalized(n.title).startsWith(q)?1:normalized(n.id).startsWith(q)?2:3;
      hits.push({n,score});
    }
    hits.sort((a,b)=>(a.score-b.score)||(a.n.id.length-b.n.id.length));
    if(!hits.length)return;
    blocks.push('<div class="resultgroup">'+label+' · '+numeral(hits.length)+'</div>');
    for(const {n} of hits.slice(0,cap)){
      const i=chosen.push(n.id)-1;
      blocks.push('<button class="row" role="option" id="result-'+i+'" data-hit="'+i+'">'+chip(n)+
        '<span class="label">'+esc(n.title)+'<small>'+esc(n.decl||n.path||n.g)+'</small></span></button>');
    }
  };
  if(modules.has(search.value.trim().replaceAll("/",".").replace(/\.lean$/,""))){
    scan("Lean modules",modules,16);scan("Proof",proof,6);
  }else{scan("Proof",proof,6);scan("Lean modules",modules,16)}
  results=chosen;cursor=0;
  matches.innerHTML=blocks.join("")||"<p>No steps or modules found.</p>";
  matches.hidden=false;search.setAttribute("aria-expanded","true");mark();
}
function choose(i){
  if(!results[i])return;
  const id=results[i];search.value="";hideMatches();search.blur();
  go(id,{scope:proof.has(id)?"all":"local",library:"",center:true});
}
search.addEventListener("input",find);search.addEventListener("focus",find);
matches.addEventListener("click",e=>{
  const b=e.target.closest("[data-hit]");if(b)choose(Number(b.dataset.hit));
});
search.onkeydown=e=>{
  if(e.key==="Escape"){hideMatches();search.blur();return}
  if(matches.hidden||!results.length)return;
  if(e.key==="Enter")choose(cursor);
  else if(e.key==="ArrowDown"||e.key==="ArrowUp"){
    e.preventDefault();cursor=(cursor+(e.key==="ArrowDown"?1:-1)+results.length)%results.length;mark();
  }
};
document.addEventListener("keydown",e=>{
  if($("helpbox").open||e.target.matches("input,textarea,select")||e.ctrlKey||e.altKey||e.metaKey)return;
  if(e.key==="/"){e.preventDefault();search.focus();search.select()}
  if(e.key==="f"||e.key==="F")center();
  if(e.key==="0")fit();
  if(e.key==="+"||e.key==="=")scale(zoom*1.24);
  if(e.key==="-")scale(zoom/1.24);
  if(e.key==="Escape"){hideMatches();fit()}
});
window.addEventListener("hashchange",restore);
new ResizeObserver(()=>{if(!view)return;if(focusMode==="fit")fit();else if(focusMode==="center")center(zoom);else paint()}).observe(canvas);
restore();
