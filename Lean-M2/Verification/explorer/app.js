const $ = id => document.getElementById(id);
const dataset = JSON.parse($("data").textContent);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({
  "&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"
})[c]);
const ico = id => '<svg aria-hidden="true"><use href="#'+id+'"/></svg>';
const amount = n => n.toLocaleString("en-US");
const dot = s => '<i class="dot '+s+'"></i>';
const names = ["closed","conditional","open"];
const models = {
  quartic: {home:"QuarticMain", unit:"steps", placeholder:"Find a quartic proof step", groups:"All libraries",
          caption:"Proof input → Result   ·   Conditional quartic bound"},
  proof: {home:"Main", unit:"steps", placeholder:"Find a proof step", groups:"All libraries",
          caption:"Supporting input → Result   ·   FPT under CFSG"},
  obligations: {home:"QuarticMain", unit:"obligations", placeholder:"Find a result or declaration", groups:"All tracks",
          caption:"Requirement → Result   ·   Proof obligations and alternatives"},
  imports: {home:"GIModel.FPT", unit:"files", placeholder:"Find a Lean file", groups:"All libraries",
          caption:"Imported file → Importing file   ·   Compilation status"}
};
const stateNames = {closed:"Checked", conditional:"Conditional", open:"Open"};
const importNames = {closed:"Compiled", conditional:"Conditional", open:"Pending"};
const stateColor = {closed:"#159869", conditional:"#d88c08", open:"#8b99ad"};
const compact = matchMedia("(max-width:970px)");
const wrap = $("canvas");
const graph = $("graph");
const world = $("scene");
const searchInput = $("query");
const views = {}, catalogue = new Map();
const ctx = document.createElement("canvas").getContext("2d");
let page, index, info, statuses, group, selected, focus, layout, visible = [];
let camera = {x:0,y:0,z:1}, minimap, activeHits=[], cursor=0, hover=null, tooltipTimer;
let navLog = [], pos=-1, drag=null;
const elts = new Map(), lines = [];
const det = $("details");
const undo = $("prev"), redo = $("next");
const scopeNames = {all:"All",near:"Direct",up:"Prerequisites",down:"Dependents"};
const normal = value => value.toLowerCase().replace(/[._/ \-:]+/g, " ").trim();
for (const key of Object.keys(models)) {
  const entries = dataset[key];
  const map = new Map(entries.map(n => [n.id,n]));
  for (const n of entries) {
    n.out=[];
    if (key==="imports") n.t = n.id.split(".").slice(-2).join(".");
    if (n.ref) n.evidence = dataset.obligations.find(m => m.id === n.ref);
    if (key==="obligations" && n.module) {
      if (!catalogue.has(n.module)) catalogue.set(n.module,[]);
      catalogue.get(n.module).push(n);
    }
    const e = n.evidence || n;
    n.keywords = normal([n.t,n.id,n.g,e.t,e.module,e.decl,n.file].join(" "));
  }
  for (const n of entries) for (const p of n.deps) map.get(p).out.push(n.id);
  views[key] = map;
}
const title = n => page==="imports" ? n.id : n.t;
const statusTitle = s => (page==="imports" ? importNames : stateNames)[s];
function reach(k,field) {
  const todo=[k], found=new Set();
  while (todo.length) {
    const id=todo.pop();
    if (!id || found.has(id)) continue;
    found.add(id);
    for (const neighbor of index.get(id)[field]) todo.push(neighbor);
  }
  return found;
}
function limitTo(start, mode) {
  const n=index.get(start);
  if (!n || mode==="all") return null;
  if (mode==="near") return new Set([start,...n.deps,...n.out]);
  return reach(start,mode==="up"?"deps":"out");
}
function groupList() {
  const options = [...new Set([...index.values()].map(n => n.g))];
  $("group").innerHTML = '<option value="">'+info.groups+'</option>'+
    options.map(g => '<option value="'+esc(g)+'">'+esc(g)+'</option>').join("");
  $("group").value=group;
}
function updateChips(scope) {
  const pool=[...index.values()].filter(n=>(!group || n.g===group) && (!scope || scope.has(n.id)));
  $("states").innerHTML = names.map(s => '<button class="'+s+'" title="Toggle '+statusTitle(s).toLowerCase()+
    ' nodes" data-state="'+s+'" aria-pressed="'+statuses.has(s)+'">'+dot(s)+statusTitle(s)+
    '<b>'+amount(pool.filter(n=>n.s===s).length)+'</b></button>').join("");
}
function remember() {
  if (pos<0) return;
  Object.assign(navLog[pos], {x:camera.x,y:camera.y,z:camera.z,group,focus,statuses:[...statuses]});
}
function linkHash() {
  const token="#"+page+(selected?"/"+encodeURIComponent(selected):"");
  if (location.hash!==token) {
    try { history.replaceState(null,"",token); } catch { /* Embedded local previews may lock navigation. */ }
  }
  undo.disabled=pos<=0;
  redo.disabled=pos>=navLog.length-1;
}
function pushed() {
  if (navLog[pos]?.page!==page || navLog[pos]?.key!==selected) {
    navLog.length=pos+1;
    navLog.push({page,key:selected});
    pos=navLog.length-1;
  }
  remember();
  linkHash();
}
function travel(delta) {
  if (!navLog[pos+delta]) return;
  remember(); pos+=delta;
  const saved=navLog[pos];
  restore(saved.page,saved.key,saved);
}
function fromHash() {
  const [p,encoded] = location.hash.slice(1).split("/");
  let k;
  try { k=decodeURIComponent(encoded||""); } catch { k=""; }
  openView(Object.hasOwn(models,p)?p:"quartic",k);
}
function openView(next,k) {
  remember();
  restore(next,k);
  pushed();
}
function restore(next,k,saved) {
  closeSearch();
  clearHover();
  page=next; info=models[page]; index=views[page];
  selected=index.has(k)?k:index.has(info.home)?info.home:index.keys().next().value;
  statuses=new Set(saved?.statuses || names);
  group=saved?.group || "";
  const quarticTarget=page==="quartic" && ["QuarticMain","QuarticRun","QuarticExplicit",
      "QuarticCatalogue","QuarticCatalogueRun","QuarticWindow"].includes(selected);
  focus=saved?.focus || (quarticTarget?"up":["quartic","proof"].includes(page)?"all":"near");
  for (const tab of document.querySelectorAll("nav button")) {
    tab.setAttribute("aria-pressed", String(tab.dataset.page===page));
  }
  searchInput.placeholder=info.placeholder;
  $("meaning").textContent=info.caption;
  $("time").textContent="Updated "+dataset.stamp;
  groupList();
  showInfo(!compact.matches);
  rebuild();
  if (saved) { camera={x:saved.x,y:saved.y,z:saved.z}; paint(); }
  else if (selected===info.home || focus!=="all") home();
  else goTo(selected);
  linkHash();
}
function choose(k,pan=false) {
  if (!index.has(k)) return;
  closeSearch(); clearHover();
  remember();
  selected=k;
  showInfo(true);
  if (!layout.slots.has(k) || focus!=="all") {
    if (group && group!==index.get(k).g) group="";
    statuses.add(index.get(k).s);
    $("group").value=group;
    rebuild();
    if (focus!=="all") fit();
    else goTo(k);
  } else {
    renderDetails();
    markCurrent();
    if (pan || camera.z<.48) goTo(k);
  }
  pushed();
}
function changeFocus(mode) {
  clearHover();
  focus=mode;
  if (mode!=="all") {
    group=""; statuses=new Set(names);
    $("group").value="";
  }
  if (compact.matches) showInfo(false);
  rebuild();
  if (mode==="all") goTo(selected);
  else fit();
  remember();
}
function filter() {
  clearHover(); focus="all";
  if (compact.matches) showInfo(false);
  const pool=[...index.values()].filter(n => (!group||n.g===group) && statuses.has(n.s));
  remember();
  selected=pool.some(n=>n.id===selected)?selected:pool.at(-1)?.id;
  rebuild(); fit();
  pushed();
}
function rebuild() {
  const scope = limitTo(selected,focus);
  updateChips(scope);
  visible=[...index.values()].filter(n => (!group||n.g===group) && statuses.has(n.s) && (!scope||scope.has(n.id)));
  layout=arrange(visible);
  if (!layout.slots.has(selected)) selected=visible[0]?.id;
  const count=visible.length, links=layout.edges.length;
  const clipped=count!==index.size;
  $("counts").innerHTML=amount(count)+(clipped?" of "+amount(index.size):"")+" "+info.unit+
    ' <span>·</span> '+amount(links)+(links===1?" link":" links")+
    (clipped?'<span>·</span><button id="unfilter">Show all '+ico("close")+'</button>':"");
  $("empty").hidden=!!count;
  $("locateNode").disabled=!count;
  document.querySelector(".thumb").hidden=!count;
  renderDetails();
  renderScene();
  makeMini();
}

function showInfo(on) {
  $("inspector").hidden=!on; $("openInfo").hidden=on;
}
function block(inner) {
  return '<section class="block">'+inner+'</section>';
}
// Open repository source on Pages and keep relative links in a local copy.
const onPages = location.hostname === "xuda-ye-math.github.io";
const sourceRoot = "https://github.com/xuda-ye-math/Graph-Isomorphism/blob/main/Lean-M2/";
const sourceURL = file => onPages ? new URL(file, sourceRoot).href : file;
const readmeLink = document.querySelector('a[href="README.md"]');
if (readmeLink) readmeLink.href = sourceURL("README.md");
function linkTo(file,label) {
  if (!file || /^(?:[\/\\]|.*:|.*\.\.)/.test(file)) return "";
  return '<a class="file-link" target="_blank" rel="noopener" href="'+esc(sourceURL(file))+'">'+
    ico("file")+'<span>'+esc(label||file)+'</span>'+ico("open")+'</a>';
}
function buttonTo(view,id,label,icon="route",cls="jump") {
  if (!views[view].has(id)) return "";
  return '<button class="'+cls+'" data-view="'+view+'" data-jump="'+esc(id)+'">'+
    ico(icon)+esc(label)+'</button>';
}
function list(titleText,keys,target=page) {
  if (!keys.length) return "";
  const bits=keys.map(k=>{
    const node=views[target].get(k);
    const small=target==="imports"?node.id:node.g;
    return '<button class="rel" data-view="'+target+'" data-jump="'+esc(k)+'">'+dot(node.s)+
      '<span>'+esc(node.t)+'<small>'+esc(small)+'</small></span>'+ico("forward")+'</button>';
  });
  const extra=keys.length>7 ? '<details><summary>Show '+amount(keys.length-7)+' more</summary>'+
    bits.slice(7).join("")+'</details>' : "";
  return block('<h3>'+titleText+' <span>'+amount(keys.length)+'</span></h3><div class="gap">'+
               bits.slice(0,7).join("")+extra+'</div>');
}
function renderDetails() {
  const n=index.get(selected);
  det.scrollTop=0;
  if (!n) {det.innerHTML=block('<p>Choose a node or clear the filters to continue.</p>'); return;}
  const v=n.evidence||n;
  const file=page==="imports"?n.file:views.imports.get(v.module)?.file;
  let top='<div class="meta"><span>'+esc(n.g)+'</span><span class="tag '+n.s+'">'+dot(n.s)+
    statusTitle(n.s)+'</span></div><h2>'+esc(title(n)).replaceAll("_","_<wbr>").replaceAll(".",".<wbr>")+'</h2>';
  if (v.text) top+='<p>'+esc(v.text)+'</p>';
  if (n.s==="open" && v.decl)
    top+='<p class="mini">This declaration lacks current build evidence.</p>';
  if (v.decl) top+='<code class="codebox">'+esc(v.decl)+'</code>';
  if (file) top+=linkTo(file);
  if (page==="proof" && /^[1-9][0-9]*_[a-z]+\/[0-9]+_[a-z]+$/.test(n.pp)) {
    const label=n.pp.split("/").map(s=>s.split("_")[0]).join("·");
    top+='<a class="file-link" target="_blank" rel="noopener" href="'+
      esc(sourceURL('../Pseudo-Proofs/'+n.pp+'.md'))+'">'+ico("file")+'<span>Related paper section '+label+'</span>'+ico("open")+'</a>';
    if (n.id==="Main") top+=buttonTo("quartic","QuarticMain","M2 under the same premise","map","action");
  }
  if (page==="quartic" || page==="obligations") {
    if (n.id==="QuarticMain") {
      top+=buttonTo("quartic","QuarticRun","Interpreter under GI.CFSG");
      top+=buttonTo("quartic","QuarticCatalogueRun","Three-input catalogue route");
    }
    if (["QuarticRun","QuarticCatalogueRun","QuarticCatalogue"].includes(n.id))
      top+=buttonTo("quartic","QuarticMain","M2 under GI.CFSG");
    if (v.outline)
      top+='<a class="file-link" target="_blank" rel="noopener" href="../Pseudo-Proofs/dependencies.html#'+
        encodeURIComponent(v.outline)+'">'+ico("file")+'<span>Related result in the paper outline</span>'+ico("open")+'</a>';
    if (["CatalogueFinite","CatalogueSporadic","CatalogueOuter","QuarticBlueprint"].includes(n.id)) {
      top+=linkTo("External/cfsg/README.md","Classification sources");
      top+=linkTo("External/cfsg/CFSG/Blueprint/Catalog.lean","Catalogue definition");
    }
    const catalogueSources={
      CatalogueFinite:["Milestones/CFSG_exhaustiveness","Exhaustiveness theorem"],
      CatalogueSporadic:["RankThree/PartOne/TCB/Sporadic","Sporadic identification"],
      CatalogueOuter:["RankThree/PartOne/SPOR/Final","Schreier theorem"]
    }[n.id];
    if (catalogueSources) {
      const [source,title]=catalogueSources;
      top+='<a class="file-link" href="https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/'+
        source+'.lean" target="_blank" rel="noopener noreferrer">'+ico("file")+'<span>'+esc(title)+'</span>'+ico("open")+'</a>';
    }
  }
  for (const [path,label] of v.links || []) top+=linkTo(path,label);
  if (page==="imports") {
    const messages={
      open:"The object file is missing, stale or blocked by a dependency or source check.",
      closed:"The compiled object is current. The proof obligations are tracked separately.",
      conditional:"The compiled object is current and the register lists a conditional result in this file."
    };
    top+='<p class="mini">'+messages[n.s]+'</p>';
  }
  if (v.services?.length) {
    top+='<details><summary>Service contracts</summary>'+v.services.map(x=>
      '<code class="codebox">'+esc(x.type)+'</code><p>'+esc(x.plan)+'</p>').join("")+'</details>';
  }
  if (n.ref) top+=buttonTo("obligations",n.ref,"View obligation","tasks","action");
  if (page==="obligations" && views.quartic.has(n.id))
    top+=buttonTo("quartic",n.id,"View quartic proof","map","action");
  if (v.module) top+=buttonTo("imports",v.module,"Trace imports","code");
  const scopes=page==="proof"?{...scopeNames,up:"Inputs",down:"Supports"}:scopeNames;
  const controls=Object.entries(scopes).map(([value,label])=>{
    const count=value==="all"?0:limitTo(n.id,value).size-1;
    return '<button data-focus="'+value+'" aria-pressed="'+(value===focus)+'"'+
      (value!=="all"&&!count?" disabled":"")+'>'+label+(value!=="all"?' · '+amount(count):'')+'</button>';
  }).join("");
  const traces=block('<h3>Show on graph</h3><div class="scope">'+controls+'</div>');
  const incoming=page==="imports"?"Imports":page==="obligations"?"Requires":page==="proof"?"Supporting inputs":"Prerequisites";
  const outgoing=page==="imports"?"Imported by":page==="proof"?"Supports":"Used by";
  let related=list(incoming,n.deps)+list(outgoing,n.out);
  if (!n.deps.length && !n.out.length) related=block('<p class="mini">No direct links in this view.</p>');
  if (v.support) related+=list("Shared implementation steps",v.support,"proof");
  if (page==="imports" && catalogue.has(n.id)) {
    related+=list("Registered results",catalogue.get(n.id).map(m=>m.id),"obligations");
  }
  det.innerHTML=block(top)+traces+related;
}

function trimText(s,max,tail=false) {
  if (ctx.measureText(s).width<=max) return s;
  let r=s;
  while(r && ctx.measureText(r+"…").width>max) r=tail?r.slice(1):r.slice(0,-1);
  return tail?"…"+r:r+"…";
}
function splitText(text,max) {
  ctx.font="600 15.3px system-ui, sans-serif";
  if (ctx.measureText(text).width<=max) return [text];
  const tokens=text.split(/(?<=[ ._\/-])/);
  let first="";
  while(tokens.length && ctx.measureText(first+tokens[0]).width<=max) first+=tokens.shift();
  if (!first) {
    first=trimText(tokens[0],max).slice(0,-1);
    tokens[0]=tokens[0].slice(first.length);
  }
  return [first.trim(),trimText(tokens.join("").trim(),max)];
}
function svgNode(n) {
  const {x,y}=layout.slots.get(n.id), {w,h}=CARD;
  const key=esc(n.id);
  const name=splitText(n.t,w-26);
  ctx.font="600 12px system-ui, sans-serif";
  const label=trimText(n.g,w-44);
  const titleParts=name.map((s,i)=>'<text class="name" x="13" y="'+
    ((name.length>1?42:49)+i*18)+'">'+esc(s)+'</text>').join("");
  const attrs=' x="0" y="0" width="'+w+'" height="'+h+'" rx="10"';
  return '<g data-key="'+key+'" class="node '+n.s+'" transform="translate('+(x-w/2)+' '+(y-h/2)+')" '+
    'role="button" tabindex="-1" aria-label="'+esc(title(n)+", "+n.g+", "+statusTitle(n.s))+'">'+
    '<rect class="halo" '+attrs+'/>'+
    '<rect class="card" '+attrs+'/>'+
    '<circle class="status" cx="17" cy="17" r="4.3"/>'+
    '<text class="group" x="28" y="21">'+esc(label)+'</text>'+titleParts+'</g>';
}
function markCurrent() {
  for (const [k,el] of elts) {
    const yes=k===selected;
    el.classList.toggle("is-current",yes);
    el.setAttribute("tabindex",yes?"0":"-1");
    el.setAttribute("aria-pressed",yes?"true":"false");
  }
  emphasize();
}
function emphasize() {
  const key=hover||selected;
  for (const e of lines) {
    const show=e.a===key || e.b===key;
    if (e.hot!==show) {
      e.hot=show;
      e.el.classList.toggle("incident",show);
      e.el.setAttribute("marker-end",show?"url(#headHot)":"url(#head)");
    }
  }
}
function renderScene() {
  lines.length=0; elts.clear();
  $("edges").innerHTML=layout.edges.map(e=>'<path d="'+drawPath(e)+'" class="edge"/>').join("");
  [...$("edges").children].forEach((el,i)=>lines.push({a:layout.edges[i].a,b:layout.edges[i].b,el}));
  $("nodes").innerHTML=visible.map(svgNode).join("");
  for (const el of $("nodes").children) elts.set(el.dataset.key,el);
  markCurrent();
}
$("markers").innerHTML=[["head","#90a4be"],["headHot","#3456d1"]].map(([id,c])=>
  '<marker id="'+id+'" markerWidth="10" markerHeight="10" refX="8.5" refY="5" markerUnits="userSpaceOnUse" orient="auto">'+
  '<path d="M1 1 L9 5 L1 9 Z" fill="'+c+'"/></marker>').join("");

function move(x,y,z) {
  const box=layout.box;
  z=Math.min(2.6,Math.max(.005,z));
  const mx=Math.max(0,wrap.clientWidth/2/z-55), my=Math.max(0,wrap.clientHeight/2/z-50);
  camera={x:Math.max(box.x-mx,Math.min(box.x+box.w+mx,x)),
          y:Math.max(box.y-my,Math.min(box.y+box.h+my,y)),z};
  paint();
}
function paint() {
  const {x,y,z}=camera;
  const tx=wrap.clientWidth*.5-x*z, ty=wrap.clientHeight*.5-y*z;
  world.setAttribute("transform","translate("+tx+" "+ty+") scale("+z+")");
  $("zoom").textContent=(z<.01? (z*100).toFixed(1):Math.round(z*100))+"%";
  wrap.style.backgroundPosition=(tx%20)+"px "+(ty%20)+"px";
  paintMini();
}
function fitRect(box,max=1.15) {
  const pw=wrap.clientWidth, ph=wrap.clientHeight;
  const margin=pw<570?25:62;
  const scale=Math.min((pw-margin)/box.w,(ph-119)/box.h,max);
  move(box.x+box.w/2,box.y+box.h/2+8/scale,scale);
}
function fit() {fitRect(layout.box);}
function home() {
  if (!["quartic","proof"].includes(page) || focus!=="all") {fit();return;}
  const w=wrap.clientWidth,h=wrap.clientHeight;
  if (page==="proof" && layout.slots.has("Main") && layout.slots.has("Witness")) {
    // Show the installed routines next to the FPT theorem on first visit.
    const keys=["Main","Witness"];
    if (w>=620) keys.push("Remaining","Rows","Equations","Extra");
    if (w>=900) keys.push("Run","FPTCost");
    const box=bounds(keys.map(k=>layout.slots.get(k)).filter(Boolean));
    const z=Math.max(.005,Math.min(1.12,(w-(w<620?30:68))/box.w,(h-112)/box.h));
    move(box.x+box.w/2,box.y+(h/2-58)/z,z);
    return;
  }
  const keys=page==="proof" ? ["Main","Run","FPTCost"] :
    ["QuarticMain","QuarticModelsOnly","QuarticEvaluator","QuarticExplicit","QuarticFactors","QuarticNormalize"];
  const region=keys.map(k=>layout.slots.get(k)).filter(Boolean);
  if (!region.length) {fit();return;}
  const box=bounds(region);
  const z=Math.min(1.12,Math.max(w<580?.75:.69,Math.min((w-105)/box.w,(h-122)/box.h)));
  const end=layout.slots.get(selected);
  const x=w<600?end.x:box.x+box.w/2-9;
  move(x,Math.min(box.y+box.h/2, end.y-CARD.h/2+(h/2-(w<600?86:76))/z),z);
}
function goTo(k) {
  const target=layout.slots.get(k);
  if (!target) {fit();return;}
  const z=Math.max(.91, Math.min(1.3,camera.z));
  const offset=target.node.out.length?0:wrap.clientHeight*.18/z;
  move(target.x,target.y+offset,z);
}
function scaleAt(factor, px=wrap.clientWidth/2,py=wrap.clientHeight/2) {
  const {x,y,z}=camera, next=Math.max(.005,Math.min(2.6,z*factor));
  move(x+(px-wrap.clientWidth/2)*(1/z-1/next),
       y+(py-wrap.clientHeight/2)*(1/z-1/next),next);
}
function makeMini() {
  const mini=$("minimap"), box=layout.box;
  const w=mini.clientWidth, h=mini.clientHeight;
  if (!w || !h || !visible.length) { minimap=null; return; }
  const factor=Math.min(3,devicePixelRatio||1)*1.5;
  const buffer=document.createElement("canvas");
  buffer.width=mini.width=Math.round(w*factor);
  buffer.height=mini.height=Math.round(h*factor);
  const s=Math.min((w-8)/box.w,(h-8)/box.h);
  const l=(w-box.w*s)/2-box.x*s, t=(h-box.h*s)/2-box.y*s;
  const g=buffer.getContext("2d");
  g.scale(factor,factor);
  g.translate(l,t);
  g.scale(s,s);
  g.strokeStyle=visible.length>700?"#cbd5e157":"#cbd5e1";
  g.lineWidth=Math.max(1,.55/s);
  for (const e of layout.edges) g.stroke(new Path2D(drawPath(e)));
  for (const v of layout.slots.values()) {
    g.fillStyle=stateColor[v.node.s];
    g.fillRect(v.x-CARD.w/2,v.y-CARD.h/2,CARD.w,CARD.h);
  }
  minimap={buffer, s,l,t,factor,w,h};
}
function paintMini() {
  if (!minimap) return;
  const {s,l,t,w,h,factor,buffer}=minimap;
  const g=$("minimap").getContext("2d");
  g.setTransform(1,0,0,1,0,0);
  g.clearRect(0,0,buffer.width,buffer.height);
  g.drawImage(buffer,0,0);
  g.setTransform(factor,0,0,factor,0,0);
  const {x,y,z}=camera, a=wrap.clientWidth/z*s, b=wrap.clientHeight/z*s;
  const x0=Math.max(.8,x*s+l-a/2), y0=Math.max(.8,y*s+t-b/2);
  const x1=Math.min(w-.8,x*s+l+a/2), y1=Math.min(h-.8,y*s+t+b/2);
  g.fillStyle="#4068ee1d"; g.strokeStyle="#355bd5"; g.lineWidth=1.25;
  const vp=[x0,y0,Math.max(3,x1-x0),Math.max(3,y1-y0)];
  g.fillRect(...vp);g.strokeRect(...vp);
}
function miniMove(e) {
  if (!minimap) return;
  const {s,l,t}=minimap;
  const r=$("minimap").getBoundingClientRect();
  move((e.clientX-r.left-l)/s,(e.clientY-r.top-t)/s,camera.z);
}
const fingers=new Map();
function fingerStart(e) {
  if (e.button!==0) return;
  clearHover();closeSearch();
  const k=e.target.closest(".node")?.dataset.key;
  fingers.set(e.pointerId,{x:e.clientX,y:e.clientY});
  wrap.setPointerCapture(e.pointerId);
  drag={x:e.clientX,y:e.clientY,k,c:{...camera},moved:fingers.size>1,time:e.timeStamp};
  if (fingers.size===2) {
    const [p,q]=[...fingers.values()];
    drag.distance=Math.hypot(q.x-p.x,q.y-p.y);
    drag.x=(p.x+q.x)/2;drag.y=(p.y+q.y)/2;
  }
}
function fingerMove(e) {
  if (!drag || !fingers.has(e.pointerId)) return;
  fingers.set(e.pointerId,{x:e.clientX,y:e.clientY});
  const c=drag.c;
  if (fingers.size===2 && drag.distance) {
    const [p,q]=[...fingers.values()];
    const rect=wrap.getBoundingClientRect();
    const u=rect.left+rect.width/2, v=rect.top+rect.height/2;
    const k=Math.max(.005,Math.min(2.6,c.z*Math.hypot(p.x-q.x,p.y-q.y)/drag.distance));
    move(c.x+(drag.x-u)/c.z-((p.x+q.x)*.5-u)/k,
         c.y+(drag.y-v)/c.z-((p.y+q.y)*.5-v)/k,k);
    return;
  }
  if (fingers.size!==1) return;
  const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
  if (Math.hypot(dx,dy)>4) drag.moved=true;
  if (drag.moved) {
    wrap.classList.add("grabbing");
    move(c.x-dx/c.z,c.y-dy/c.z,c.z);
  }
}
let lastTap;
function fingerEnd(e) {
  fingers.delete(e.pointerId);
  if (!drag) return;
  if (fingers.size===1) {
    const p=[...fingers.values()][0];
    drag={...p,c:{...camera},moved:true};return;
  }
  const {k,moved}=drag;
  drag=null;wrap.classList.remove("grabbing");
  if (moved || e.type==="pointercancel") return;
  if (k) {
    const dbl=lastTap?.id===k && e.timeStamp-lastTap.when<380;
    lastTap={id:k,when:e.timeStamp};
    choose(k);
    if (dbl) changeFocus(focus==="near"?"all":"near");
  }
}
wrap.addEventListener("pointerdown",fingerStart);
wrap.addEventListener("pointermove",fingerMove);
for (const event of ["pointerup","pointercancel"]) wrap.addEventListener(event,fingerEnd);
wrap.addEventListener("wheel",e=>{
  e.preventDefault(); clearHover();
  const r=wrap.getBoundingClientRect();
  scaleAt(Math.exp(-Math.max(-220,Math.min(220,e.deltaY*(e.deltaMode===1?18:1)))*.00175),e.clientX-r.left,e.clientY-r.top);
},{passive:false});
$("minimap").onpointerdown=e=>{
  $("minimap").setPointerCapture(e.pointerId); miniMove(e);
};
$("minimap").onpointermove=e=>{if($("minimap").hasPointerCapture(e.pointerId)) miniMove(e);};
new ResizeObserver(()=>{if (layout) {makeMini();paint();}}).observe(wrap);

function clearHover() {
  clearTimeout(tooltipTimer);
  $("tooltip").hidden=true;
  if (hover) {hover=null;emphasize();}
}
wrap.addEventListener("pointerover",e=>{
  const key=e.target.closest(".node")?.dataset.key;
  if (!key || drag || e.pointerType!=="mouse" || key===hover) return;
  clearHover(); hover=key; emphasize();
  const p=index.get(key), r=wrap.getBoundingClientRect();
  const x=e.clientX-r.left, y=e.clientY-r.top;
  tooltipTimer=setTimeout(()=>{
    if (hover!==key) return;
    const box=$("tooltip");
    box.innerHTML=esc(title(p))+'<small>'+esc(p.g)+' · '+statusTitle(p.s)+' · '+p.deps.length+' in · '+p.out.length+' out</small>';
    box.hidden=false;
    box.style.left=Math.max(6,Math.min(x+14,r.width-box.offsetWidth-7))+"px";
    box.style.top=(y+box.offsetHeight+28<r.height?y+16:y-10-box.offsetHeight)+"px";
  },410);
});
wrap.addEventListener("pointerout",e=>{
  if (e.relatedTarget?.closest?.(".node")?.dataset.key!==hover) clearHover();
});
function closeSearch() {
  $("hits").hidden=true;
  searchInput.setAttribute("aria-expanded","false");
  searchInput.removeAttribute("aria-activedescendant");
  searchInput.value="";
  activeHits=[];cursor=0;
}
function showCursor() {
  const els=$("hits").querySelectorAll(".hit");
  els.forEach((el,i)=>el.setAttribute("aria-selected",i===cursor?"true":"false"));
  if (els[cursor]) {
    searchInput.setAttribute("aria-activedescendant",els[cursor].id);
    els[cursor].scrollIntoView({block:"nearest"});
  }
}
function lookup() {
  const q=normal(searchInput.value);
  const parts=q.split(/\s+/);
  const score=n=>
    normal(n.id)===q?0:normal(n.t)===q?1:normal(n.t).startsWith(q)?2:
    normal(n.id).startsWith(q)?3:normal(n.t).includes(q)?4:5;
  const hits=[...index.values()].filter(n=>parts.every(p=>n.keywords.includes(p)));
  if (q) hits.sort((a,b)=>score(a)-score(b)||a.t.length-b.t.length);
  activeHits=hits.slice(0,60);
  cursor=0;
  $("hits").innerHTML='<div class="hit-title">'+
    (hits.length? (hits.length>60?"First 60 of "+amount(hits.length):amount(hits.length))+
       (hits.length===1?" match":" matches") : "No match in this view")+"</div>"+
    activeHits.map((n,i)=>'<div class="hit" id="result-'+i+'" role="option" data-result="'+i+'">'+
      dot(n.s)+'<span>'+esc(title(n))+'<small>'+esc(n.g)+
      (page==="imports"?"":" · "+esc(n.id))+'</small></span>'+ico("forward")+'</div>').join("");
  $("hits").hidden=false;
  searchInput.setAttribute("aria-expanded","true");
  showCursor();
}
function pickHit(i) {
  if (!activeHits[i]) return;
  const k=activeHits[i].id;
  searchInput.blur();choose(k,true);
  if (compact.matches) showInfo(false);
}
searchInput.oninput=lookup;
searchInput.onfocus=lookup;
searchInput.onclick=()=>{if ($("hits").hidden)lookup();};
searchInput.onkeydown=e=>{
  if (e.key==="Escape") {e.preventDefault();closeSearch();searchInput.blur();}
  if (e.key==="Enter") {e.preventDefault();pickHit(cursor);}
  if (e.key==="ArrowDown"||e.key==="ArrowUp") {
    e.preventDefault();
    cursor=Math.max(0,Math.min(activeHits.length-1,cursor+(e.key==="ArrowDown"?1:-1)));
    showCursor();
  }
  if(e.key==="Tab")closeSearch();
};
$("hits").onclick=e=>{
  const hit=e.target.closest("[data-result]");
  if (hit) pickHit(Number(hit.dataset.result));
};
document.addEventListener("pointerdown",e=>{
  if (!e.target.closest(".search-wrap")) closeSearch();
});
$("how").onclick=()=>{$("guide").showModal();};
$("guide").onclick=e=>{if(e.target===$("guide"))$("guide").close();};
$("states").onclick=e=>{
  const k=e.target.closest("[data-state]")?.dataset.state;
  if (!k) return;
  if (statuses.has(k)) statuses.delete(k); else statuses.add(k);
  filter();
};
$("group").onchange=e=>{group=e.target.value;filter();};
function clearFilters() {
  group="";statuses=new Set(names);focus="all";
  $("group").value="";filter();
}
$("counts").onclick=e=>{if(e.target.closest("#unfilter")) clearFilters();};
$("clearFilters").onclick=clearFilters;
$("resetView").onclick=()=>openView(page);
$("less").onclick=()=>scaleAt(1/1.23);
$("more").onclick=()=>scaleAt(1.23);
$("zoom").onclick=()=>scaleAt(1/camera.z);
$("fitAll").onclick=fit;
$("locateNode").onclick=()=>goTo(selected);
$("openInfo").onclick=()=>showInfo(true);
$("hideInfo").onclick=()=>showInfo(false);
undo.onclick=()=>travel(-1);redo.onclick=()=>travel(1);
det.onclick=e=>{
  const to=e.target.closest("[data-jump]");
  if (to) {
    const {view,jump}=to.dataset;
    if (view===page) choose(jump,true);
    else {openView(view,jump);showInfo(!compact.matches);}
    return;
  }
  const f=e.target.closest("[data-focus]");
  if(f)changeFocus(f.dataset.focus);
};
for (const tab of document.querySelectorAll("nav button")) {
  tab.onclick=()=>openView(tab.dataset.page);
}
document.querySelector(".brand").onclick=e=>{e.preventDefault();openView("quartic");};
document.addEventListener("keydown",e=>{
  if (e.ctrlKey || e.metaKey || e.altKey || $("guide").open ||
      e.target.matches("input,select,textarea")) return;
  const a=e.key.toLowerCase();
  if (a==="/" ) {e.preventDefault();searchInput.focus();lookup();return;}
  if (a==="?") {$("guide").showModal();return;}
  if (a==="escape") {
    if (focus!=="all") changeFocus("all");
    else if (compact.matches) showInfo(false);
    return;
  }
  if (a==="f") fit();
  if (a==="c") goTo(selected);
  if (a==="0") openView(page);
  if (a==="+"||a==="=")scaleAt(1.2);
  if (a==="-"||a==="_")scaleAt(1/1.2);
  if (e.target.closest(".node") && (a==="enter" || a===" ")) {
    e.preventDefault();choose(e.target.closest(".node").dataset.key,true);
  }
  if (wrap.contains(e.target)) {
    const dx=Number(a==="arrowright")-Number(a==="arrowleft");
    const dy=Number(a==="arrowdown")-Number(a==="arrowup");
    if (dx||dy) {
      e.preventDefault(); move(camera.x+70*dx/camera.z,camera.y+70*dy/camera.z,camera.z);
    }
  }
});
window.addEventListener("hashchange",fromHash);
compact.addEventListener("change",()=>{showInfo(!compact.matches);home();});
fromHash();
