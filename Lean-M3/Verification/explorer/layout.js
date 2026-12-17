// The vertical direction is fixed. Long arrows use narrow routing slots.
const CARD = {w:225, h:66, pitch:106, gap:24};
function arrange(items) {
  const {w, h, pitch, gap} = CARD;
  const slots = new Map(), edges = [], ranks = [], solo = [];
  const make = (node, depth) => {
    const row = ranks[depth] ??= [];
    const v = {node, depth, x:0, y:depth*pitch, order:row.length, half:node ? w/2 : 3,
               above:[], below:[]};
    row.push(v);
    return v;
  };
  const visible = new Set(items.map(n => n.id));
  function insert(n) {
    if (slots.has(n.id)) return slots.get(n.id);
    const children = n.out.filter(k => visible.has(k)).map(k => insert(index.get(k)));
    const depth = children.reduce((m, c) => Math.max(m, 1+c.depth), 0);
    const v = make(n, depth);
    slots.set(n.id,v);
    return v;
  }
  for (const node of items) {
    if (node.out.some(x => visible.has(x)) || node.deps.some(x => visible.has(x))) {
      insert(node);
    } else {
      solo.push(node);
    }
  }
  const route = items.length < 700;
  for (const node of items) {
    const end = slots.get(node.id);
    for (const k of node.deps) {
      const start = slots.get(k);
      if (!start || !end) continue;
      const via = [start];
      let p = start;
      if (route) {
        for (let j = start.depth-1; j > end.depth; --j) {
          const d = make(null,j);
          p.below.push(d);
          d.above.push(p);
          via.push(d);
          p = d;
        }
      }
      p.below.push(end);
      end.above.push(p);
      via.push(end);
      edges.push({a:k, b:node.id, via});
    }
  }
  const up = ranks.slice().reverse();
  const mean = (arr, field, fallback) => arr.length ?
    arr.reduce((a,v) => a+v[field], 0)/arr.length : fallback;
  // Alternate sweeps to group siblings and reduce crossings.
  for (let i=0; i<(route ? 10 : 4); ++i) {
    const field = i%2 ? "below" : "above";
    for (const row of i%2 ? ranks : up) {
      for (const v of row) v.ideal = mean(v[field],"order",v.order);
      row.sort((a,b) => a.ideal - b.ideal);
      row.forEach((v,j) => v.order=j);
    }
  }
  for (const row of ranks) {
    let right = 0;
    for (const v of row) {
      v.offset = right+v.half;
      right += 2*v.half + gap;
    }
    for (const v of row) v.x = v.offset - (right-gap)/2;
  }
  // Least-squares alignment subject to disjoint intervals on each row.
  function straighten(row, field) {
    const pools = [];
    for (const [j, v] of row.entries()) {
      const near = v[field], far = v[field === "above" ? "below" : "above"];
      const weight = 1 + near.length + far.length;
      const goal = mean(near,"x",mean(far,"x",v.x))*.73+mean(far,"x",v.x)*.27;
      const next = {first:j, last:j, target:goal-v.offset, weight};
      while (pools.length && pools.at(-1).target > next.target) {
        const p = pools.pop();
        next.first = p.first;
        next.target = (next.target*next.weight+p.target*p.weight)/(p.weight+next.weight);
        next.weight += p.weight;
      }
      pools.push(next);
    }
    for (const p of pools) {
      for (let i=p.first; i<=p.last; i++) row[i].x = row[i].offset+p.target;
    }
  }
  for (let i=0; i<(route?16:5); ++i) {
    for (const row of i%2 ? ranks : up) straighten(row, i%2 ? "below":"above");
  }
  // Align a linear conclusion with the center of the last branching row.
  // Routing slots for long hypotheses must not pull the entire chain aside.
  if (page==="proof" && items.length===index.size && ranks.every(row=>row.length<12)) {
    const branch = ranks.findIndex(row => row.filter(v=>v.node).length>=3);
    if (branch>0) {
      const dense=ranks[branch].filter(v=>v.node);
      const center=(dense[0].x+dense.at(-1).x)/2;
      for (let level=branch-1; level>=0; --level) {
        const row=ranks[level], n=row.filter(v=>v.node).length;
        let seen=0, lane=0;
        for (const v of row) {
          if (v.node) {
            v.x=center+(seen++-(n-1)/2)*(w+gap+33);
          } else if (!seen) {
            v.x=center-(n-1)/2*(w+gap+33)-w/2-55-(row.length-n-1-lane++)*64;
          } else {
            const room=seen===n ? w/2+55 : (w+gap+33)/2;
            v.x=center+(seen-1-(n-1)/2)*(w+gap+33)+room+lane++*14;
          }
        }
      }
    }
  }
  const pack = Math.max(1,Math.ceil(Math.sqrt(solo.length*.72)));
  const isolatedY = (ranks.length ? (ranks.length+1)*pitch : 0);
  solo.forEach((node,i) => {
    const j = Math.floor(i/pack);
    const cols = Math.min(pack,solo.length-j*pack);
    slots.set(node.id,{node,x:(i%pack-(cols-1)/2)*(w+gap),y:isolatedY+j*(h+gap)});
  });
  for (const v of slots.values()) {
    v.x = Math.round(v.x);
    v.y = Math.round(v.y);
  }
  const box=bounds([...slots.values()]);
  // Intermediate lanes of a long arrow can run outside the card bounds.
  let left=box.x, right=box.x+box.w;
  for (const edge of edges) for (const point of edge.via) {
    left=Math.min(left,point.x-3);
    right=Math.max(right,point.x+3);
  }
  box.x=left;
  box.w=right-left;
  return {slots,edges,box};
}

function bounds(slots) {
  if (!slots.length) return {x:0,y:0,w:1,h:1};
  let l=Infinity, t=Infinity, r=-Infinity, b=-Infinity;
  for (const p of slots) {
    l=Math.min(l,p.x); t=Math.min(t,p.y);
    r=Math.max(r,p.x); b=Math.max(b,p.y);
  }
  return {x:l-CARD.w/2, y:t-CARD.h/2, w:r-l+CARD.w, h:b-t+CARD.h};
}

function drawPath(e) {
  if(e.route)return rounded(e.route);
  const {h}=CARD;
  let x=e.via[0].x, y=e.via[0].y-h/2-1;
  let path="M"+x+","+y;
  for (let i=1; i<e.via.length; ++i) {
    const v=e.via[i], end=i === e.via.length-1;
    const ty=v.y+(end?h/2+2:0), previous=e.via[i-1];
    const y1=previous.y-h/2-2, y2=v.y+h/2+2;
    if (y1<y) path+=" V"+y1;
    const target=Math.round(v.x);
    if (Math.abs(v.x-x)<1.5) {
      path+=" L"+target+","+ty;
    } else {
      const bend=Math.min((y1-y2)*.7,110);
      path+=" C"+x+","+(y1-bend)+" "+target+","+(y2+bend)+" "+target+","+y2;
      if (y2>ty) path+=" V"+ty;
    }
    x=target; y=ty;
  }
  return path;
}

// Align the direct neighbors of a busy module in rows. Route long connections
// in the gutters so they cannot cross an intervening card.
function directLayout(items){
  const {w,h}=CARD, slots=new Map(), edges=[];
  const root=items.find(n=>n.id===key);
  const mid={x:0,y:0,node:root};
  slots.set(key,mid);
  const sides=[items.filter(n=>root.deps.includes(n.id)),items.filter(n=>n.deps.includes(key))];
  const count=sides[0].length+sides[1].length;
  const ratio=canvas.clientWidth/Math.max(260,canvas.clientHeight);
  const cols=Math.max(2,Math.ceil(Math.sqrt(count*ratio*.42)));
  const gap=34, pitch=h+44, step=w+gap;
  let extent=0;
  for(let dir=0;dir<2;dir++){
    const sign=dir===0?1:-1;
    const names=sides[dir];
    const width=Math.min(cols,names.length);
    const span=width*step;
    for(const [i,n] of names.entries()){
      const row=Math.floor(i/width),column=i%width;
      const x=(column-(width-1)/2)*step, y=sign*(row*pitch+pitch+17);
      const v={x,y,node:n};
      slots.set(n.id,v);
      const move=x<0?-1:1;
      const lane=x+move*(w/2+gap/2);
      extent=Math.max(extent,Math.abs(lane));
      const points=[[lane,y-sign*(h/2+22)],[lane,sign*(h/2+27)]];
      const tip=lane/Math.max(span,1)*w*.85;
      const from=[x,y-sign*(h/2+2)],to=[tip,sign*(h/2+2)];
      const coords=[[from[0],from[1]],[from[0],points[0][1]],...points,
                    [tip,points[1][1]],to].filter((a,i,l)=>!i||a[0]!==l[i-1][0]||a[1]!==l[i-1][1]);
      if(dir)coords.reverse();
      const [a,b]=dir?[mid,v]:[v,mid];
      edges.push({a:a.node.id,b:b.node.id,via:[a,b],route:coords});
    }
  }
  const box=bounds([...slots.values()]);
  box.x=-extent-5;box.w=2*extent+10;
  return {slots,edges,box};
}
function rounded(points){
  let s="M"+points[0].join(",");
  function approach(a,b){
    const q=Math.min(.45,9/(Math.hypot(a[0]-b[0],a[1]-b[1])||1));
    return [a[0]+(b[0]-a[0])*q,a[1]+(b[1]-a[1])*q].join(",");
  }
  for(let i=1;i<points.length-1;i++){
    const v=points[i];
    s+=" L"+approach(v,points[i-1])+" Q"+v.join(",")+" "+approach(v,points[i+1]);
  }
  return s+" L"+points.at(-1).join(",");
}
