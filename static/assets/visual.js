// LeanSim robot profiles. All dimensions, poses and examples come from the local catalogue.
const ns = 'http://www.w3.org/2000/svg';
const finite = Number.isFinite, pi = Math.PI;
const xyz = p => Array.isArray(p) && p.length === 3 && p.every(finite);
const length = (a,b) => Math.hypot(...a.map((x,i) => x-b[i]));
const fmt = (v,k=4) => Math.abs(v) < 1e-10 ? '0' : String(Number(v.toPrecision(k))).replace(/^-/, '−');
const mm = v => fmt(1000*v,5)+' mm';
const plain = v => typeof v === 'string' ? v : '';
function el(tag,cls,s) {
  const node = document.createElement(tag);
  if (cls) node.className = 'lsrv-'+cls;
  if (s != null) node.textContent = s;
  return node;
}
function add(root,tag,attrs={},s) {
  const node = document.createElementNS(ns,tag);
  for (const [k,v] of Object.entries(attrs)) node.setAttribute(k,String(v));
  if (s != null) node.textContent = s;
  root.append(node);
  return node;
}
const line = (r,x1,y1,x2,y2,c='rule') => add(r,'line',{x1,y1,x2,y2,class:'lsrv-'+c});
const dot = (r,x,y,size,c) => add(r,'circle',{cx:x,cy:y,r:size,class:'lsrv-'+c});
const label = (r,x,y,t,c='type',anchor='middle') =>
  add(r,'text',{x,y,class:'lsrv-'+c,'text-anchor':anchor},t);
const path = (r,d,c) => add(r,'path',{d,class:'lsrv-'+c});
const polygon = (r,p,c) => add(r,'polygon',{points:p.map(([x,y])=>x+','+y).join(' '),class:'lsrv-'+c});
const color = i => i ? 'accent' : 'ink';
function hit(root,i,x,y,title) {
  const node = dot(root,x,y,18,'hit');
  node.setAttribute('data-point',String(i));
  add(node,'title',{},title);
}
function ruler(root,x0,x1,y,txt,active=true) {
  const c = color(active);
  line(root,x0,y,x1,y,c);
  for (const [x,s] of [[x0,1],[x1,-1]]) {
    line(root,x,y-8,x,y+8,c);
    polygon(root,[[x,y],[x+s*8,y-3],[x+s*8,y+3]],c);
  }
  label(root,(x0+x1)/2,y-12,txt,active?'redtype':'type');
}
function grid(root) {
  for (let x=40;x<480;x+=40) line(root,x,14,x,306,'grid');
  for (let y=40;y<320;y+=40) line(root,14,y,466,y,'grid');
  for (const x of [40,440]) for (const y of [40,280]) {
    line(root,x-4,y,x+4,y); line(root,x,y-4,x,y+4);
  }
}
function validate(g,row) {
  if (!g || g.id !== row.id || g.kind !== row.geometry_kind || g.units !== 'm' ||
      !Array.isArray(g.points) || !g.points.every(xyz) || g.points.length < 2 ||
      !Array.isArray(g.labels) || g.labels.length !== g.points.length ||
      !Array.isArray(g.segments) || !g.segments.length || !g.segments.every(s =>
        Array.isArray(s) && s.length === 2 && s.every(i => Number.isInteger(i) && i >= 0 && i < g.points.length)
        && length(...s.map(i=>g.points[i])) > 0)) return false;
  if (['fk','parked'].includes(g.kind)) return g.q?.length > 0 &&
    g.q.length + (g.kind==='parked'?3:1) === g.points.length && g.q.every(finite) &&
    g.q_units?.length === g.q.length && g.axis?.length === g.q.length && g.axis.every(xyz);
  return ({lengths:3,stroke:2,travel:2,rotors:5,wheelbase:2})[g.kind] === g.points.length;
}

// Fixed orthographic projection. Choose the widest horizontal spread for the initial view.
function camera(points,view) {
  const centre = i => points.reduce((a,p)=>a+p[i],0)/points.length;
  const X=centre(0), Y=centre(1);
  let a=0,b=0;
  for (const p of points) {
    const x=p[0]-X, y=p[1]-Y;
    a+=x*x-y*y; b+=2*x*y;
  }
  const az = view==='top'?0:Math.atan2(b,a)*.5 + (view==='side'?pi/2:.20);
  const elv = view==='top'?pi/2:view==='side'?0:.23;
  const c=Math.cos(az),s=Math.sin(az),e=Math.sin(elv),f=Math.cos(elv);
  return ([x,y,z])=>[x*c+y*s, (x*s-y*c)*e-z*f, (x*s-y*c)*f+z*e];
}
function hull(points) {
  const half = source => {
    const list=[];
    for (const p of source) {
      while (list.length>1) {
        const b=list.at(-1),a=list.at(-2);
        if ((b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])>0) break;
        list.pop();
      }
      list.push(p);
    }
    return list.slice(0,-1);
  };
  points.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  return half(points).concat(half(points.reverse()));
}
function solid(body,project) {
  // Project a box or a sampled circular silhouette. R maps local axes into the model frame.
  if (!xyz(body.center) || body.R?.length!==3 || !body.R.every(xyz)) throw Error('Invalid solid');
  const v=project(body.center), points=[];
  const local=(x,y,z)=>project(body.R.map(([a,b,c],i)=>body.center[i]+a*x+b*y+c*z));
  for (const s of [-1,1]) {
    if (body.kind==='box' && xyz(body.half)) {
      const [a,b,c]=body.half;
      for (const t of [-1,1]) for (const u of [-1,1]) points.push(local(a*s,b*t,c*u));
    } else if (['sphere','cylinder','capsule'].includes(body.kind) && body.radius>0 &&
               finite(body.radius) && finite(body.half_length)) {
      const z=s*body.half_length, centre=local(0,0,z);
      for (let i=0;i<32;i++) {
        const x=body.radius*Math.cos(pi*i/16), y=body.radius*Math.sin(pi*i/16);
        points.push(body.kind==='cylinder'?local(x,y,z):[x+centre[0],y+centre[1],centre[2]]);
      }
    } else throw Error('Unsupported solid');
  }
  return {z:v[2],outline:hull(points)};
}
function rig(root,g,active,view,small) {
  const project=camera(g.points,view), pts=g.points.map(project);
  const shapes=(g.primitives||[]).map(b=>solid(b,project)).sort((a,b)=>a.z-b.z);
  const all=pts.concat(shapes.flatMap(s=>s.outline));
  const bounds=i=>[Math.min(...all.map(p=>p[i])),Math.max(...all.map(p=>p[i]))];
  const [x0,x1]=bounds(0), [y0,y1]=bounds(1);
  const scale=Math.min(376/Math.max(1e-8,x1-x0),216/Math.max(1e-8,y1-y0));
  const place=([x,y])=>[240+(x-(x0+x1)/2)*scale,150+(y-(y0+y1)/2)*scale];
  const p=pts.map(place);
  for (const s of shapes) polygon(root,s.outline.map(place),'solid');
  const edges=[...g.segments].sort(([a,b],[c,d])=>pts[a][2]+pts[b][2]-pts[c][2]-pts[d][2]);
  const fitted=shapes.length>0;
  for (const [a,b] of edges) {
    if (fitted) line(root,...p[a],...p[b],'skeleton');
    else {
      line(root,...p[a],...p[b],'link');
      line(root,...p[a],...p[b],'inlay');
      line(root,...p[a],...p[b],'spine');
    }
  }
  for (const [i,[x,y]] of p.entries()) {
    const r=fitted?4:i===0?8:9;
    dot(root,x,y,r,'joint'); dot(root,x,y,r*.36,'bore');
    if (!fitted && g.axis[i-1]) {
      const [u,v]=project(g.axis[i-1]);
      line(root,x-u*14,y-v*14,x+u*14,y+v*14,'axis');
    }
  }
  const [x,y]=p[active], dir=x>240?-1:1;
  const upper=y>147, dy=upper?-31:31;
  dot(root,x,y,fitted?9:15,'halo'); dot(root,x,y,fitted?4:6,'target');
  if (!small) {
    const end=x+dir*49;
    path(root,'M'+x+' '+y+'l'+dir*24+' '+dy+'h'+dir*25,'accent');
    label(root,end+dir*6,y+dy+5,active===0?'0':active<=g.q.length?'J'+active:'W'+(active-g.q.length),
          'redtype',dir>0?'start':'end');
    const d=76/scale, order=10**Math.floor(Math.log10(d));
    const span=order*[5,2,1].find(k=>k*order<=d);
    if (finite(span) && span>1e-7) {
      const right=22+span*scale;
      line(root,22,298,right,298,'ink');
      for (const u of [22,right]) line(root,u,293,u,303,'ink');
      label(root,right+9,303,mm(span),'type','start');
    }
    for (const [i,c] of ['x','y','z'].entries()) {
      const axis=project([0,1,2].map(k=>Number(k===i)));
      const [u,v]=axis;
      if (Math.hypot(u,v)<.15) continue;
      line(root,429,273,429+20*u,273+20*v,'rule');
      label(root,429+30*u,278+30*v,c,'type');
    }
    p.forEach(([u,v],i)=>hit(root,i,u,v,g.labels[i]));
  }
}


function measure(root,g,small) {
  const d=length(g.points[0],g.points[1]);
  if (g.kind==='rotors') {
    // Top view. No diameter is implied by a shaft marker.
    const p=g.points.map(([x,y])=>[240-145*y/d,160-145*x/d]);
    const corners=p.slice(1);
    for (let i=0;i<4;i++) line(root,...corners[i],...corners[(i+1)%4],'guide');
    for (const [a,b] of g.segments) {
      line(root,...p[a],...p[b],'link');
      line(root,...p[a],...p[b],'inlay');
      const [x,y]=p[b];
      dot(root,x,y,14,'joint'); dot(root,x,y,5,'bore');
      if (!small) label(root,x+(x>240?23:-23),y+5,'R'+b,'type',x>240?'start':'end');
    }
    dot(root,240,160,20,'joint'); dot(root,240,160,9,'target');
    if (!small) {
      const [x,y]=p[4];
      line(root,262,182,x+22,y+22,'accent');
      label(root,x+39,144,mm(d),'redtype');
    }
    return;
  }
  if (g.kind==='wheelbase') {
    if (!finite(g.wheel_radius) || g.wheel_radius<=0) throw Error('Wheel radius missing');
    const r=g.wheel_radius;
    // Parallel axles viewed slightly off the centreline. Wheel widths are omitted.
    const scale=Math.min(328/(d+.62*r),79/r);
    const w=scale*d*.95, h=scale*r;
    line(root,240-w/2,152,240+w/2,152,'link');
    line(root,240-w/2,152,240+w/2,152,'inlay');
    for (const u of [240-w/2,240+w/2]) {
      add(root,'ellipse',{cx:u,cy:152,rx:.31*h,ry:h,class:'lsrv-solid'});
      line(root,u,152-h-16,u,152+h+16,'guide');
      line(root,u,152+h,u,263,'guide');
      dot(root,u,152,8,'joint'); dot(root,u,152,3,'target');
    }
    line(root,44,152+h,436,152+h,'rule');
    ruler(root,240-w/2,240+w/2,272,mm(d));
    if (!small) label(root,240,75,'r '+mm(r));
    return;
  }
  if (g.kind==='lengths') {
    const b=length(g.points[1],g.points[2]);
    const middle=54+372*d/(d+b);
    for(const [x,w,dim] of [[54,middle,d],[middle,426,b]]) {
      line(root,x,156,w,156,'link'); line(root,x,156,w,156,'inlay');
      ruler(root,x,w,222,mm(dim),false);
    }
    for(const x of [54,middle,426]) {
      line(root,x,116,x,240,'guide'); dot(root,x,156,10,'joint');
      dot(root,x,156,x===middle?6:3,x===middle?'target':'bore');
    }
    if (!small) for(const [i,t] of ['Hip','Knee','Distal'].entries()) label(root,[54,middle,426][i],101,t);
    return;
  }
  if (g.kind==='travel') {
    // Two end positions of one measurement. No reconstructed cup outline.
    line(root,215,45,215,275,'guide');
    for(const y of [68,252]) {
      line(root,94,y,345,y,'guide'); line(root,140,y,290,y,'link');
      line(root,140,y,290,y,'inlay'); dot(root,215,y,7,'joint');
    }
    for(let i=0;i<=20;i++) {
      const y=68+9.2*i;
      line(root,114,y,i%5?125:135,y,'rule');
    }
    line(root,327,68,327,252,'accent');
    for (const [y,s] of [[68,1],[252,-1]]) polygon(root,[[327,y],[323,y+s*10],[331,y+s*10]],'accent');
    label(root,345,166,mm(d),'redtype','start');
    return;
  }
  line(root,44,151,436,151,'guide');
  line(root,240,59,240,257,'guide');
  for(const [x,sign] of [[86,-1],[394,1]]) {
    line(root,x,82,x,251,'guide');
    line(root,x+sign*7,85,x+sign*7,192,'link');
    line(root,x+sign*7,86,x+sign*7,191,'inlay');
    for(let i=0;i<6;i++) line(root,x+sign*16,99+i*14,x+sign*22,93+i*14);
    line(root,x,136,x,166,'accent');
  }
  ruler(root,86,394,230,mm(d));
}

function optionsFor(row) {
  const joints=Array.isArray(row.ranges)?row.ranges:[];
  // One chart axis has one unit. Never put metres and radians or forces and torques on one scale.
  for(const [lo,hi,title] of [['lower','upper','Joint travel'],[null,'peak','Peak effort'],[null,'speed','Speed limit']]) {
    const rows=joints.map(j=>({name:plain(j.name),low:lo?j[lo]?.value:0,
      high:j[hi]?.value,unit:plain(j[hi]?.unit),kind:plain(j[hi]?.kind),
      lowUnit:lo?plain(j[lo]?.unit):plain(j[hi]?.unit),lowKind:lo?plain(j[lo]?.kind):''}));
    if (rows.length && rows.every(v=>finite(v.low)&&finite(v.high)&&v.low<v.high&&v.unit&&
        v.unit===v.lowUnit&&v.unit===rows[0].unit)) return {title,rows,lo};
  }
  return null;
}
function rangePlot(root,chart,index,small) {
  const rows=chart.rows, unit=rows[0].unit;
  const lo=Math.min(0,...rows.map(r=>r.low)), hi=Math.max(0,...rows.map(r=>r.high));
  const Y=v=>254-184*(v-lo)/(hi-lo), dx=362/rows.length;
  const width=Math.min(24,.6*dx), marks=[lo,hi];
  if(lo<0&&hi>0&&Math.min(Y(0)-Y(hi),Y(lo)-Y(0))>22) marks.push(0);
  for(const v of marks) {
    line(root,84,Y(v),452,Y(v),v===0?'rule':'guide');
    label(root,74,Y(v)+5,fmt(v,3),'type','end');
  }
  label(root,74,38,unit,'type','end');
  for(const [i,v] of rows.entries()) {
    const x=88+dx*(i+.5), y=Y(v.high), h=Y(v.low)-y;
    add(root,'rect',{x:x-width/2,y,width,height:h, class:i===index?'lsrv-target':'lsrv-column'});
    if (i===index||i===0||i===rows.length-1||dx>35) {
      if (i===index||Math.abs(i-index)*dx>28)
        label(root,x,282,String(i+1),i===index?'redtype':'type');
    }
    if(!small) {
      const rect=add(root,'rect',{x:x-dx/2,y:57,width:dx,height:222,class:'lsrv-hit','data-point':i});
      add(rect,'title',{},v.name+' · '+fmt(v.low)+' … '+fmt(v.high)+' '+unit);
    }
  }
}
function clockPlot(root,period,small) {
  line(root,60,166,420,166,'rule');
  for(let i=0;i<=4;i++) {
    const x=60+90*i;
    line(root,x,111,x,195,i===1?'accent':'ink');
    dot(root,x,166,7,i===1?'target':'bore');
    if (!small) label(root,x,225,fmt(period*1000*i)+' ms');
  }
  ruler(root,60,150,90,fmt(period*1000)+' ms');
}


const titles = {fk:'Joint frames',parked:'Parked arm',wheelbase:'Axle and wheels',
  rotors:'Rotor centres',lengths:'Leg dimensions',stroke:'Jaw stroke',travel:'Cup travel'};
function description(g,i) {
  const pts=g.points, d=length(pts[0],pts[1]);
  if (g.q.length) {
    const coordinates=pts[i].map((v,k)=>'xyz'[k]+' '+fmt(1000*v,5)).join('   ')+' mm';
    if (i===0) return ['Reference frame',coordinates];
    if (i>g.q.length) return ['Radius '+mm(g.wheel_radius),coordinates];
    const value=g.q[i-1], unit=g.q_units[i-1], [lo,hi]=g.joint_limits[i-1];
    const format=x=>unit==='m'?mm(x):fmt(x,5)+' rad';
    const stops=finite(lo)&&finite(hi)?'  ·  '+format(lo)+' to '+format(hi):'';
    return ['q = '+format(value)+stops,coordinates];
  }
  if(g.kind==='lengths') return ['Hip to knee '+mm(d),'Knee to distal joint '+mm(length(pts[1],pts[2]))];
  if(g.kind==='wheelbase') return ['Wheel centres '+mm(d),'Wheel radius '+mm(g.wheel_radius)];
  if(g.kind==='rotors') return ['Centre to shaft '+mm(length(pts[0],pts[i])),'Adjacent spacing '+mm(length(pts[1],pts[2]))];
  return [(g.kind==='stroke'?'Opening ':'Travel ')+mm(d)];
}
function selected(chart,i) {
  const v=chart.rows[i], evidence=[...new Set([v.lowKind,v.kind].filter(Boolean))].join(' / ');
  return [(chart.lo?fmt(v.low)+' to ':'')+fmt(v.high)+' '+v.unit, evidence];
}
function pickLabel(g,i) {
  if(i===0 || i>g.q.length) return plain(g.labels[i]);
  return 'J'+i+'  ·  '+plain(g.labels[i]);
}

// The untrusted catalogue is never interpreted as markup, selectors, URLs or JavaScript.
export function drawRobot(container,row,geometry,{compact=false}={}) {
  const box=el(compact?'span':'div','box');
  if(compact) box.classList.add('lsrv-small');
  const listeners=new AbortController();
  const bind=(node,name,fn)=>node.addEventListener(name,fn,{signal:listeners.signal});
  const dispose=()=>{listeners.abort();box.remove();};
  container.append(box);
  const fail=()=>{
    listeners.abort();
    box.replaceChildren(el('span','missing','Diagram unavailable'));
    return dispose;
  };
  try {
    const g=geometry||null;
    if ((row.geometry && !g) || (g && !validate(g,row))) return fail();
    const chart=g?null:optionsFor(row), dt=row.specs?.control_period?.value;
    if (!g&&!chart&&(!finite(dt)||dt<=0||row.specs?.control_period?.unit!=='s')) return fail();
    const isRig=Boolean(g?.q?.length);
    const title=g?titles[g.kind]:chart?.title||'Control interval';
    const labels=isRig?g.labels.map((_,i)=>pickLabel(g,i)):chart?
      chart.rows.map((r,i)=>String(i+1)+'  ·  '+r.name):[];
    let active=isRig?g.q.length:chart?chart.rows.reduce((best,r,i)=>
      r.high-r.low>chart.rows[best].high-chart.rows[best].low?i:best,0):1;
    let view='oblique';
    const summary = g?plain(g.limits):chart?
      'Axes follow the sheet order. Values apply under the conditions in the cited variant.':
      'Tick spacing shows the nominal command interval. The card includes no hand geometry.';
    const datum=()=>g?description(g,active):chart?selected(chart,active):
      [fmt(dt*1000)+' ms per step',fmt(1/dt)+' Hz · '+row.drive_axes+' rotary drives'];
    const frame=el('span','frame');
    const canvas=add(frame,'svg',{viewBox:'0 0 480 320',preserveAspectRatio:'xMidYMid meet',
      'aria-hidden':'true',focusable:'false',class:'lsrv-canvas'});
    const header=el('div','header'), viewbuttons=[];
    const output=el('div','value'), select=el('select','picker');
    function paint() {
      canvas.replaceChildren();
      grid(canvas);
      if (isRig) rig(canvas,g,active,view,compact);
      else if(g) measure(canvas,g,compact);
      else if(chart) rangePlot(canvas,chart,active,compact);
      else clockPlot(canvas,dt,compact);
      const text=datum().filter(Boolean);
      const alt=[plain(row.name),title,isRig?view:'',labels[active],...text,summary].filter(Boolean).join('. ');
      frame.setAttribute('aria-label',alt);
      if(compact) return;
      select.selectedIndex=active;
      output.replaceChildren(...text.map((t,i)=>el(i?'span':'strong','reading',t)));
      for(const b of viewbuttons) b.setAttribute('aria-pressed',String(b.value===view));
    }
    function choose(i) {
      if (!Number.isInteger(i)||i===active||i<0||i>=labels.length) return;
      active=i; paint();
    }
    frame.setAttribute('role','img');
    if(compact) {
      frame.append(el('span','tag',title));
      box.append(frame);
      paint();
      return dispose;
    }
    header.append(el('strong','title',title));
    if (isRig) {
      const pane=el('div','views');
      pane.setAttribute('role','group');
      pane.setAttribute('aria-label','Orthographic view');
      for(const [code,name] of [['oblique','Oblique'],['side','Side'],['top','Top']]) {
        const b=el('button','view',name);
        b.type='button'; b.value=code;
        bind(b,'click',()=>{view=code;paint();});
        viewbuttons.push(b); pane.append(b);
      }
      header.append(pane);
    }
    box.append(header,frame);
    if(labels.length) {
      const nav=el('div','nav');
      select.setAttribute('aria-label',isRig?'Inspect joint or frame':'Inspect axis');
      labels.forEach((name,i)=>{const opt=el('option',null,name);opt.value=String(i);select.append(opt);});
      bind(select,'change',()=>choose(select.selectedIndex));
      for (const delta of [-1,1]) {
        const b=el('button','step',delta<0?'←':'→');
        b.type='button';
        b.setAttribute('aria-label',delta<0?'Previous axis or point':'Next axis or point');
        bind(b,'click',()=>choose((active+labels.length+delta)%labels.length));
        if(delta>0) nav.append(select);
        nav.append(b);
      }
      box.append(nav);
      const inspect=e=>{
        const target=e.target.closest('[data-point]');
        if(target&&canvas.contains(target)) choose(Number(target.dataset.point));
      };
      bind(canvas,'click',inspect);
      bind(canvas,'pointermove',e=>{
        if(e.pointerType==='mouse' && document.activeElement!==select) inspect(e);
      });
      output.setAttribute('aria-live','polite');
      output.setAttribute('aria-atomic','true');
    }
    box.append(output,el('p','limits',summary));
    if (plain(row.example)) {
      const details=el('details','example'), code=el('code',null,row.example), block=el('pre','code');
      block.append(code);
      details.append(el('summary',null,'Python example'),block);
      box.append(details);
    }
    paint();
    return dispose;
  } catch {
    return fail();
  }
}
