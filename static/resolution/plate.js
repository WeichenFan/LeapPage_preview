// Signed interval means on the far face, with end-of-step positions below
// the two face maps. No interpolation or live solver in this chapter.
const get = key => document.getElementById('plates-'+key);
const set = (key,t) => { get(key).textContent=t; };
const modes = ['full','adaptive','camera'];
const names = {full:'Full',adaptive:'Adaptive',camera:'Camera only',coarse:'Coarse'};
const count = n => n.toLocaleString('en-US');
const sites = level => 2**level + 1;
function signed(v) {
  if (!v) return '0';
  const digits = Math.abs(v)<.001 ? v.toExponential(1) : v.toFixed(3);
  return ((v>0?'+':'')+digits).replaceAll('-','−');
}
function pct(v) {
  return (100*v).toFixed(v>0 && v<.01 ? 3 : v%1===0 ? 0 : 1)+'%';
}
function read(report) {
  const {history,summary,dt_s:dt,spacing_m:spacing,column_yz_m:coords}=report;
  if (!(dt>0 && spacing>0) || coords.length!==8 || report.sites_per_column!==9 ||
      report.initial_column!==0 || report.initial_site!==3 || report.plate_order[1]!=='backing')
    throw Error('Unexpected plate configuration');
  const ys=[...new Set(coords.map(p=>p[0]))].sort((a,b)=>a-b);
  const zs=[...new Set(coords.map(p=>p[1]))].sort((a,b)=>a-b);
  if (ys.length!==4 || zs.length!==2) throw Error('Expected four by two tiles');
  const faces=coords.map(([y,z])=>{
    const j=ys.indexOf(y), k=zs.indexOf(z);
    return {j,k,key:'platen/face/cell_0_'+j+'_'+k};
  });
  const runs={};
  for(const mode of modes) {
    const record=history[mode], info=summary[mode];
    const force=record.tile_force_N.map(row=>row[0][1]*1e12);
    const phases=info.plans.map(p=>{
      const seen=faces.flatMap((f,i)=>p.observed.includes(f.key)?[i]:[]);
      if(seen.length!==2 || p.levels.length!==8 ||
         !p.levels.every(l=>Number.isInteger(l) && l>=0 && l<=3))
        throw Error('Unexpected plate plan');
      return {...p,seen};
    });
    const steps=phases.flatMap(p=>Array(p.steps).fill(p));
    if(force.length!==36 || steps.length!==36 || !force.every(Number.isFinite) ||
       !force.every((v,i)=>Math.abs(record.time_s[i]-(i+1)*dt)<dt*1e-7 &&
         record.path_dx_m[i].length===9 && record.path_dx_m[i].every(Number.isFinite) &&
         record.body_dx_m[i].length===2 && record.body_dx_m[i].every(Number.isFinite)))
      throw Error('Incomplete plate history');
    runs[mode]={force,steps,info,record};
  }
  return {runs,faces,spacing,dt,summary};
}

function anatomy(data,mode,i) {
  const {runs,faces,spacing}=data;
  const {record,steps}=runs[mode];
  const p=steps[i], n=sites(p.levels[0]);
  const dx=record.body_dx_m[i], scale=40*100/spacing;
  const near=40+scale*dx[0], far=440+scale*dx[1];
  let art='';
  // Two face-on maps share the same +y (right) and +z (up) axes.
  for (const front of [true,false]) {
    const start=front ? 20 : 292;
    art+=`<rect x="${start-4}" y="3" width="175" height="91" rx="4" fill="url(#plates-alloy)"/>`;
    faces.forEach(({j,k},idx)=>{
      const x=start+42*j, y=7+42*(1-k);
      const lit=front && p.seen.includes(idx), target=!front && idx===0;
      const fill=target?'#ff988e':lit?'url(#plates-glint)':'#292c30';
      art+=`<rect x="${x}" y="${y}" width="40" height="40" rx="1.5" fill="${fill}"/>
        <text class="${target || lit?'lit':''}" x="${x+20}" y="${y+24}">${idx}</text>`;
      const dots=sites(p.levels[idx]);
      for(let j=0;j<dots;j++)
        art+=`<circle cx="${x+20+3.5*(j-(dots-1)/2)}" cy="${y+33}" r="1.12" fill="${target || lit?'#181a1c':'#9f9f9f'}"/>`;
    });
  }
  art+=`<path d="M211 49H269m-10 -6l10 6 -10 6" fill="none" stroke="#c4c5c5" stroke-width="2"/>
    <path d="M40 94V144H${near}V151M312 94V113H${far}V151" fill="none" stroke="#999a9c" stroke-dasharray="3 5"/>
    <rect x="${near-18}" y="148" width="18" height="50" rx="3" fill="url(#plates-glint)"/>
    <rect x="${far}" y="148" width="24" height="50" rx="3" fill="url(#plates-alloy)"/>
    <path d="M${far+1.5} 148v50" stroke="#ff928b" stroke-width="4"/>
    <path d="M${near} 173H${far}" stroke="#999b9d" stroke-width="2"/>`;
  const stride=8/(n-1);
  record.path_dx_m[i].forEach((d,j)=>{
    const rest=80+40*j, x=rest+scale*d, on=j%stride===0;
    art+=`<path d="M${rest} 193v7" stroke="#8d9092"/>
      <circle cx="${x}" cy="173" r="9.3" fill="${on?'url(#plates-site)':'#191b1e'}" stroke="${on?'#bdbdb9':'#95979a'}" stroke-width="1.3"/>`;
    if(j===3) art+=`<circle cx="${x}" cy="173" r="14" fill="none" stroke="#ff928b" stroke-width="2.1"/>`;
  });
  get('anatomy').innerHTML=art;
  const view=p.seen.join(' and ');
  get('map').setAttribute('aria-label',`Near tiles ${view} are in view. The far receiver is tile 0. ${n} of 9 sites in its column are active in ${names[mode]}.`);
  set('lens','Near · '+view);
  set('sites','Column 0 · '+n+' of 9 active');
  const active=p.levels.reduce((sum,l)=>sum+sites(l),0);
  set('active',active+' / 72');
  set('work',p.work+' / '+runs[mode].info.work_cap);
  set('dx',signed(dx[1]*1e15)+' fm');
  set('error',pct(runs[mode].info.relative_l2_task_force_error));
  const away=!p.seen.includes(0);
  set('hint',mode==='full' ? 'Every column uses all nine sites.' :
    !away ? 'Column 0 is in view at its near end.' :
    mode==='camera' ? 'Only the two end sites remain active in column 0.' :
    'Column 0 keeps nine sites. Each visible column gets five.');
}

function forcePlot(data,i) {
  const svg=get('trace'), {runs}=data;
  const w=svg.clientWidth, h=svg.clientHeight;
  if(!w || !h) return;
  const l=30, r=w-13, top=13, bottom=h-28;
  const x=t=>l+(r-l)*t/36;
  const peak=Math.max(...modes.flatMap(m=>runs[m].force.map(Math.abs)));
  const cap=5*Math.ceil(peak/5);
  const y=v=>top+(bottom-top)*(1-v/cap)/2;
  let lines=`<rect class="aim" x="${x(i)}" y="${top}" width="${x(1)-l}" height="${bottom-top}"/>`;
  for (const v of [-cap,-cap/2,0,cap/2,cap]) {
    lines+=`<path d="M${l} ${y(v)}H${r}" class="${v===0?'ink':'rule'}" stroke-opacity="${v===0 ? .55 : 1}"/>
      <text x="${l-7}" y="${y(v)+4}" text-anchor="end">${String(v).replace('-','−')}</text>`;
  }
  for(const t of [0,6,16,26,36]) {
    lines+=`<text x="${x(t)}" y="${h-6}" text-anchor="middle">${t}</text>`;
    if(t===6 || t===26)
      lines+=`<path d="M${x(t)} ${top}V${bottom}" class="ink" stroke-opacity=".48" stroke-dasharray="3 4"/>`;
  }
  // The broad Full curve remains visible around the nearly coincident
  // Adaptive curve. Draw horizontal steps, never a fitted force or spline.
  for(const [mode,width] of [['full',4.4],['adaptive',1.85],['camera',2.2]]) {
    let path='M'+x(0)+' '+y(runs[mode].force[0]);
    runs[mode].force.forEach((v,k)=>{ path+='V'+y(v).toFixed(3)+'H'+x(k+1).toFixed(3); });
    lines+=`<path class="${mode}" d="${path}" stroke-width="${width}" fill="none" stroke-linejoin="round"/>`;
  }
  const at=x(i+.5);
  lines+=`<path class="marker" d="M${at} ${top}V${bottom}" opacity=".64"/>
    <circle class="paper full" cx="${at}" cy="${y(runs.full.force[i])}" r="5.4" stroke-width="1.8"/>
    <circle class="spot" cx="${at}" cy="${y(runs.adaptive.force[i])}" r="3.6"/>
    <path class="paper" stroke="var(--muted)" stroke-width="2" d="M${at} ${y(runs.camera.force[i])-5}l5 5 -5 5 -5 -5Z"/>`;
  svg.setAttribute('viewBox','0 0 '+w+' '+h);
  svg.innerHTML=lines;
}

function mount(data) {
  const range=get('step'), buttons=get('modes').querySelectorAll('button');
  const {runs,summary}=data;
  let mode='camera', i=+range.value-1;
  for (const m of [...modes,'coarse']) {
    const entry=summary[m], row=get('table').insertRow();
    const th=document.createElement('th');
    th.scope='row';
    th.textContent=names[m];
    row.dataset.mode=m;
    row.append(th);
    for (const value of [count(entry.bond_evaluations),pct(entry.relative_l2_task_force_error),
                          (entry.max_task_force_error_N*1e12).toFixed(3)])
      row.insertCell().textContent=value;
  }
  const force=m=>signed(runs[m].force[i]);
  const time=t=>(t*1e15).toFixed(1);
  function pin(next,announce=false) {
    i=Math.min(35,Math.max(0,next));
    range.value=i+1;
    const end=runs.full.record.time_s[i], begin=i ? runs.full.record.time_s[i-1] : 0;
    set('time',time(begin)+'–'+time(end)+' fs');
    set('number',i+1);
    for(const m of modes) set(m,force(m)+' pN');
    anatomy(data,mode,i);
    forcePlot(data,i);
    const label=`Step ${i+1}, ${time(begin)} to ${time(end)} femtoseconds. Full ${force('full')}, Adaptive ${force('adaptive')}, Camera only ${force('camera')} piconewtons.`;
    range.setAttribute('aria-valuetext',label);
    get('trace').setAttribute('aria-label',label);
    if(announce) set('live',names[mode]+'. '+get('hint').textContent+' '+label);
    get('next').setAttribute('aria-label',i<6 ? 'Move the camera away at step 7' :
      i<26 ? 'Return to the first tiles at step 27' : 'Return to the first interval');
  }
  function choose(next,announce=false) {
    mode=next;
    for(const button of buttons) button.setAttribute('aria-pressed',String(button.dataset.mode===mode));
    for(const row of get('table').rows) row.toggleAttribute('data-active',row.dataset.mode===mode);
    pin(i,announce);
  }
  for (const button of buttons) button.addEventListener('click',()=>choose(button.dataset.mode,true));
  range.addEventListener('input',()=>pin(+range.value-1));
  get('next').addEventListener('click',()=>pin(i<6?6:i<26?26:0,true));
  const svg=get('trace');
  function point(e) {
    const bounds=svg.getBoundingClientRect();
    pin(Math.floor((e.clientX-bounds.left-30)*36/(bounds.width-43)));
  }
  svg.addEventListener('pointerdown',e=>{
    if(!e.isPrimary || e.button!==0) return;
    svg.setPointerCapture(e.pointerId);
    point(e);
  });
  svg.addEventListener('pointermove',e=>{ if(svg.hasPointerCapture(e.pointerId)) point(e); });
  const finding=get('finding');
  const results=document.createElement('strong');
  results.textContent=`At step 21, Camera only gives ${runs.camera.force[20].toFixed(2).replace('-','−')} pN. Full gives +${runs.full.force[20].toFixed(2)} pN.`;
  finding.replaceChildren(results,
    ` The camera leaves after step 6 and returns after step 26. Pausing unresolved motion midflight gives ${pct(summary.camera.relative_l2_task_force_error)} force error over the run. Protecting the receiving column cuts it to ${pct(summary.adaptive.relative_l2_task_force_error)} under the same limits.`);
  get('panel').hidden=false;
  get('status').hidden=true;
  choose(mode);
  if ('ResizeObserver' in window) new ResizeObserver(()=>forcePlot(data,i)).observe(svg);
  else window.addEventListener('resize',()=>forcePlot(data,i));
}

async function load() {
  try {
    const response=await fetch(new URL('./plate.json',import.meta.url));
    if(!response.ok) throw Error('Missing plate history');
    mount(read(await response.json()));
  } catch {
    get('panel').hidden=true;
    get('status').hidden=false;
    set('status','The plate history could not load. Reload to retry or use the download in the comparison below.');
  }
}
const section=document.getElementById('plates');
if('IntersectionObserver' in window && location.hash!=='#plates') {
  const visible=new IntersectionObserver(entries=>{
    if(entries.some(entry=>entry.isIntersecting)) {
      visible.disconnect();
      load();
    }
  },{rootMargin:'650px 0px'});
  visible.observe(section);
} else load();
