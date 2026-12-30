// The studio render and a freely posed assembly share one product record.
// Nothing here advances, reads or rewrites the controller trace.
import {positionGuide} from './control-replay.js?v=controls2';

const products=new Set(['kettle_bke820_us','toaster_hd2581_01','microwave_jvm3160',
  'rice_cooker_ns_tsc10','fan_jllds01xy','blender_ksb4027',
  'coffee_machine_ec260_bk','air_fryer_hd9252_90']);
export const hasSpecimen=d=>d?.scope==='manual'&&products.has(d.id);
const fmt=new Intl.NumberFormat('en',{maximumFractionDigits:3});
const text=s=>typeof s==='string'&&s.trim();
const label=s=>s.replaceAll('_',' ').replace(/^./,c=>c.toUpperCase());
const units=(j,v)=>j.kind==='slide'?fmt.format(v)+' mm':fmt.format(v*180/Math.PI)+'°';

function el(tag,cls='',copy) {
  const e=document.createElement(tag);
  if(cls) e.className=cls;
  if(copy!=null) e.textContent=copy;
  return e;
}
function button(cls,copy) {
  const b=el('button',cls,copy);
  b.type='button';
  return b;
}
function link(label,url) {
  const a=el('a','',label+' ↗');
  a.href=url; a.rel='noopener noreferrer'; a.target='_blank';
  return a;
}

function readSpec(data,id) {
  const s=data?.spec;
  const triple=v=>Array.isArray(v)&&v.length===3&&v.every(Number.isFinite);
  if(s?.id!==id||!text(s.label)||!triple(s.dimensions_mm)||s.dimensions_mm.some(v=>v<=0)
    ||!(s.mass_kg===null||Number.isFinite(s.mass_kg)&&s.mass_kg>0)
    ||![s.joints,s.contacts,s.sources,s.assumptions].every(Array.isArray)
    ||!s.assumptions.every(text)||!s.materials||Array.isArray(s.materials)
    ||typeof s.materials!=='object'||!Object.values(s.materials).every(text)
    ||!s.sources.every(r=>text(r?.claim)&&text(r.url))) throw Error('Incomplete assembly');
  const parts=new Set(['body']);
  for(const j of s.joints) {
    if(!text(j?.part)||!text(j.parent)||!text(j.signal)||parts.has(j.part)
      ||!['hinge','slide'].includes(j.kind)||!triple(j.axis)||!j.axis.some(v=>v!==0)
      ||!triple(j.pivot_mm)||!Array.isArray(j.limits)||j.limits.length!==2
      ||!j.limits.every(Number.isFinite)) throw Error('Incomplete joint');
    const [a,b]=j.limits;
    if(a>0||b<0||a>=b||(j.kind==='slide'&&a!==0)) throw Error('No rest position');
    parts.add(j.part);
  }
  if(s.joints.some(j=>!parts.has(j.parent))||
     !s.contacts.every(c=>parts.has(c?.part)&&text(c.shape)&&Object.hasOwn(s.materials,c.material)))
    throw Error('Unknown assembly part');
  return s;
}

function assembly(s,url,hosts) {
  const box=el('details','ap-build'), n=s.joints.length, m=s.contacts.length;
  box.append(el('summary','','Assembly · '+n+' joint'+(n===1?'':'s')+' · '+m+
    ' contact shape'+(m===1?'':'s')));
  const heading=title=>box.append(el('h4','',title));
  const list=(rows,make)=>{
    const ul=el('ul');
    for(const row of rows) ul.append(make(row));
    box.append(ul);
  };
  const note=line=>el('li','',line);
  heading('Model assumptions');
  list(s.assumptions,note);
  if(n) {
    heading('Motion limits');
    list(s.joints,j=>{
      const li=el('li','ap-part');
      li.append(el('span','',label(j.part)+' · '+j.kind+' on '+label(j.parent)),
        el('span','',j.limits.map(v=>units(j,v)).join(' to ')));
      return li;
    });
  }
  if(m) {
    heading('Contact geometry');
    box.append(el('p','ap-small','Simple shapes approximate the surfaces. The model assigns no measured friction here.'));
    const groups=new Map();
    for(const c of s.contacts) {
      const name=label(c.part)+' · '+c.shape+' · '+label(c.material);
      groups.set(name,(groups.get(name)||0)+1);
    }
    list(groups,([name,count])=>note(name+(count>1?' × '+count:'')));
  }
  heading('Material descriptions');
  list(Object.entries(s.materials),([key,value])=>note(label(key)+' · '+value));
  if(s.sources.length) {
    heading('Source coverage');
    list(s.sources,row=>{
      const li=note(row.claim);
      try {
        const u=new URL(row.url);
        if(u.protocol==='https:'&&!u.username&&!u.password&&
          (hosts.has(u.hostname)||u.hostname==='content.syndigo.com'||u.hostname==='store.zojirushi.com'))
          li.append(' ',link(u.hostname.replace(/^www\./,''),u.href));
      } catch { /* Leave an invalid external reference unlinked. */ }
      return li;
    });
  }
  box.append(link('Open geometry record · JSON',url));
  return box;
}

// The slider works in the original joint coordinates. Only the pose interface
// takes SI units. Each part keeps its value when the selection changes.
function motion(root,s,viewer,reset,fail,replay,signal) {
  const q=Object.fromEntries(s.joints.map(j=>[j.part,0]));
  const selector=el('select'), slider=el('input'), amount=el('output');
  const guide=positionGuide(s);
  const guidance=el('div','ap-guidance'), message=el('p','ap-small ap-order');
  const shortcuts=el('div'), stops=el('div','ap-events');
  const onDial=()=>selector.value==='selector'&&guide?.stops;
  const currentStop=()=>guide.stops.find(d=>d.angle===q.selector);
  const update=()=>{
    const joint=s.joints[selector.selectedIndex];
    const dial=onDial(), choice=dial&&currentStop();
    const value=(choice?choice.label+' · ':'')+units(joint,q[joint.part]);
    amount.textContent=value;
    slider.setAttribute('aria-valuetext',value);
    if(guide) {
      const blocked=guide.block(joint.part,q);
      slider.disabled=!!blocked;
      const hint=blocked||guide.explain(joint.part,q);
      if(message.textContent!==hint)message.textContent=hint;
      message.hidden=!hint;
      shortcuts.hidden=!dial;
      if(choice)for(const b of stops.children) {
        const isActive=b.dataset.code===String(choice.code);
        b.setAttribute('aria-pressed',String(isActive));
        b.style.color=isActive?'var(--paper)':'';
        b.style.background=isActive?'var(--ink)':'';
      }
    }
  };
  const select=()=>{
    const joint=s.joints[selector.selectedIndex];
    [slider.min,slider.max]=joint.limits;
    slider.step=onDial()?String(Math.PI/4):
      guide&&['drawer','tank','basket'].includes(joint.part)?'1':
      guide&&joint.kind==='slide'?'.1':'any';
    slider.value=String(q[joint.part]);
    slider.setAttribute('aria-label',onDial()?'Selector position':
      label(joint.part)+' '+(joint.kind==='slide'?'translation':'angle'));
    update();
  };
  const pose=()=>{
    const positions=Object.fromEntries(s.joints.map(j=>[j.part,
      j.kind==='slide'?q[j.part]/1000:q[j.part]]));
    viewer.pose(positions);
  };
  const help=el('p','ap-small','Drag or use arrow keys to orbit. Pinch, scroll or press + and − to zoom. '+
    (guide?'Manual poses only move the model. They send no commands and leave the cycle unchanged.':
      'Manual positions are independent of the simulated cycle.'));
  help.id='ap-orbit-help';
  root.append(help);
  if(s.joints.length) {
    selector.setAttribute('aria-label','Moving part');
    for(const j of s.joints) {
      const option=el('option','',label(j.part)+' · '+(j.kind==='slide'?'slide':'hinge'));
      option.value=j.part;
      selector.append(option);
    }
    slider.id='ap-pose'; slider.type='range'; slider.step='any';
    amount.setAttribute('for',slider.id);
    const row=el('div','ap-motion-row');
    row.append(selector,amount);
    root.append(row,slider);
    if(guide) {
      message.id='ap-motion-hint';
      message.setAttribute('role','status');
      selector.setAttribute('aria-describedby',message.id);
      slider.setAttribute('aria-describedby',message.id);
      for(const d of guide.stops||[]) {
        const b=button('ap-detent',d.label);
        b.dataset.code=String(d.code);
        b.setAttribute('aria-label',d.label+' · '+units({kind:'hinge'},d.angle));
        b.onclick=()=>{
          if(!onDial())return;
          q.selector=d.angle;
          slider.value=String(d.angle);
          update();
          try{pose();}catch{fail();}
        };
        stops.append(b);
      }
      stops.setAttribute('role','group');
      stops.setAttribute('aria-label','Selector stops, clockwise');
      shortcuts.append(stops);
      guidance.append(shortcuts,message);
      root.append(guidance);
    }
    selector.onchange=select;
    slider.oninput=()=>{
      // The range input may serialize the last digit of a radian stop differently.
      // Keep the viewer limit exact and constrain the input at the UI boundary.
      const joint=s.joints[selector.selectedIndex], [low,high]=joint.limits;
      if(guide?.block(joint.part,q)){select();return;}
      let value=Math.min(high,Math.max(low,slider.valueAsNumber));
      if(onDial()){
        // The input moves through four rotary stops from left to right. The
        // browser may serialize π/4 differently; send the stored detent itself.
        value=guide.stops[Math.round(value/(Math.PI/4))+1].angle;
        slider.value=String(value);
      }
      q[joint.part]=value;
      update();
      try { pose(); } catch { fail(); }
    };
    select();
  }
  replay.mount({root,spec:s,viewer,signal,restore:pose,fail});
  reset.onclick=()=>{
    try {
      replay.manual();
      viewer.reset();
      for(const joint of s.joints) q[joint.part]=0;
      if(s.joints.length) { select(); pose(); }
    } catch { fail(); }
  };
}

export function specimen(left,d,hosts,replay) {
  if(!hasSpecimen(d)) return;
  const file=name=>new URL('./appliances/'+d.id+'/'+name,import.meta.url).href;
  const root=el('figure','ap-room'), frame=el('div','ap-stage');
  const photo=el('img','ap-studio'), caption=el('figcaption'), info=el('div','ap-scale');
  const bar=el('div','ap-room-bar'), title=el('span','','Studio render');
  const toggle=button('ap-load','Load 3D'), reset=button('ap-reset','Reset');
  const controls=el('div','ap-motion'), status=el('p','ap-small ap-announcement');
  status.setAttribute('role','status');
  const fallback=el('span','ap-no-photo','Studio render unavailable');
  fallback.hidden=true;
  photo.alt='Rendered model of '+d.name;
  photo.onerror=()=>{photo.hidden=true;fallback.hidden=false;};
  photo.src=file('studio.webp'); photo.decoding='async';
  frame.append(photo,fallback);
  reset.hidden=true; toggle.disabled=true;
  bar.append(title,reset,toggle);
  caption.append(bar,status,controls,info,
    el('p','ap-small','Illustrative geometry and finishes. Source notes distinguish published values from estimates.'));
  root.append(frame,caption);
  left.append(root);
  const abort=new AbortController();
  let closed=false,spec=null,viewer=null,canvas=null,request=null;
  const unload=(failed=false)=>{
    const restore=frame.contains(document.activeElement)||controls.contains(document.activeElement);
    const handle=viewer; viewer=null;
    const surface=canvas; canvas=null;
    request?.abort(); request=null;
    surface?.remove();
    try { handle?.dispose(); } catch { /* A lost context cannot draw again. */ }
    controls.replaceChildren();
    reset.onclick=null; reset.hidden=true;
    frame.classList.remove('is-viewing');
    frame.removeAttribute('aria-busy');
    toggle.removeAttribute('aria-disabled');
    title.textContent='Studio render';
    toggle.textContent=failed?'Retry 3D':'Load 3D';
    status.textContent=failed?'3D view unavailable. You can still read the assembly notes.':'';
    if(!closed&&restore) toggle.focus({preventScroll:true});
  };
  toggle.onclick=async()=>{
    if(viewer) { unload(); return; }
    if(!spec||closed||canvas) return;
    const surface=canvas=el('canvas','ap-canvas');
    const task=request=new AbortController();
    surface.setAttribute('role','img');
    surface.setAttribute('aria-label',d.name+' · 3D assembly');
    surface.tabIndex=-1;
    surface.addEventListener('keydown',e=>{
      if(e.key==='ArrowLeft'||e.key==='ArrowRight') e.stopPropagation();
    });
    const fail=()=>{if(!closed&&canvas===surface) unload(true);};
    surface.addEventListener('webglcontextlost',fail);
    frame.append(surface);
    toggle.setAttribute('aria-disabled','true');
    frame.setAttribute('aria-busy','true');
    status.textContent='Loading 3D assembly…';
    try {
      const {mount}=await import('./part-view.js?v=body1');
      if(closed||canvas!==surface) return;
      const view=await mount(surface,file('body.glb'),spec,{signal:task.signal});
      if(closed||canvas!==surface) { view.dispose(); return; }
      viewer=view;
      motion(controls,spec,viewer,reset,fail,replay,task.signal);
      surface.tabIndex=0;
      surface.setAttribute('aria-describedby','ap-orbit-help');
      frame.classList.add('is-viewing');
      frame.removeAttribute('aria-busy');
      reset.hidden=false;
      title.textContent='3D model';
      toggle.textContent='Show render'; toggle.removeAttribute('aria-disabled');
      status.textContent='';
      if(document.activeElement===toggle) surface.focus({preventScroll:true});
    } catch { fail(); }
  };
  const url=file('physical.json');
  fetch(url,{signal:abort.signal}).then(r=>{
    if(!r.ok) throw Error('Missing assembly');
    return r.json();
  }).then(data=>{
    if(closed) return;
    const s=readSpec(data,d.id);
    const details=assembly(s,url,hosts);
    const dims=s.dimensions_mm.map(v=>fmt.format(v)).join(' × ');
    info.append(el('span','','W × D × H · '+dims+' mm'),
      el('span','',s.mass_kg===null?'Mass unspecified':fmt.format(s.mass_kg)+' kg'));
    caption.append(details);
    spec=s; toggle.disabled=false;
  }).catch(()=>{
    if(!closed) {
      toggle.hidden=true;
      status.textContent='Assembly details unavailable.';
    }
  });
  return ()=>{closed=true;abort.abort();unload();};
}
