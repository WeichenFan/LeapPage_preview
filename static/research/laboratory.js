import {drawLab} from './labs-paper.js';
const el = id => document.getElementById(id);
function add(parent, type, text, cls) {
  const child = document.createElement(type);
  if (text!=null) child.textContent=text;
  if (cls) child.className=cls;
  parent.append(child);
  return child;
}
function link(parent, text, url) {
  const a=add(parent,'a',text); a.href=url; return a;
}
function source(parent, ref) {
  const item=add(parent,'p',null,'study-cite');
  link(item,ref.label+' ↗',ref.url);
  if (ref.locator) add(item,'span',ref.locator);
  if (ref.scope) add(item,'span',ref.scope);
}
function number(val,unit,prec=5) {
  const v = Math.abs(val)<1e-13 ? 0 : Number(val.toPrecision(prec));
  return v.toLocaleString('en-US',{maximumSignificantDigits:prec}).replace(/^-/, '−')+(unit ? (['°','%'].includes(unit)?'':' ')+unit : '');
}
const file = async name => {
  const response=await fetch(new URL(name+'.json?v=1227p',import.meta.url));
  if (!response.ok) throw new Error('Unable to load '+name);
  return response.json();
};
function index(subjects,laws,proofs,numerical) {
  const groups=new Map(), menu = el('study-families'), areas = el('study-areas');
  const dial=el('study-dial'), stage=el('study-canvas'), ctx=stage.getContext('2d');
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  const archive=window.leapArchive, titles=new Map(archive?.list.map(x=>[x.id,x.title]));
  const count=Object.keys(subjects).length;
  el('explore-title').textContent='All '+count+' subjects';
  let current, topic, value, cssW, cssH, active=false, playing=!reduced.matches, raf, clock=0, last=0;
  const values=new Map();
  function render(){
    const reading=drawLab(ctx,current,value,clock,cssW||0,cssH||0);
    const formatted=number(reading,topic.result.unit);
    if(el('study-reading').textContent!==formatted)el('study-reading').textContent=formatted;
  }
  function animate(t){
    raf=null;
    if(!playing||!active||document.hidden||!current)return;
    clock+=last?Math.min((t-last)*.001,.08):0;last=t;
    render();raf=requestAnimationFrame(animate);
  }
  function schedule(){
    if(raf)cancelAnimationFrame(raf);raf=null;last=0;
    el('study-play').textContent=playing?'Pause':'Play';
    el('study-play').setAttribute('aria-label',(playing?'Pause':'Play')+' experiment');
    if(playing&&active&&!document.hidden&&current)raf=requestAnimationFrame(animate);
  }
  function resize(){
    const rect=stage.getBoundingClientRect(),scale=Math.min(2,window.devicePixelRatio||1);
    cssW=rect.width;cssH=rect.height;
    if(cssW<2||cssH<2)return;
    stage.width=Math.round(cssW*scale);stage.height=Math.round(cssH*scale);
    ctx.setTransform(stage.width/cssW,0,0,stage.height/cssH,0,0);
    if(current)render();
  }
  function change(){
    value=dial.valueAsNumber;
    values.set(current,value);
    const formatted=number(value,topic.parameter.unit,8);
    dial.setAttribute('aria-valuetext',formatted);
    el('study-value').textContent=formatted;
    render();
  }
  function references(){
    const why=el('study-detail'), how=el('study-tasks');
    why.replaceChildren();how.replaceChildren();
    const lhs=add(why,'div'),rhs=add(why,'div');
    add(lhs,'h4','Reading the equation');
    for(const text of [topic.symbols,topic.method,topic.limit])add(lhs,'p',text);
    add(lhs,'h4','Source material');
    for(const r of topic.references)source(lhs,r);
    const proved=proofs[current];
    if(proved){
      add(rhs,'h4','What Lean checked');
      add(rhs,'p',proved.claim,'study-emphasis');
      add(rhs,'p',proved.assumptions);
      add(rhs,'p',proved.derivation);
      add(rhs,'p',proved.limit);
      link(rhs,'Read the precise statement ↗','theory.html#subject_'+current+'/'+current);
    }
    const score=el('study-numbers'),test=numerical[current];
    score.replaceChildren();
    const intro=add(score,'div'),detail=add(score,'div');
    add(intro,'h4',test.method[0].toUpperCase()+test.method.slice(1));
    const meanings={
      solver:'A separate numerical solver evaluates this quantity using the same model assumptions.',
      algebraic:'The comparison uses a different algebraic route under the same assumptions.',
      identity:'This check reconstructs a mathematical identity in a second form.',
      definition:'This compares two evaluations of the same definition. It cannot test the definition itself.'
    };
    add(intro,'p',meanings[test.kind]);
    add(intro,'p','The first three settings come from the exercise. The last two were selected separately. All five differences meet the stated tolerances. None of these comparisons uses experimental measurements.');
    link(intro,'Download all 180 comparisons ↓','static/research/comparisons.csv');
    const table=add(detail,'table',null,'study-values');
    const head=topic.parameter;
    add(table,'caption',head.label+(head.unit?' ('+head.unit+')':'')+' → '+topic.result.label+(topic.result.unit?' ('+topic.result.unit+')':''));
    const thead=add(add(table,'thead'),'tr');
    for(const label of ['Input','Model','Check','Abs. error'])add(thead,'th',label).scope='col';
    const body=add(table,'tbody');
    function compact(x){
      const a=Math.abs(x);
      return a!==0&&(a<.0001||a>=1e5)?x.toExponential(1).replace('e+','e').replaceAll('-','−'):String(+x.toPrecision(5)).replaceAll('-','−');
    }
    for(const [x,value,other,error] of test.cases){
      const row=add(body,'tr');
      for(const v of [x,value,other,error]){
        const cell=add(row,'td',compact(v));cell.title=String(v);
      }
    }
    add(detail,'p','Absolute errors use the unrounded values. The download includes tolerances and resolution checks.','study-fine');
    const ex=add(how,'div'),lib=add(how,'div');
    add(ex,'h4','Undergraduate');add(ex,'p',topic.undergraduate);
    add(ex,'h4','Graduate');add(ex,'p',topic.graduate);
    add(lib,'h4','Computational reference');
    link(lib,topic.library+' ↗',topic.library_url);add(lib,'p',topic.coverage);
    const extras={learning:['Humanoid replay','gait.html'],robotics:['Lift a cube','tabletop.html'],
      molecular:['Argon under pressure','argon.html'],solidstate:['Crystal lab','experiments.html#crystal'],
      control:['Feedback delays','fusion.html'],plasma:['Plasma control','fusion.html'],
      astronomy:['Voyager at Jupiter','experiments.html#voyager'],verification:['Theory and proofs','theory.html']};
    if(extras[current])link(lib,...extras[current]);
    if(topic.law_ids.length){
      add(lib,'h4','Related simulations');
      const list=add(lib,'ul',null,'study-related');
      for(const id of topic.law_ids)link(add(list,'li'),titles.get(id)||id.replaceAll('_',' '),'#law/'+id);
    }
  }
  function choose(id,write=true){
    if(!Object.hasOwn(subjects,id))return;
    const prev=topic;
    current=id;topic=subjects[id];
    const family=topic.division;
    if(prev?.division!==family){
      for(const b of menu.children)b.setAttribute('aria-pressed',b.textContent===family);
      areas.replaceChildren();
      for(const slug of groups.get(family)){
        const b=add(areas,'button',subjects[slug].name);b.type='button';b.dataset.subject=slug;
        b.addEventListener('click',()=>choose(slug));
      }
    }
    for(const b of areas.children)b.setAttribute('aria-pressed',b.dataset.subject===id);
    el('study-title').textContent=topic.name;
    el('study-blurb').textContent=topic.abstract;
    el('study-eqn').textContent=topic.equation;
    el('study-param').textContent=topic.parameter.label;
    el('study-measure').textContent=topic.result.label;
    const href='#subject/'+id;
    el('study-link').href=href;
    stage.setAttribute('aria-label',topic.name+'. '+topic.abstract);
    const {min,max,step}=topic.parameter;
    Object.assign(dial,{min,max,step,value:values.get(id)??topic.parameter.value,disabled:false});
    clock=0;change();references();schedule();
    el('explore').dataset.selected=id;
    if(write)history.replaceState(null,'',href);
  }
  for(const [id,s]of Object.entries(subjects)){
    if(!groups.has(s.division))groups.set(s.division,[]);
    groups.get(s.division).push(id);
  }
  for(const [name,slugs]of groups){
    const b=add(menu,'button',name);b.type='button';
    b.addEventListener('click',()=>choose(slugs[0]));
  }
  function law(id){
    const item=laws[id],host=el(id==='flyby'?'voyager-abstract':'law-abstract');
    if(!item||!host)return;
    host.replaceChildren();host.hidden=false;
    const pair=add(host,'div',null,'study-columns');
    const left=add(pair,'div'),right=add(pair,'div');
    add(left,'h4','Abstract');
    add(left,'p',item.abstract);
    add(right,'p',item.equation,'study-math');
    add(right,'p',item.symbols);
    const details=add(host,'details',null,'study-dive');
    add(details,'summary','Scope, evidence and sources');
    const grid=add(details,'div',null,'study-columns');
    const a=add(grid,'div'),b=add(grid,'div');
    add(a,'h4','Model limits');add(a,'p',item.limit);add(a,'p',item.evidence);
    add(b,'h4','References');
    for(const ref of item.references)source(b,ref);
    const nav=add(host,'div',null,'study-jump');
    if(['archard_wear','damped_pendulum','piezo_stack','copper_winding_thermal','thermoelectric_cooler','supercap_bus'].includes(id)){
      link(nav,'Lean statements ↗','theory.html#'+id);
    }
    for(const slug of item.subjects)link(nav,subjects[slug].name,'#subject/'+slug);
    link(nav,'Link to this law ↗','#law/'+id);
    if(id!=='flyby'){
      details.addEventListener('toggle',()=>{if(details.open)archive?.hold()});
      host.onfocusin=()=>archive?.hold();
      host.onpointerdown=()=>archive?.hold();
    }
    host.dataset.law=id;
  }
  function route(){
    const [prefix,id]=location.hash.slice(1).split('/');
    if(prefix==='subject'&&Object.hasOwn(subjects,id)){
      choose(id,false);el('explore').scrollIntoView({block:'start',behavior:'instant'});
    }else if(prefix==='law'&&Object.hasOwn(laws,id)&&archive){
      if(id==='flyby'){archive.open(id);return}
      archive.open(id).then(()=>{
        if(location.hash==='#law/'+id)el('example').scrollIntoView({block:'start',behavior:'instant'});
      });
    }
  }
  el('study-play').onclick=()=>{playing=!playing;schedule()};
  dial.addEventListener('input',change);
  reduced.addEventListener('change',()=>{playing=!reduced.matches;schedule()});
  document.addEventListener('visibilitychange',schedule);
  new ResizeObserver(resize).observe(stage);
  new IntersectionObserver(entries=>{active=entries[0].isIntersecting;schedule()}).observe(stage);
  resize();choose('mechanics',false);
  document.addEventListener('law-change',e=>law(e.detail));
  const already=el('example').dataset.law;if(already)law(already);
  window.addEventListener('hashchange',route);
  route();
}
Promise.all([file('subjects'),file('laws'),file('subject-proofs'),file('numerical')]).then(args=>index(...args)).catch(e=>{
  el('study-blurb').textContent='This experiment could not load. Reload the page to try again.';
  console.error(e);
});
