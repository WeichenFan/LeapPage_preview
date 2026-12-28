/* Each experiment keeps a shareable address. Search crosses all six divisions. */
const tools=document.querySelector('#ed-tools');
if (tools) {
  const cards=Array.from(document.querySelectorAll('#ed-subjects .ed-card'));
  const buttons=Array.from(tools.querySelectorAll('[data-filter]'));
  const input=tools.querySelector('input'), status=document.querySelector('#ed-status');
  const none=document.querySelector('#ed-empty');
  const normalize=s=>s.normalize('NFKD').toLowerCase().replace(/\p{M}/gu,'').trim();
  const entries=cards.map(el=>[el,normalize([el.textContent,el.dataset.topics,el.dataset.division].join(' '))]);
  const state=new URLSearchParams(location.search);
  const current=buttons.find(b=>b.dataset.filter===state.get('division'));
  let group=current?.dataset.filter||buttons[0].dataset.filter;
  input.value=(state.get('find')||'').slice(0,128);
  function render(save){
    const term=normalize(input.value),selection=term?'All':group;
    let count=0;
    for(const [card,text] of entries){
      const match=(selection==='All'||card.dataset.division===selection)&&term.split(/\s+/).every(t=>text.includes(t));
      card.hidden=!match;
      if(match) count++;
    }
    buttons.forEach(btn=>btn.setAttribute('aria-pressed',String(btn.dataset.filter===selection)));
    none.hidden=!!count;
    status.textContent=count+' of '+cards.length+' experiments';
    if(save){
      const next=new URL(location.href);
      next.searchParams.delete('division');
      next.searchParams.delete('find');
      if(group!==buttons[0].dataset.filter)next.searchParams.set('division',group);
      if(term)next.searchParams.set('find',input.value);
      history.replaceState(history.state,'',next);
    }
  }
  for(const button of buttons)button.addEventListener('click',()=>{
    group=button.dataset.filter;
    input.value='';
    render(true);
  });
  input.addEventListener('input',()=>render(true));
  input.addEventListener('keydown',ev=>{
    if(ev.key==='Enter'&&!ev.isComposing) cards.find(a=>!a.hidden)?.click();
  });
  none.querySelector('button').addEventListener('click',()=>{input.value='';render(true);input.focus()});
  render(false);
  tools.hidden=false;
}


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
  const response=await fetch(new URL('../research/'+name+'.json?v=1227p',import.meta.url));
  if (!response.ok) throw new Error('Unable to load '+name);
  return response.json();
};

Promise.all([file('subjects'),file('laws')]).then(([subjects,laws])=>{
  const archive=window.leapArchive;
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
    for(const slug of item.subjects)link(nav,subjects[slug].name,'subject-'+slug+'.html');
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
      location.replace('subject-'+id+'.html');
    }else if(prefix==='law'&&Object.hasOwn(laws,id)&&archive){
      if(id==='flyby'){archive.open(id);return}
      archive.open(id).then(()=>{
        if(location.hash==='#law/'+id)el('example').scrollIntoView({block:'start',behavior:'instant'});
      });
    }
  }
  document.addEventListener('law-change',e=>law(e.detail));
  const already=el('example').dataset.law;if(already)law(already);
  window.addEventListener('hashchange',route);
  route();
}).catch(error=>console.error('Could not load the law catalogue',error));
