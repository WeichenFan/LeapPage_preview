const byId=id=>document.getElementById('op-'+id);
const root='static/solvers/';
const catalog=root+'operators.json';
const display={acoustics:'Acoustics',circuits:'Circuits',contact:'Contact',controls:'Control',dynamics:'Dynamics',elasticity:'Elasticity',fluids:'Fluids',fracture:'Fracture',geometry:'Geometry',linear:'Numerical methods',orbits:'Orbits',scheduling:'Scheduling',thermal:'Heat',uncertainty:'Uncertainty'};
const scopes={step:'Complete step',component:'Component',iteration:'Single iteration',reference:'Source only'};
const modes={overview:'Equation',ir:'KernelIR',gpu:'GPU kernel',lean:'Lean'};
const paths={ir:'kernelir.json',gpu:'kernel.cu',lean:'Step.lean',refinement:'Refinement.lean'};
const hints={
 ir:'Nodes are numbered in order from zero. Each row gives the operation, its dependencies and a parameter. Outputs select the next state. Guards restrict the inputs. Claims give the statements to check.',
 gpu:'The generated CUDA kernel applies the lowered graph to a batch of worlds. The flag records whether the guards pass. Read the Lean view for the modeled rounding error.',
 lean:'The step proof includes the real-number statements and the numerical error claim. The separate correspondence proof connects the source operations to the lowered graph.',
 refinement:'This proof checks how the original operations and their output indices map to the lowered graph.'};
const label=(r)=>display[r.key.split('.')[0]];
const href=(r,mode)=>'#operators/'+r.key+(mode==='overview'?'':'/'+mode);
const sourceUrl=(r,view)=>root+'operators/'+r.key+'/'+paths[view];
function node(tag,text,cls){
 const n=document.createElement(tag);
 n.textContent=text;if(cls)n.className=cls;return n;
}
function link(url,title,download){
 const a=node('a',title);a.href=url;
 if(download)a.download=download;
 return a;
}
const detail=byId('detail'),data=byId('data'),list=byId('list'),search=byId('search'),subject=byId('subject'),scope=byId('scope');
let entries=[],rows=[],selected=null,view='overview',controller,serial=0;
function overview(r){
 if(r.scope==='reference'){
  data.append(node('p','This source file is indexed. A verified KernelIR operator is still needed before an equation, GPU kernel or Lean proof can be shown for this entry.'));
  return;
 }
 data.append(node('p',r.description),node('p',r.equation,'op-equation'));
 const limit=node('p','');limit.append(node('strong','Limits. '),document.createTextNode(r.limits));data.append(limit);
 const claims=node('details',''),summary=node('summary',r.facts.length+(r.facts.length===1?' declared fact':' declared facts')+' · '+r.cases+' GPU test inputs');
 const ul=node('ul','');
 for(const f of r.facts)ul.append(node('li',f));
 claims.append(summary,ul);data.append(claims);
}
function note(text){data.append(node('p',text,'op-fine'))}
async function present(row,requested){
 controller?.abort();
 const ticket=++serial;
 const tabs=byId('tabs'),links=byId('links');
 selected=row;
 view=row?.scope==='reference'?'overview':requested;
 data.replaceChildren();links.replaceChildren();tabs.replaceChildren();
 data.removeAttribute('aria-busy');detail.hidden=!row;
 if(!row)return;
 byId('tag').textContent=label(row)+'   /   '+scopes[row.scope];
 byId('title').textContent=row.title;
 const ref=link('#source/'+row.source,row.source+' ↗');
 links.append(ref);
 tabs.hidden=row.scope==='reference';
 if(row.scope!=='reference'){
  for(const [mode,name] of Object.entries(modes)){
   const a=link(href(row,mode),name);
   if(mode===(view==='refinement'?'lean':view))a.setAttribute('aria-current','page');
   tabs.append(a);
  }
 }
 if(view==='overview'){overview(row);return;}
 const url=sourceUrl(row,view);
 links.append(link(url,'Download '+paths[view],row.key+'-'+paths[view]));
 note(hints[view]);
 if(view==='lean'||view==='refinement'){
  const p=node('p','');p.append(view==='lean'?link(href(row,'refinement'),'Inspect the correspondence proof →'):link(href(row,'lean'),'← Return to the step proof'));data.append(p);
 }
 const loading=node('p','Loading source…','op-fine');
 data.append(loading);data.setAttribute('aria-busy','true');controller=new AbortController();
 try{
   const resp=await fetch(url,{signal:controller.signal});
   if(!resp.ok)throw Error('Unavailable');
   const raw=await resp.text();if(ticket!==serial)return;
   if(!raw.trim()||/^\s*<!doctype/i.test(raw))throw Error('Unexpected response');
   if(view==='ir'){
    const program=JSON.parse(raw);
    const [state,input,action]=program.sizes;
    loading.before(node('p',state+' states · '+input+' inputs · '+action+' actions · '+program.nodes.length+' nodes','op-fine'));
   }
   const source=node('pre','');source.setAttribute('aria-label',paths[view]);source.tabIndex=0;
   source.append(node('code',raw));loading.replaceWith(source);
 }catch(e){
   if(ticket===serial&&e.name!=='AbortError')loading.replaceChildren('Unable to load this source. ',link(url,'Open the file directly.'));
 }finally{if(ticket===serial)data.removeAttribute('aria-busy')}
}
function matches(){
 const values=search.value.toLowerCase().trim().split(/\s+/);
 return entries.filter(r=>
  (!subject.value||r.key.startsWith(subject.value+'.'))&&
  (!scope.value||(scope.value==='checked'?r.scope!=='reference':r.scope===scope.value))&&
  values.every(x=>r.search.includes(x)));
}
function highlight(move=false){
 for(const a of list.children){
  if(a.dataset.key===selected?.key){
   a.setAttribute('aria-current','true');
   if(move){
    const bounds=list.getBoundingClientRect(),item=a.getBoundingClientRect();
    if(item.top<bounds.top||item.bottom>bounds.bottom)list.scrollTop+=item.top-bounds.top;
   }
  }else a.removeAttribute('aria-current');
 }
}
function render(preferred,mode){
 rows=matches();
 list.replaceChildren();
 const msg=rows.length?rows.length+' of '+entries.length+' entries':'No matches. Clear the filters or try another term.';
 byId('count').textContent=msg;
 for(const r of rows){
  const a=link(href(r,'overview'),r.title);a.dataset.key=r.key;
  a.prepend(node('small',label(r)+'  /  '+scopes[r.scope]));list.append(a);
 }
 const row=preferred&&rows.includes(preferred)?preferred:rows[0];
 present(row,mode||'overview');
 highlight(true);
}
function reset(){subject.value='';scope.value='';search.value=''}
function route(initial){
 const [base,key,mode]=location.hash.slice(1).split('/');
 if(base!=='operators'||!key){
  if(initial)render(entries.find(x=>x.key==='thermal.cooling'),'overview');
  return;
 }
 const entry=entries.find(r=>r.key===key);
 if(!entry){reset();render();byId('count').textContent='Unknown operator. Showing all entries.';return;}
 const which=Object.hasOwn(modes,mode)||mode==='refinement'?mode:'overview';
 if(!rows.includes(entry)){reset();render(entry,which);}
 else {present(entry,which);highlight(true);}
 const rect=detail.getBoundingClientRect();
 if(initial||rect.top<0||rect.top>innerHeight*.48)detail.scrollIntoView({block:'start'});
}
function filter(){
 render(selected,'overview');
 history.replaceState(null,'',selected?href(selected,'overview'):'#operators');
}
async function mount(){
 const res=await fetch(catalog);if(!res.ok)throw Error();
 const payload=await res.json();
 entries=payload.entries;
 if(!Array.isArray(entries)||!entries.length||new Set(entries.map(r=>r.key)).size!==entries.length||
   entries.some(r=>!/^\w+\.\w+$/.test(r.key)||!label(r)||!Object.hasOwn(scopes,r.scope)||!/^leapcore\/[a-zA-Z0-9_/.]+$/.test(r.source)||r.source.includes('..')))throw Error();
 const subjects=[...new Set(entries.map(x=>x.key.split('.')[0]))].sort((a,b)=>display[a].localeCompare(display[b]));
 for(const s of subjects)subject.append(new Option(display[s],s));
 for(const r of entries)r.search=[r.title,r.key.replace(/[._]/g,' '),r.key,r.source,r.description,r.equation,label(r),...(r.facts||[])].join(' ').toLowerCase();
 const rank={step:0,iteration:1,component:2,reference:3};
 entries.sort((a,b)=>rank[a.scope]-rank[b.scope]||a.key.localeCompare(b.key));
 byId('ui').hidden=false;byId('message').hidden=true;
 search.addEventListener('input',filter);subject.addEventListener('change',filter);scope.addEventListener('change',filter);
 byId('clear').addEventListener('click',()=>{reset();filter();search.focus()});
 addEventListener('hashchange',()=>route(false));
 list.addEventListener('click',e=>{
   const a=e.target.closest('a');if(!a||a.hash!==location.hash||e.metaKey||e.ctrlKey||e.shiftKey)return;
   e.preventDefault();route(false);detail.scrollIntoView({block:'start'});
 });
 route(true);
}
mount().catch(()=>{
 byId('ui').hidden=true;const p=byId('message');p.hidden=false;
 p.replaceChildren('The library could not load. ',link(catalog,'Open the operator index.'));
});
