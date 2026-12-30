import {mountGap} from './gap.js';
import {mountSources} from './source.js';
const $=s=>document.querySelector(s);
function el(tag,content,cls){
  const n=document.createElement(tag);
  if(content!==undefined)n.textContent=content;
  if(cls)n.className=cls;
  return n;
}
const p=s=>el("p",s);
function link(text,href,name){
  const a=el("a",text,"sl-file");
  a.href=href;
  if(name)a.download=name;
  return a;
}
function listing(data,label){
  const pre=el('pre'); pre.append(el('code',data)); pre.tabIndex=0;
  pre.setAttribute('aria-label',label);
  return pre;
}
const base='static/solvers/';
const methodIndex=base+'methods.json?v=2';
const article=$('#sl-output');
const tabs=[...document.querySelectorAll('[data-kind]')];
const links=[...document.querySelectorAll('[data-method]')];
const views={model:'summary.json',kernelir:'kernelir.json',gpu:'kernel.cu',lean:'Step.lean'};
const root=$('#sl-reader');
let methods,sequence=0,active;
function select(n,on){
  if(on)n.setAttribute('aria-current','true');
  else n.removeAttribute('aria-current');
}
async function file(url,signal){
  const res=await fetch(url,{signal});
  if(!res.ok)throw Error('Missing method file');
  return res.text();
}
function counters(pairs){
  const ul=el("ul",undefined,"sl-counters");
  for(const [value,label] of pairs){
    const item=el('li');
    item.append(el('strong',String(value)),label);ul.append(item);
  }
  return ul;
}
function model(c,r){
  const facts=el('ol');
  for(const f of r.facts)facts.append(el('li',f.label));
  const equation=el("p",undefined,"sl-eq");
  for(const term of c.equation.split(/\s+·\s+/)){
    if(equation.childElementCount)equation.append(el("span","   ·   ","sl-sep"));
    equation.append(el("span",term,"sl-expression"));
  }
  article.append(p(c.what),equation,p(c.scope));
  const pair=['exchange.euler','exchange.heun'];
  if(pair.includes(c.id)){
    const other=methods.find(m=>m.id!==c.id&&pair.includes(m.id));
    if(other)article.append(link('Compare '+other.title,'#'+other.id+'/model'));
  }
  article.append(counters([[r.facts.length,'Lean facts'],[r.tested,'H100 rows'],[r.valid,'Accepted rows']]),
    el('h4','What the step checks'),facts,
    p(r.tested===r.valid?'All rows passed the range tests. The accepted outputs matched the reference graph bit for bit.':
      'All validity flags agreed. The '+r.valid+' accepted rows matched the reference graph bit for bit. Discard the outputs of the '+(r.tested-r.valid)+' rows that failed the validity check.'),
    link('Related source ↗','#source/'+c.path));
}
function kernelir(c,v){
  const rows=v.operations.map(n=>'v'+n.id+' = '+n.op+'('+(n.args.length?n.args.map(a=>'v'+a).join(', '):String(n.value))+')');
  rows.push('return '+v.outputs.map(k=>'v'+k).join(', '));
  article.append(p(c.ports),
    counters([[v.operations.length,'Operations and leaves'],[v.primitive_terms.length,'Expanded terms'],[v.graph.nodes.length,'Graph nodes']]),
    el('h4','Ordered expressions'),p('Read from top to bottom. Each row refers to earlier values. A var reads a state slot, inp reads an input and act reads an action. Slot numbers start at zero.'),
    listing(rows.join('\n'),'KernelIR operations'),
    el('h4','Inputs and outputs'),p('Output order · '+v.states.join(', ')),
    listing(v.ranges.map((t,i)=>{
      const label=i<v.n_state?v.states[i]:i<v.n_state+v.n_inp?'inp '+(i-v.n_state):'act '+(i-v.n_state-v.n_inp);
      return label+'  '+(t?'['+t.join(', ')+']':'overwritten');
    }).join('\n'),'Slot ranges'),
    el('p','The JSON download includes the expanded terms, node mapping, graph and all validity tests. A range on an individual slot can be only one part of the condition.','sl-small'));
}
function gpu(c,code){
  article.append(p('This is the CUDA source generated for the step. A compiled PTX module carries out the row updates. The theorem concerns the checked PTX, with assumptions about the driver and hardware.'),
    listing(code,'CUDA kernel'),el('p','Use the validity flag before reading a result. The record below identifies the PTX and source for this calculation.','sl-small'),
    link('Verification record',base+c.id+'/summary.json',c.id+'-summary.json'));
}
function lean(c,code){
  const path=base+c.id+'/';
  article.append(p('The correspondence theorem relates the expanded KernelIR expressions and tests to the primitive graph. The step theorem checks the declared facts and floating-point bounds under its assumptions.'),
    link('Download correspondence proof',path+'Refinement.lean',c.id+'-refinement.lean'),
    link('Shared theorem',base+'KernelIRRefinement.lean','KernelIRRefinement.lean'),
    el('h4','Combined Lean file'),listing(code,'Lean proofs'),
    el('p','The complete statement depends on the LeanSim compiler library. It does not establish how closely the physical model fits an experiment.','sl-small'));
}
async function route(initial=false){
  const [id,part]=location.hash.slice(1).split('/');
  const target=methods.find(m=>m.id===id);
  if(!target){
    const example=document.getElementById(id);
    if(example?.classList.contains('sl-case')){ example.open=true;example.scrollIntoView(); }
    if(!initial)return;
  }
  const token=++sequence;
  const c=target||methods[0];
  const view=Object.hasOwn(views,part)?part:'model';
  const url=base+c.id+'/'+views[view];
  for(const tab of tabs){
    const mode=tab.dataset.kind;
    tab.href='#'+c.id+(mode==='model'?'':'/'+mode);
    select(tab,mode===view);
  }
  for(const a of links)select(a,c.id===a.dataset.method);
  $('#sl-area').textContent=c.area+'  /  '+c.title;
  $('#sl-ask').textContent=c.ask;
  active?.abort();active=new AbortController();
  article.setAttribute('aria-busy','true');
  article.replaceChildren(p('Loading…'));
  try{
    const s=await file(url,active.signal);
    if(sequence!==token)return;
    article.replaceChildren();
    if(view==='model')model(c,JSON.parse(s));
    else if(view==='kernelir')kernelir(c,JSON.parse(s));
    else if(view==='gpu')gpu(c,s);
    else lean(c,s);
    const foot=el('div');
    foot.append(link('Download '+views[view],url,c.id+'-'+views[view]),el('span','LeapCore · '+c.id,'sl-small'));
    article.append(foot);
  }catch(e){
    if(e.name!=='AbortError'&&sequence===token)article.replaceChildren(p('This view could not load.'),link('Open the file',url));
  }finally{
    if(sequence===token)article.removeAttribute('aria-busy');
  }
  if(target&&sequence===token){
    const rect=root.getBoundingClientRect();
    if(initial||rect.top<0||rect.top>innerHeight*.32)root.scrollIntoView({block:'start'});
  }
}
mountGap($('#exchange'));
mountSources($('#source-index')).catch(()=>$('#source-index').replaceChildren(link('Open source index',base+'index.json')));
try{
  methods=JSON.parse(await file(methodIndex));
  addEventListener('hashchange',()=>route(false));
  await route(true);
}catch(e){
  article.replaceChildren(p('The worked methods could not load.'),link('Open method index',methodIndex));
}
