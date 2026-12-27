import {$,esc,load,uri,sample,table,apiLink,linked,linkButton,details,fresh,unavailable} from './shared.js';
const doc=$('article'),nav=$('guide-nav'),pick=$('choose-topic');
const [recipes,subjects,tube]=await Promise.all(['recipes','subjects','reach'].map(x=>load(x+'.json'))).catch(err=>{unavailable(err);return []});
const basic='python -m pip install -e .';
const clone='git clone https://github.com/WeichenFan/LeapSim.git\ncd LeapSim';
const venv='python -m venv .venv\n. .venv/bin/activate\n'+basic;
const run='python -m leapsim.examples.kernelir_reach_tube';
const extra={'leapsim[crystal]':"python -m pip install -e '.[crystal]'",'leapsim[first-order]':"python -m pip install -e '.[first-order]'",'lap[g4]':"python -m pip install -e './leap_plus[g4]'"};
const groupNames={'pendulum':'Pendulum period','shared-heat':'Heat transfer','crystal-modes':'Crystal vibration','flyby':'Gravitational flyby','spring-step':'Two springs','kettle':'Kettle controller','bounded-factor':'Uncertainty bounds','scene-fork':'Branch a scene','lift-goal':'Lift detection','workcell-names':'Workcell names','pose-slack':'Pose constraints','policy-update':'Policy update','held-control':'Action gradients'};
const groups=[
  ['Getting started',[['start','Quickstart'],['setup','Installation'],['subjects','Explore by subject'],['agents','For agents']]],
  ['Physics',['pendulum','shared-heat','crystal-modes','flyby','spring-step','kettle']],
  ['Simulation',['bounded-factor','scene-fork','lift-goal','workcell-names','pose-slack']],
  ['Learning',['held-control','policy-update']],
  ['Reference',[['help','Troubleshooting']]]
];
const pages=groups.flatMap(([section,items])=>items.map(x=>Array.isArray(x)?x:[x,groupNames[x]]));
const current=()=>uri(location.hash.slice(1))||'start';
function header(tag,name,title,intro){
  return `<div class="kicker"><div class="eyebrow"><span class="number">${esc(tag)}</span><span class="divider">/</span><span>${esc(name)}</span></div>${linkButton()}</div><h2>${esc(title)}</h2><p class="intro">${esc(intro)}</p>`;
}
const links=(ids)=>`<section><h3>Related API</h3><div class="mini-nav">${linked(ids)}</div></section>`;
const explain=(meaning,limit)=>`<div class="interpret"><section><h3>What to look for</h3><p>${esc(meaning)}</p></section><section><h3>Scope</h3><p>${esc(limit)}</p></section></div>`;
const required=r=>r.requires.map(x=>extra[x]).join('\n');
function tutorial(r){
 const index=Object.keys(groupNames).indexOf(r.id)+1;
 const setup=required(r);
 const req=setup?sample('Additional package',setup):'';
 const hint=r.id==='crystal-modes'?' · Python 3.11+':'';
 const handoff=[r.goal,'Use an existing LeapSim checkout with the listed dependencies. Run this CPU example once and compare its printed values with the reference. If the run fails, report the first exception. Keep simulation results separate from observations.','',setup,r.code,'','Expected output',r.expected.trim(),'','Scope',r.caveat].filter(x=>x!==undefined).join('\n');
 return header(String(index).padStart(2,'0')+' / 13',r.domain,r.title,r.goal)+
 `<p class="small">CPU${hint} &nbsp; · &nbsp; <a href="#setup">Base installation</a>${setup?' + '+esc(r.requires.join(', ')):' only'}</p>`+
 req+sample('Python',r.code,'py',r.id)+sample('Expected output',r.expected.trimEnd(),'out')+
 explain(r.interpretation,r.caveat)+links(r.apis)+details('Give this task to an agent',sample('Task and success criteria',handoff));
}
function start(){
 return header('Quickstart','CPU · Linux · Python 3.10+','Will the servo cross its limit?','Run one feedback controller under 513 different loads. Then bound the probability that its position crosses 0.25 at any of 12 control steps.')+
 `<p class="small">Start in a <a href="#setup">LeapSim checkout</a> with a Python environment active. No task data or GPU required.</p>`+
 sample('Terminal',basic+'\n'+run)+
 `<figure><div class="sheet" id="figure"></div><label class="scrubber">Control step <input type="range" min="0" max="12" value="12" id="tick" step="1"><output id="value" for="tick"></output></label><figcaption class="figure-note"><b>Fig. 1</b><span>The gray band covers the possible positions for a fixed load drawn uniformly from −1 to 1. The red region shows where the position exceeds 0.25. Move the slider to inspect a step.</span></figcaption></figure>`+
 table(['Check','Expected value','How to read it'],[
   ['Discrete replay','513 worlds × 12 controls','Every simulated state must lie in the predicted interval.'],
   ['Crossing probability','18.74361038–18.74365807%','The bounds use the continuous load distribution.'],
   ['Unresolved mass','1 / 2,097,152','This portion of the probability remains undecided.']
 ],1)+
 `<p class="small">The controller starts at rest. Each world holds its load constant throughout the run. These bounds apply only to this model and load distribution.</p>`+
 details('Full terminal output',sample('Expected output',tube.output.trimEnd(),'out'))+
 details('How the calculation works',`<p>The simulation advances a one-sided springless servo. The action uses the current position and one previous position. Both start at zero.</p><p><code>${esc(tube.method)}</code></p><p>The reachable tube encloses the possible states at each step. The event is a strict crossing at least once. The example checks the probability interval against an independent analytic expression and replays a grid of 513 loads as a separate numerical check.</p>`)+
 `<div class="action-links"><a href="#pendulum">Try a short Python example ↗</a><a href="#subjects">Pick a subject ↗</a><a href="#agents">Use with an agent ↗</a></div>`+
 links(['leapsim.rollout.session.RolloutSession.reach','leapcore.sets.probabilistic.ProbZonotope','leapcore.sets.reach_tube.ReachTube.probability']);
}
function draw(){
 const f=$('figure');if(!f)return;
 const t=Number($('tick').value),v=tube.values[t];
 const width=Math.max(290,f.clientWidth),compact=width<550;
 const height=compact?202:222,L=44,R=width-25,T=35,B=height-33;
 const X=i=>L+(R-L)*i/12,Y=y=>B-(B-T)*y/.425;
 const pts=(k,a=0,z=12)=>tube.values.slice(a,z+1).map(v=>X(v.tick)+','+Y(k*v.upper)).join(' ');
 const label=(x,y,s,anchor='start',color='#54595a',size=11)=>`<text x="${x}" y="${y}" fill="${color}" text-anchor="${anchor}" font-size="${size}">${s}</text>`;
 let graph=label(13,20,'Position', 'start','#363736',12)+label(R,20,'Step '+t+'   /   max '+v.upper.toFixed(4),'end','#943b3d',12);
 for(const a of [0,.1,.2,.3,.4]){
   graph+=`<path d="M${L} ${Y(a)}H${R}" stroke="#d1d2cd" stroke-width=".7"/>`+label(L-9,Y(a)+4,a.toFixed(1),'end');
 }
 for(let i=0;i<=12;i+=compact?3:2){
   graph+=`<path d="M${X(i)} ${T}V${B}" stroke="#d7d7d1" stroke-width=".7"/>`+label(X(i),B+19,i,'middle');
 }
 graph+=`<polygon points="${L},${B} ${pts(1)} ${R},${B}" fill="#717b7d" opacity=".15"/>`;
 graph+=`<polygon points="${X(1)},${Y(.25)} ${pts(1,1)} ${R},${Y(.25)}" fill="#b04a46" opacity=".18"/>`;
 for(let i=1;i<13;i++)graph+=`<polyline points="${pts(i/13)}" fill="none" stroke="#575e60" stroke-width=".65" opacity=".42"/>`;
 graph+=`<polyline points="${pts(1)}" stroke="#272c2d" stroke-width="1.5" fill="none"/><path d="M${L} ${Y(.25)}H${R}" stroke="#96383c" stroke-width="1.2" stroke-dasharray="5 4"/><path d="M${L} ${T}V${B}H${R}" stroke="#575f61" stroke-width="1" fill="none"/>`;
 graph+=`<path d="M${X(t)} ${T}V${B}" stroke="#8d3336" opacity=".66"/><circle cx="${X(t)}" cy="${Y(v.upper)}" r="4" fill="#983739" stroke="#f1f0ec" stroke-width="1.4"/>`;
 graph+=`<rect x="${R-77}" y="${Y(.25)-9}" width="75" height="17" fill="#f1f0ec"/>`+label(R-6,Y(.25)+3.5,'Limit   0.25','end','#902f32');
 f.innerHTML=`<svg role="img" aria-label="Analytical reachable position over 12 controls. Upper position at step ${t} is ${v.upper.toFixed(4)}." viewBox="0 0 ${width} ${height}" xmlns="http://www.w3.org/2000/svg">${graph}</svg>`;
 $('value').textContent=t+' / 12';
}
function setup(){
 return header('Installation','Local checkout','Choose the smallest install for your task','The core package supports Python 3.10 and later. Python 3.11 or 3.12 is a convenient choice for the optional examples here.')+
 `<h3>1. Open the repository</h3><p>Use an existing checkout if you have one. Cloning requires access to the <a href="https://github.com/WeichenFan/LeapSim">LeapSim repository</a>. You can explore the <a href="./#subjects">web experiments</a> without an account.</p>`+
 sample('Linux shell',clone)+`<h3>2. Create a clean environment</h3>`+sample('Terminal',venv)+
 `<h3>3. Run a small check</h3>`+
 sample('Terminal','python -m leapsim.agentic subjects observe mechanics 60')+
 `<p>Check the JSON result. A one-metre pendulum released at 60° has a period of about <b>2.152875 s</b> in this ideal model.</p><h3>Optional packages</h3>`+
 table(['Task','Install from the root of the checkout'],[
  ['<a href="#crystal-modes">Crystal modes</a> · Python 3.11+','<code>'+esc(extra['leapsim[crystal]'])+'</code>'],
  ['<a href="#held-control">Tensor gradients</a>','<code>'+esc(extra['leapsim[first-order]'])+'</code>'],
  ['<a href="#pose-slack">LEAP++ pose constraints</a>','<code>'+esc(extra['lap[g4]'])+'</code>']
 ])+
 `<p class="small">LEAP++ installs separately and imports as <code>lap</code>. CUDA examples require a compatible NVIDIA setup. Select the matching CuPy extra, <code>cuda12</code> or <code>cuda13</code>. The tutorials here run on the CPU.</p><p class="small">The catalog includes preview tasks that require separate data. Installing the package does not supply those assets.</p>`+
 details('More installation checks',sample('Terminal','python -m pip check\npython -c "import leapsim, leapcore; print(leapsim.__file__)"'))+
 `<div class="action-links"><a href="#start">Run the quickstart ↗</a><a href="#help">Troubleshooting ↗</a></div>`;
}
function directory(slug){
 const s=subjects.find(x=>x.id===slug)||subjects[0];
 const op=(key,label,chosen)=>`<option value="${esc(key)}"${chosen?' selected':''}>${esc(label)}</option>`;
 const divisions=Array.from(new Set(subjects.map(x=>x.division)));
 const p=s.parameter;const v=s.response;
 const result=esc(String(s.expected).trim()+' '+v.result_unit);
 return header('Subject examples','36 worked values','Explore by subject','Choose a discipline, run the same example in Python or the terminal, then compare it with the web experiment.')+
 `<div class="chooser"><label>Division<select id="division">${divisions.map(k=>op(k,k,s.division===k)).join('')}</select></label><label>Subject<select id="subject">${subjects.filter(k=>k.division===s.division).map(k=>op(k.id,k.name,k.id===s.id)).join('')}</select></label></div><h3>${esc(s.name)}</h3><p>${esc(s.title)}</p>`+
 table(['Input','Supported range','Example','Expected '+s.result.label.toLowerCase()],[[esc(p.label),esc(p.min+' to '+p.max+' '+p.unit),esc(p.value+' '+p.unit),'<b>'+result+'</b>']])+
 sample('Python',s.code,'py','subject-'+s.id)+sample('Expected output',s.expected.trimEnd(),'out')+
 details('Command and JSON response',sample('Terminal',s.command)+sample('Reference response',JSON.stringify(s.response,null,2),'out'))+
 explain(v.method,v.limit)+`<div class="action-links"><a href="./#subject/${s.id}">Open experiment ↗</a><a href="theory.html#subject_${s.id}/${s.id}">Checked statement ↗</a><a href="static/docs/subjects.json" download>36 examples ↓</a></div>`+
 links(['leapsim.research.subjects.list_subjects','leapsim.research.subjects.read','leapsim.research.subjects.observe'])+
 details('All subjects',table(['Division','Subject','Identifier'],subjects.map(x=>[esc(x.division),`<a href="#subjects/${x.id}">${esc(x.name)}</a>`,`<code>${esc(x.id)}</code>`]),subjects.indexOf(s)));
}
function agents(){
 const brief=`Reproduce the pendulum tutorial in a local LeapSim checkout.
Use a CPU with the base dependencies. Read the entry for
leapsim.research.subjects.observe in static/docs/api.json.
Run the snippet with id "pendulum" in static/docs/recipes.json.
Compare stdout with the stored example and report any difference.
Include the software revision, input units and assumptions.
If imports fail, report the missing package. Keep the checkout
unchanged. Use simulation only.`;
 return header('For agents','Reusable instructions','Give an agent a checkable task','Start from a named example. The reference files include inputs, expected output, dependencies and a limit on what each result shows.')+
 sample('Copy this task',brief)+
 `<div class="action-links"><a href="llms.txt">Read llms.txt ↗</a><a href="leapsim-examples.zip" download>Download the kit ↓</a></div>`+
 table(['File','Read first','Use'],[
 ['<a href="static/docs/recipes.json">recipes.json</a>','<code>id</code> · <code>requires</code>','13 independent snippets with stdout and related API names.'],
 ['<a href="static/docs/subjects.json">subjects.json</a>','<code>id</code> · <code>parameter</code>','36 subject examples with input ranges, units and JSON results.'],
 ['<a href="static/docs/api.json">api.json</a>','<code>items[].id</code> · <code>status</code>','Resolve aliases, inspect arguments and check for interface-only definitions.'],
 ['<a href="static/docs/reach.json">reach.json</a>','<code>output</code> · <code>low</code> · <code>high</code>','Check the CPU example’s output and probability interval.']
 ])+
 `<h3>Run one example from the kit</h3><p>Install LeapSim from a source checkout first. Extract the kit, then run these commands in the extracted directory using the same Python environment.</p>`+
 sample('Terminal','python examples/pendulum.py\npython check.py pendulum')+
 sample('Expected output','2.0061 s -> 2.3678 s\n18.0% longer\nPASS pendulum','out')+
 `<p class="small">The checker runs a named local example and compares its stdout with the saved value. Read the source before running it. The kit contains examples and metadata. The package and optional task data come separately.</p><h3>What to report</h3><ol class="instructions"><li>Record the checkout revision, Python version and optional dependency versions.</li><li>Preserve arguments, units and any random seed. Return the measured output and the reference side by side.</li><li>Separate an example match, a check of a mathematical statement and a claim about physical behavior.</li></ol>`+
 details('Read API metadata safely',`<p><code>status = contract</code> identifies an interface. <code>declared</code> means a definition exists in the indexed source. Look for a linked tutorial to find an executed example. A JSON null in the default field means no default is recorded. The string <code>None</code> represents an explicit Python default.</p>`+
 sample('Python','import json\nfrom pathlib import Path\n\napi = json.loads(Path("static/docs/api.json").read_text())\nentries = {x["id"]: x for x in api["items"]}\nentry = entries["leapsim.research.subjects.observe"]\nprint(entry["signature"])','py'));
}
function help(){
 return header('Reference','Diagnostics','When an example fails','Check the interpreter, package and input in that order. Use the smallest example that reproduces the issue.')+
 sample('Terminal','python --version\npython -m pip check\npython -c "import leapsim; print(leapsim.__file__)"')+
 table(['Symptom','What to check'],[
 ['<code>ModuleNotFoundError</code>','From the repository root, install with the same Python interpreter that runs the example. See <a href="#setup">installation</a>.'],
 ['Missing <code>lap</code>','Install the separate <code>./leap_plus[g4]</code> package for the pose tutorial.'],
 ['Missing MDAnalysis','Use Python 3.11 or later and the <code>crystal</code> extra.'],
 ['Missing PyTorch','Install the <code>first-order</code> extra. Check that the tensor and its inputs share a device and dtype.'],
 ['Unknown subject or input rejected','Check the slug and allowed parameter grid. Use the displayed units in <a href="#subjects">subject examples</a>.'],
 ['Missing task assets','Some preview tasks have separate data. The <a href="#start">CPU quickstart</a> works without those assets.'],
 ['Output differs','Compare the revision, dependency versions, units and precision before changing the expected value. Preserve the observed output.'],
 ['<code>NotImplementedError</code>','Look up the symbol in the <a href="api.html">API reference</a>. Check for an interface-only entry or an unsupported operation.']
 ])+`<h3>Inspect a subject definition</h3>`+sample('Terminal','python -m leapsim.agentic subjects list\npython -m leapsim.agentic subjects read mechanics')+
 `<p class="small">A successful replay tests this example under its stated assumptions. Read the <a href="theory.html">formal statements</a> for their exact mathematical scope.</p>`;
}
let plot;
function show(move=false){
 const [wanted,sub]=current().split('/'),id=pages.some(([k])=>wanted===k)?wanted:'start';
 const pos=pages.findIndex(([k])=>k===id),r=recipes.find(z=>z.id===id);
 const prev=pages[pos-1],next=pages[pos+1];
 const pager=`<nav class="pager" aria-label="Tutorial pages">${prev?`<a href="#${prev[0]}">← ${esc(prev[1])}</a>`:''}${next?`<a href="#${next[0]}">${esc(next[1])} →</a>`:'<a href="api.html">API reference →</a>'}</nav>`;
 const previousFocus=document.activeElement?.id;
 plot?.disconnect();fresh();
 doc.innerHTML=(r?tutorial(r):({start,setup,subjects:()=>directory(sub),agents,help})[id]())+pager;
 document.title=pages[pos][1]+' · LeapSim user guide';
 pick.value=id;
 for(const a of nav.querySelectorAll('a')){
    if(a.hash==='#'+id)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current');
 }
 if(id==='start'){
  $('tick').oninput=draw;plot=new ResizeObserver(draw);plot.observe($('figure'));draw();
 }
 if(id==='subjects'){
   $('division').onchange=()=>location.hash='subjects/'+subjects.find(s=>s.division===$('division').value).id;
   $('subject').onchange=()=>location.hash='subjects/'+$('subject').value;
 }
 if(move){
    if(['subject','division'].includes(previousFocus)&&$(previousFocus))$(previousFocus).focus({preventScroll:true});
    else{window.scrollTo({top:0,behavior:'instant'});if(previousFocus!=='choose-topic')doc.focus({preventScroll:true})}
 }
}
if(recipes) {
 let counter=0;
 nav.innerHTML=groups.map(([title,items],i)=>`${i===0?'':'<h3>'+esc(title)+'</h3>'}${items.map(x=>{const r=typeof x==='string',id=r?x:x[0],label=r?groupNames[x]:x[1];return `<a href="#${id}">${r?'<span class="rank">'+String(++counter).padStart(2,'0')+'</span>':''}${esc(label)}</a>`}).join('')}`).join('');
 pick.innerHTML=pages.map(([id,l])=>`<option value="${id}">${esc(l)}</option>`).join('');
 pick.onchange=()=>location.hash=pick.value;
 window.addEventListener('hashchange',()=>show(true));
 document.addEventListener('keydown',e=>{if(e.key==='/'&&!e.altKey&&!e.metaKey&&!e.ctrlKey&&!e.target.closest('input,textarea,select')){e.preventDefault();location.href='api.html?find=1'}});
 show();
}
