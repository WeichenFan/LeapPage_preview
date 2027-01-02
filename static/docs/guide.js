import {science,wireScience} from './science.js?v=science14';
import {kernelir,wireKernelir} from './kernelir.js?v=loop1';
import {gripperGaps,wireGaps,stateChecks} from './probability.js?v=steps1';
import {benchmarks,wireBenchmarks} from './benchmarks.js?v=public2';
import {reportPage,wireReports} from './reports.js?v=studies1';
import {lawStudies,wireLawStudies} from './law-studies.js?v=series3';
import {resolution} from './resolution.js?v=modules1';
import {motion} from './motion.js?v=modules1';
import {ownTask} from './own-task.js?v=steps1';
import {projectPage,wireProject,projectJump} from './projects.js?v=1228v';
import {tabletop,coverage,wireCoverage} from './tabletop.js?v=steps1';
import {$,copy,esc,load,uri,sample,table,apiLink,linked,linkButton,details,fresh,unavailable} from './shared.js';
const doc=$('article'),nav=$('guide-nav'),pick=$('choose-topic');
// Keep full-page links out of the tutorial route list and the previous/next pager.
const equations=[...nav.querySelectorAll('a[href^="equations.html#"],a[href^="solvers.html#"]')];
const equationNote=doc.querySelector('.equation-note');
const [recipes,subjects,tube,catalog,robots,workbook]=await Promise.all(['recipes','subjects','reach','cases','robotics','projects'].map(x=>load(x+'.json?v=steps1'))).catch(err=>{unavailable(err);return []});
const basic='python -m pip install -e .';
const clone='git clone https://github.com/WeichenFan/LeanSim.git\ncd LeanSim\ngit checkout --detach 3311b014409e4c0ddbf5ee186bfa2b2195ced884';
const venv='python -m venv .venv\n. .venv/bin/activate\n'+basic;
const run='python -m leapsim.examples.kernelir_reach_tube';
const extra={'leansim[crystal]':"python -m pip install -e '.[crystal]'",'leansim[first-order]':"python -m pip install -e '.[first-order]'",'lap[g4]':"python -m pip install -e './leapharness/leap[g4]'"};
const groupNames={'pendulum':'Pendulum period','shared-heat':'Heat transfer','crystal-modes':'Crystal vibration','flyby':'Gravitational flyby','spring-step':'Two springs','kettle':'Kettle controller','bounded-factor':'Uncertainty bounds','scene-fork':'Branch a scene','lift-goal':'Lift detection','workcell-names':'Workcell names','pose-slack':'Pose constraints','policy-update':'Policy update','franka-step':'Arm response','held-control':'Action gradients'};
const groups=[
  ['Getting started',[['start','Quickstart'],['setup','Installation'],['subjects','Explore by subject'],['science','Scientific models'],['benchmarks','Public benchmarks'],['robotics','Robotics'],['coverage','Task coverage'],['agents','For agents']]],
  ['Worked projects',[["gpu", "GPU batches"], ["own-task", "Train on your own object"], ["resolution", "Adaptive resolution"], ["motion", "Air and inertia"], ["tabletop", "Tabletop manipulation"], ["cloning", "Behavior cloning"], ["rl", "Train with PPO"], ["materials", "Material accuracy"], ["extend", "Extend LeanSim"]]],
  ['Physics',[['kernelir','KernelIR loops'],['law-studies','Physical laws'],'pendulum','shared-heat','crystal-modes','flyby','spring-step','kettle']],
  ['Simulation',[['gripper-gaps','Gripper gaps'],'bounded-factor','scene-fork','lift-goal','workcell-names','pose-slack','franka-step']],
  ['Learning',['held-control','policy-update']],
  ['Reference',[['state-checks','State checks'],['checks','Formula checks'],['help','Troubleshooting']]]
];
const pages=groups.flatMap(([section,items])=>items.map(x=>Array.isArray(x)?x:[x,groupNames[x]]));
const current=()=>uri(location.hash.slice(1)).replace(/^materials\/comparing-with-leancore$/, 'materials/comparing-with-leapcore')||'start';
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
 const handoff=tasks.find(x=>x.id===r.id).prompt;
 return header(String(index).padStart(2,'0')+' / '+recipes.length,r.domain,r.title,r.goal)+
 `<p class="small">CPU${hint} &nbsp; · &nbsp; <a href="#setup">Base installation</a>${setup?' + '+esc(r.requires.join(', ')):' only'}</p>`+
 req+sample('Python',r.code,'py',r.id)+sample('Expected output',r.expected.trimEnd(),'out')+
 explain(r.interpretation,r.caveat)+links(r.apis)+'<div class="action-links"><a href="#agents/'+r.id+'">Open the agent task ↗</a></div>'+details('Give this task to an agent',sample('Task and success criteria',handoff));
}
function projectDoors(){
 return `<div class="project-doors"><a href="#gpu"><b>Split 37 worlds</b><span>GPU ↗</span></a><a href="#cloning"><b>Clone a policy</b><span>Data ↗</span></a>
 <a href="#rl"><b>Train with PPO</b><span>Control ↗</span></a><a href="#materials"><b>Measure error</b><span>Materials ↗</span></a>
 <a href="#resolution"><b>Choose detail</b><span>Physics ↗</span></a>
 <a href="#motion"><b>Wing and seat</b><span>Dynamics ↗</span></a>
 <a href="#law-studies"><b>Check a law</b><span>22 models ↗</span></a>
 <a href="#extend"><b>Add a law</b><span>Python ↗</span></a>
 <a href="#benchmarks"><b>Public benchmarks</b><span>View results ↗</span></a></div>`;
}
function start(){
 return header('Quickstart','CPU · Linux · Python 3.10+','Will the servo cross its limit?','Run one feedback controller under 513 different loads. Then bound the probability that its position crosses 0.25 at any of 12 control steps.')+
 `<p class="small">Start in a <a href="#setup">LeanSim checkout</a> with a Python environment active. No task data or GPU required.</p>`+
 projectDoors()+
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
 `<div class="action-links"><a href="#pendulum">Try a short Python example ↗</a><a href="#subjects">Pick a subject ↗</a><a href="#robotics">Try robotics ↗</a><a href="#agents">Use with an agent ↗</a></div>`+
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
 return header('Installation','Local checkout','Choose the smallest install for your task','The CPU examples and API reference use LeanSim 0.1.6 at checkout 3311b014. The separate robotics tutorials use revision a411ff1. The core package supports Python 3.10 and later. Python 3.11 or 3.12 is a convenient choice for the optional examples here.')+
 `<h3>1. Open the repository</h3><p>Use an existing checkout if you have one. Cloning requires access to the <a href="https://github.com/WeichenFan/LeanSim">LeanSim repository</a>. You can explore the <a href="./#subjects">web experiments</a> without an account.</p>`+
 sample('Linux shell',clone)+`<h3>2. Create a clean environment</h3><p>Use a fresh environment when switching from the earlier distribution. Installing LeanSim provides LeapSim (<code>leapsim</code>) for tasks and LeapCore (<code>leapcore</code>) for physics. Source directories and <code>LEAPSIM_*</code> variables keep their original names.</p>`+sample('Terminal',venv)+
 sample('Python imports','import leapsim as ls\nfrom leapcore.thermal import Body','py')+
 `<h3>3. Run a small check</h3>`+
 sample('Terminal','leapsim-check --packages-only\npython -m leapsim.agentic subjects observe mechanics 60')+
 `<p>Check the JSON result. A one-metre pendulum released at 60° has a period of about <b>2.152875 s</b> in this ideal model.</p><h3>Optional packages</h3>`+
 table(['Task','Install from the root of the checkout'],[
  ['<a href="#crystal-modes">Crystal modes</a> · Python 3.11+','<code>'+esc(extra['leansim[crystal]'])+'</code>'],
  ['<a href="#held-control">Tensor gradients</a>','<code>'+esc(extra['leansim[first-order]'])+'</code>'],
  ['<a href="#pose-slack">LEAP pose constraints</a>','<code>'+esc(extra['lap[g4]'])+'</code>']
 ])+
 `<p class="small">LeapHarness includes LEAP. Install the planner separately and import it as <code>lap</code>. CUDA examples require a compatible NVIDIA setup. Select the matching CuPy extra, <code>cuda12</code> or <code>cuda13</code>. The tutorials here run on the CPU.</p><p class="small">The catalog includes preview tasks that require separate data. Installing the package does not supply those assets.</p>`+
 details('LEAP inside LeapHarness',`<p>Run these commands at the repository root. The pose examples only need the Python planner. For motion checks, install Lean 4.19.0 with Lake and build the checker in the same checkout.</p>`+
 sample('Terminal',extra['lap[g4]']+'\npython -c "import lap; print(lap.__file__)"')+
 sample('Lean motion checks','(cd leapharness/leap/lean && lake build leaplib-check)\nexport LEAPLIB_CHECK="$PWD/leapharness/leap/lean/.lake/build/bin/leaplib-check"\ntest -x "$LEAPLIB_CHECK"')+
 `<p>After updating an editable installation, run the install line again. Check that the printed path ends in <code>leapharness/leap/python/lap/__init__.py</code>. Prepare a fresh <a href="https://github.com/WeichenFan/LeanSim/tree/3311b014409e4c0ddbf5ee186bfa2b2195ced884/leapharness#prepare-the-bundle">observer bundle</a> to keep the planner, checker and source aligned.</p><p>Keep older traces intact. When reading mixed runs, accept both sets of labels.</p>`+
 table(['Field','Earlier traces','Current traces'],[
   ['Plan event','<code>leap_plus_plan</code>','<code>leap_plan</code>'],
   ['Controller','<code>leap_plus</code>','<code>leap</code>'],
   ['Timing mode','<code>leap_plus</code>','<code>leap</code>']
 ])+`<p>Use the <a href="#pose-slack">pose tutorial</a> or open the <a href="api.html#lap.differentiable.graph.Problem">LEAP API</a>.</p>`)+
 details('More installation checks',sample('Terminal','python -m pip check\npython -c "import leapsim, leapcore; print(leapsim.__file__, leapcore.__file__)"'))+
 `<div class="action-links"><a href="#start">Run the quickstart ↗</a><a href="#help">Troubleshooting ↗</a></div>`;
}
function directory(slug){
 const s=subjects.find(x=>x.id===slug)||subjects[0];
 const op=(key,label,chosen)=>`<option value="${esc(key)}"${chosen?' selected':''}>${esc(label)}</option>`;
 const divisions=Array.from(new Set(subjects.map(x=>x.division)));
 const p=s.parameter;const v=s.response;
 const result=esc(String(s.expected).trim()+' '+v.result_unit);
 return header('Subject examples','36 worked values','Explore by subject','Choose a discipline, run the same example in Python or the terminal, then compare it with the web experiment.')+
 `<p><a href="#checks">Check the 36 example formulas</a> or try eight questions in the <a href="library.html">reading guide</a>.</p><div class="chooser"><label>Division<select id="division">${divisions.map(k=>op(k,k,s.division===k)).join('')}</select></label><label>Subject<select id="subject">${subjects.filter(k=>k.division===s.division).map(k=>op(k.id,k.name,k.id===s.id)).join('')}</select></label></div><h3>${esc(s.name)}</h3><p>${esc(s.title)}</p>`+
 table(['Input','Supported range','Example','Expected '+s.result.label.toLowerCase()],[[esc(p.label),esc(p.min+' to '+p.max+' '+p.unit),esc(p.value+' '+p.unit),'<b>'+result+'</b>']])+
 sample('Python',s.code,'py','subject-'+s.id)+sample('Expected output',s.expected.trimEnd(),'out')+
 details('Command and JSON response',sample('Terminal',s.command)+sample('Reference response',JSON.stringify(s.response,null,2),'out'))+
 explain(v.method,v.limit)+`<div class="action-links"><a href="./#subject/${s.id}">Open experiment ↗</a><a href="theory.html#subject_${s.id}/${s.id}">Checked statement ↗</a><a href="#agents/subject-${s.id}">Agent task ↗</a><a href="static/docs/subjects.json" download>36 examples ↓</a></div>`+
 links(['leapsim.research.subjects.list_subjects','leapsim.research.subjects.read','leapsim.research.subjects.observe'])+
 details('All subjects',table(['Division','Subject','Identifier'],subjects.map(x=>[esc(x.division),`<a href="#subjects/${x.id}">${esc(x.name)}</a>`,`<code>${esc(x.id)}</code>`]),subjects.indexOf(s)));
}
const tasks=catalog?.cases||[];
const matched=name=>name.startsWith('subject-')?subjects.find(q=>q.id===name.slice(8)):recipes.find(q=>q.id===name);
function exampleRoute(name){
 const row=matched(name);
 return `<a href="#${name.startsWith('subject-')?'subjects/'+name.slice(8):name}">${esc(row.name||groupNames[name])} ↗</a>`;
}
let filterText='',filterGroup='All';
const selectedTasks=()=>tasks.filter(t=>(filterGroup==='All'||filterGroup===t.group||filterGroup===t.domain)&&filterText.toLowerCase().trim().split(/\s+/).every(term=>[t.action,t.group,t.domain,t.id,t.inputs,...t.examples,...t.requires].join(' ').toLowerCase().includes(term)));
function taskLinks(selected){
 const values=selectedTasks();
 return values.length?values.map(t=>`<a href="#agents/${t.id}" id="pick-${t.id}"${t.id===selected?' aria-current="true"':''}><span>${esc(t.domain)}<small>${t.examples.length>1?'× '+t.examples.length:''}</small></span>${esc(t.action)}</a>`).join(''):'<p>No matches. Try a subject, API package or example name.</p>';
}
function taskBody(t){
 const term='python agent.py run '+t.id;
 const scope=`<h4>What to report</h4><p>${esc(t.check)}</p><h4>If results differ</h4><p>${esc(t.diagnose)}</p>`;
 return `<section id="task-notes" aria-labelledby="case-title"><div class="case-head"><div class="eyebrow"><span class="number">${esc(t.domain)}</span> / <span>${esc(t.id)}</span></div><button type="button" id="copy-brief">Copy prompt</button></div><h3 id="case-title" tabindex="-1">${esc(t.action)}</h3>
 <p>${esc(t.inputs)}</p><p class="small">CPU &nbsp; · &nbsp; <a href="#setup">${esc(t.requires.join(' + ')||'Base installation')}</a></p>
 <div class="action-links">${t.examples.map(exampleRoute).join('')}</div>
 ${sample('From the extracted kit',term)}
 ${scope}
 ${details('Reference output',t.examples.map(id=>sample(id,matched(id).expected.trimEnd(),'out')).join('')+'<p>'+esc(t.scope)+'</p>')}
 ${t.requires.length?details('Install dependencies from source',sample('From the checkout',required(t))):''}
 ${sample('Copy the full task for an agent',t.prompt,'brief')}</section>`;
}
const commandText=id=>'python agent.py list\npython agent.py show '+id+'\npython agent.py run '+id;
function agents(slug){
 if(!slug){filterGroup='All';filterText=''}
 const t=tasks.find(t=>t.id===slug)||tasks[0];
 if(!selectedTasks().includes(t)){filterGroup='All';filterText=''}
 const options=Array.from(new Set(['All','Comparisons','Robotics','Learning','Walkthroughs',...tasks.map(t=>t.group)]));
 return header('For agents',tasks.length+' cases · 50 CPU scripts','Choose a task for an agent','Compare two models, check an output or trace a discrepancy. Each task includes a prompt, a command and a reference result.')+
 `<div class="action-links"><a href="leansim-examples.zip" download>Download the kit ↓</a><a href="llms.txt">Read llms.txt ↗</a><a href="static/docs/cases.json">Browse cases.json ↗</a><a href="#robotics">Robotics guide ↗</a></div>
 <details><summary>Longer projects for an agent</summary><p>Open a project and choose “Instructions for an agent” in the step menu. Each brief includes checks and a boundary for its claims.</p>${projectDoors()}</details>
 <details><summary>Research tasks an agent can reproduce</summary>
<p>Copy a brief into the agent with a clean checkout or the linked archive. Give it a separate output directory and read the generated report before accepting its conclusion.</p>
${sample('Check a prediction', 'Follow Materials → Account for uncertainty. Generate the 50 ppm Monel study, report each held discrepancy and its units, then list every missing bound and blocker. Save the immutable inputs and result. If the study is ineligible, stop there and explain why.')}
${sample('Find a numerical failure', 'Run both four-grid examples under Materials → Check the next refinement. Predict the fourth response using only the first three. Compare the signs of the last differences and keep the numerical error bound unset. Return both JSON reports.')}
${sample('Verify stress relaxation', 'Follow Materials → Transfer the method to silicone. Save the frozen forecasts before opening the late data. Compare smooth, power and last-reading predictions within each time window. Report the normalization time, worst residual and six missing bounds for column E.')}
${sample('Test transfer across labs', 'Extract ceramics-example.zip from Ceramic strength. Supply the linked NIST file. Run strength.py and test_strength.py in ceramics/. Check that each lab is held out once. Compare the Brier scores with empirical frequencies, report the tie rule and state what changes if a lab is dropped from the evaluation summary.')}
${sample('Compare policy rewards', 'Open the matched G1 study and download the table archive. Report the confirmation rule, misses, capped mean cost and full training time for each method separately. For Joint versus Smooth report the adjusted p-value and the paired unit. Do not describe a mean cost difference as simulator throughput.')}
${sample('Challenge a baseline', 'Open guide.html#materials/impact. Score every one of the 41 held impacts against both baselines and give each of the nine balls equal weight. Record all omitted groups and both winner directions. Do not infer transfer to a different ball.')}
${sample('Separate repeat variation', 'Open guide.html#materials/repeats. Preserve the 13 held scans. Report the four two-reading sets, the five excluded from that calculation, and mean error above the attainable minimum in micrometres. Return the saved JSON and all assumptions.')}
${sample('Replay a broken lead', 'Follow guide.html#materials/lead on CPU. Compare the last two endpoint locations at two integration steps and the sampled energy drift. State which quantity triggers the release, which inputs were measured and which motion came from the solver.')}
${sample('Check a GPU split', 'Open guide.html#gpu/compare. Confirm allocation, run the CPU plan, then compare saved one- and two-device summaries if assigned both. Preserve command order, digest, world flags and lengths. If only CPU is available, stop at the plan and record execution as untested.')}
${sample('Check a prediction radius', 'Follow guide.html#materials/radius. Reproduce the synthetic packet. Report rank, coverage, width and worst missed ID. Exercise both exit checks. Explain why the target can fail on a complete packet.')}
${sample('Move one radius', 'Follow guide.html#materials/pushing. Keep trial IDs and metres-to-millimetres conversion fixed. Compare local ABS and Delrin counts with the transfer of the Delrin radius to PU. Report what changed and what stayed fixed.')}
${sample('Count liquid neighbours', 'Follow guide.html#materials/argon. Use the original reference member and saved shell counts. Compare the ranking by curve error and by coordination number. Distinguish MDAnalysis agreement from measurement agreement.')}
${sample('Test the humidity shift', 'Follow guide.html#materials/history. Fit at 10 and 40 percent, calibrate at 70 and keep 100 untouched. For the matched forecast compare pooled band and full-spectrum hits. Identify one narrow miss and give the frequency.')}
${sample('Rebuild solar power', 'Use solar-example.zip and its README. Run test_solar and then both independent readers with the original data. Keep all single-point scans unscored. Report errors with and without the resistance correction for each test date.')}
${sample('Keep the stopped learners', 'Follow guide.html#rl/stability. Count all 96 starts, including numerical stops. Report passes at the last visit separately from two-visit confirmations. Give the eight adjusted results before drawing a comparison.')}
${sample('Freeze a forecast', 'Follow guide.html#materials/forecast. Record the forecast digest before scoring. Report the first missed point, error units and group counts. Change one input and show that the old digest is rejected.')}
${sample('Check a dry soil curve', 'Follow guide.html#materials/drying. Compare the count of samples with lower error to the count of readings within tolerance. Pick one impossible prediction under a fitted floor and explain both instrument ranges.')}
${sample('Switch the time window', 'Follow guide.html#materials/rocking. Compare two quadrature resolutions and two scoring windows. State the release geometry, first impact and any reversal of the model ranking.')}
${sample('Audit a walking reward', 'Follow guide.html#rl/tracking. Read all four rows and isolate one reward contrast. Report training, transfer and Brier loss separately. Explain why the last number depends on the script schedule.')}
<p><a href="#materials/forecast">Forecast ↗</a> · <a href="#materials/drying">Soil ↗</a> · <a href="#materials/rocking">Pivots ↗</a> · <a href="#rl/tracking">G1 tracking ↗</a></p>
<p><a href="#materials/radius">Prediction radii ↗</a> · <a href="#materials/argon">Argon ↗</a> · <a href="#materials/history">Sweeps ↗</a> · <a href="solar-example.zip">Solar files ↓</a> · <a href="#rl/stability">G1 stability ↗</a></p>
<p><a href="#materials/impact">Impact steps ↗</a> · <a href="#materials/repeats">Repeat scans ↗</a> · <a href="#materials/lead">Lead motion ↗</a> · <a href="#gpu/compare">GPU summaries ↗</a></p>
<p><a href="guide.html#materials">Material steps ↗</a> · <a href="ceramics.html">Ceramic strength ↗</a> · <a href="matched.html">G1 comparison ↗</a></p></details>
 <div class="case-search">
 <label>Search cases<input type="search" id="case-search" autocomplete="off" value="${esc(filterText)}" placeholder="Arm motion, crystal, gradients…" aria-controls="case-list"></label>
 <label>Area<select id="case-area" aria-controls="case-list">${options.map(k=>`<option value="${esc(k)}"${k===filterGroup?' selected':''}>${esc(k==='All'?'All areas':k)}</option>`).join('')}</select></label>
 <button type="button" id="clear-cases">Reset</button></div>
 <div class="case-work">
 <div><div class="case-count"><span id="case-count" role="status">${selectedTasks().length} of ${tasks.length}</span><span>Scripts</span></div>
 <nav aria-label="Agent cases" id="case-list">${taskLinks(t.id)}</nav></div>
 ${taskBody(t)}</div>
 <h3>Run and report</h3>
 <ol class="instructions"><li>Use an environment with <a href="#setup">LeanSim installed</a>. Extract the kit, enter its directory and inspect the named scripts.</li><li>Read the task, then run it. A match checks the complete printed result. Verify the task’s arithmetic and interpretation separately.</li><li>Record the installed revision and versions. Keep the original inputs, units, observed output and any discrepancy. The kit uses checkout <code>${esc(catalog.revision.slice(0,8))}</code>.</li></ol>`+
 details('Commands and JSON results','<div id="case-commands">'+sample('Terminal',commandText(t.id))+'</div>'+
 table(['Exit code','Meaning'],[['0','Each named script matched its reference stdout.'],['1','Inspect error, stderr, exit_code and both outputs in examples[].'],['2','Check the case ID, catalog and kit integrity.']])+
 `<p>The run command emits a JSON object containing <code>passed</code>, <code>environment</code> and <code>examples</code>. Run only trusted local scripts and packages. The command checks file digests. It does not isolate arbitrary code.</p>`)+
 details('Structured reference files',table(['Reference','Contents'],[
 ['<a href="static/docs/cases.json">cases.json</a>','57 prompts, inputs, examples, checks and diagnostic steps.'],
 ['<a href="static/docs/recipes.json">recipes.json</a>','14 tutorials with output, dependencies and API identifiers.'],
 ['<a href="static/docs/robotics.json">robotics.json</a>','Robot commands and data requirements with verification status.'],
 ['<a href="static/docs/subjects.json">subjects.json</a>','36 examples with units, input ranges and limits.'],
 ['<a href="static/docs/api.json">api.json</a>','1,333 entries in the web index. The example kit includes the same API reference.'],
 ['<a href="static/docs/reach.json">reach.json</a>','The quickstart probability bounds and numerical checks.']
 ]))+details('Read API metadata',`<p><code>contract</code> marks an interface. A <code>declared</code> entry appears in source. Look for examples before assuming a call has been tested. A JSON null denotes a missing default. The string <code>None</code> records an explicit Python default.</p>`+
 sample('Python','import json\nfrom pathlib import Path\n\napi = json.loads(Path("static/docs/api.json").read_text())\nentries = {key: x for x in api["items"] for key in [x["id"], *x["aliases"]]}\nprint(entries["leapsim.research.subjects.observe"]["signature"])','py'));
}
function wireTasks(slug){
 let id=(tasks.find(t=>t.id===slug)||tasks[0]).id;
 const panel=$('case-list');
 const copyBrief=async e=>{
   const button=e.target.closest('#copy-brief');
   if(!button)return;
   if(await copy(tasks.find(t=>t.id===id).prompt)){
      button.textContent='Copied';button.disabled=true;
      setTimeout(()=>{button.textContent='Copy prompt';button.disabled=false},1500);
   }
 };
 doc.querySelector('.case-work').addEventListener('click',copyBrief);
 panel.addEventListener('click',e=>{
   const a=e.target.closest('a');
   if(a&&a.hash===location.hash&&matchMedia('(max-width:755px)').matches){
     $('case-title').focus({preventScroll:true});$('task-notes').scrollIntoView({block:'start'});
   }
 });
 const refresh=()=>{
   filterText=$('case-search').value;filterGroup=$('case-area').value;
   const rows=selectedTasks();
   panel.innerHTML=taskLinks(id);panel.scrollTop=0;
   $('task-notes').hidden=!rows.length;
   $('case-count').textContent=rows.length+' of '+tasks.length;
   if(rows.length&&!rows.some(r=>r.id===id)){
     history.replaceState(null,'','#agents/'+rows[0].id);
     id=rows[0].id;
     $('task-notes').outerHTML=taskBody(rows[0]);
     panel.innerHTML=taskLinks(id);
     $('case-commands').innerHTML=sample('Terminal',commandText(id));
   }
 };
 $('case-search').oninput=refresh;
 $('case-area').onchange=refresh;
 $('case-search').onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();panel.querySelector('a')?.focus()}};
 $('clear-cases').onclick=()=>{$('case-search').value='';$('case-area').value='All';refresh();$('case-search').focus()};
 const link=$('pick-'+id);
 if(link)panel.scrollTop=Math.max(0,link.getBoundingClientRect().top-panel.getBoundingClientRect().top+panel.scrollTop-Math.floor(panel.clientHeight/3));
}

function robotics(){
 const row=recipes.find(r=>r.id==='franka-step');
 const runs=robots.tutorials;
 const lab=(r,i)=>`<div class="robot-route"><div class="eyebrow"><span class="number">${i<2?'CPU · reproduced':'CUDA · source review only'}</span></div>
 <h3>${esc(r.title)}</h3><p>${esc(r.inputs)}</p><p class="small">${esc(r.requirements)}</p>
 ${sample('Terminal',r.command)}
 <p><b>${i<2?'Reference result':'Fields to inspect'}</b> &nbsp;${esc(r.metrics)}</p>
 <p>${esc(r.check)}</p><p class="small">${esc(r.scope)}</p></div>`;
 return header('Robotics','Simulation · Research use','How much of the motion did we command?','Run two identical Franka arms. Keep one at its initial targets and ask the other to move joint q1 by 0.10 rad. Both move under gravity.')+
 `<div class="action-links"><a href="#franka-step">Run the Python example ↗</a><a href="#gripper-gaps">Test finger clearance ↗</a><a href="#tabletop">Carry a cube to a tray ↗</a><a href="#coverage">Find a task layout ↗</a><a href="#agents/arm-motion">Give it to an agent ↗</a><a href="./#learning">See G1 policy learning ↗</a></div>
 <figure class="arm-figure">
 <div class="arm-sheet" role="img" aria-label="After 0.20 seconds the held arm drifts 0.03898 radians. The second arm moves 0.12744 radians in total. Its motion relative to the first arm is 0.08846 radians. Its tracking error is positive 0.02744 radians.">
 <div class="arm-label"><span>Joint q1</span><span>Change in angle &nbsp; / &nbsp; rad</span></div>
 <div class="arm-line"><span>Hold</span><div><i style="width:27.842857%"></i></div><b>+0.03898</b></div>
 <div class="arm-line"><span>Command</span><div><i style="width:27.842857%"></i><i class="arm-added" style="width:63.185714%"></i></div><b>+0.12744</b></div>
 <div class="arm-scale"><div><span>0</span><span>Target 0.10</span></div></div>
 <div class="arm-key"><span>Drift under hold</span><span>Extra motion</span></div></div>
 <figcaption class="figure-note"><b>Fig. 2</b><span>After 100 steps of 2 ms, subtracting the hold drift gives <strong>+0.08846 rad</strong> of extra motion. The error against the commanded target uses the full motion and equals <strong>+0.02744 rad</strong>.</span></figcaption></figure>`+
 details('Python and reference output',sample('Python',row.code,'py',row.id)+sample('Expected output',row.expected.trimEnd(),'out')+`<p>${esc(row.caveat)}</p>`)+
 `<h3>Choose a robot experiment</h3><p>For the two CPU commands, start with the <a href="#setup">base installation</a>. Both run without a separate asset download.</p>`+
 runs.slice(0,2).map(lab).join('')+
 `<h3>Check the robot settings first</h3>
 <p>For native DualX5 tasks, compare the default pitch drives with the same contacts and no pitch drives. These two commands read configuration on a CPU before loading any task assets.</p>`+
 sample('Terminal','python -m leapsim.hub.physics_report table/push_t_block_onto_target\npython -m leapsim.hub.physics_report table/push_t_block_onto_target --profile physical')+
 table(['Requested profile','Pitch drives','Contact and solver'],[['Default','realistic-v13','physical · float64 PGS'],['physical','Off','physical · float64 PGS'],['physical-v0','Off','physical-v0 · float32 TGS']])+
 `<p>The first two configurations use four substeps and 16 sweeps on this task. The third changes both contact settings and solver. Check <a href="api.html#leapsim.hub.physics_report.describe_physics">describe_physics</a> before attributing a result to the drive. A profile cannot establish object friction, compliance or observed hardware motion.</p>`+
 `<h3>From demonstrations to a policy</h3><p>Run a push on the GPU, record expert actions and reload a learned policy. The drawer project compares two reward signals on matching starts.</p>${projectDoors()}<h3>Other CUDA examples</h3><p>These commands follow the source interfaces. They have no measured results in this guide. Check the device and data requirements before running them.</p>`+
 runs.slice(2).map((r,i)=>details(r.title,lab(r,i+2))).join('')+
 `<h3>From geometry to policy learning</h3>`+
 table(['Task','Check','Scope'],robots.related.map(r=>[`<a href="${esc(r.href)}">${esc(r.action)}</a>`,esc(r.check),esc(r.scope)]))+
 `<div class="action-links"><a href="#agents/scene-goal">Scene and goal audit ↗</a><a href="#held-control">Action gradients ↗</a><a href="#policy-update">One policy update ↗</a><a href="static/docs/robotics.json">Robot commands in JSON ↗</a></div>`+links(row.apis);
}
function help(){
 return header('Reference','Diagnostics','When an example fails','Check the interpreter, package and input in that order. Use the smallest example that reproduces the issue.')+
 sample('Terminal','python --version\npython -m pip check\npython -c "import leapsim, leapcore; print(leapsim.__file__, leapcore.__file__)"')+
 table(['Symptom','What to check'],[
 ['<code>ModuleNotFoundError</code>','From the repository root, install with the same Python interpreter that runs the example. See <a href="#setup">installation</a>.'],
 ['Missing <code>lap</code>','Install the separate <code>./leapharness/leap[g4]</code> package for the pose tutorial.'],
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
 const p=workbook.projects.find(x=>x.id===id);
 doc.innerHTML=(p?projectPage(p,header):r?tutorial(r):({start,setup,science:()=>science(header,sub),kernelir:()=>kernelir(header),'gripper-gaps':()=>gripperGaps(header),'state-checks':()=>stateChecks(header),'law-studies':()=>lawStudies(header),benchmarks:()=>reportPage(header,sub),checks:()=>benchmarks(header,subjects),subjects:()=>directory(sub),agents:()=>agents(sub),robotics,'own-task':()=>ownTask(header),resolution:()=>resolution(header),motion:()=>motion(header),tabletop:()=>tabletop(header),coverage:()=>coverage(header,sub),help})[id]())+pager;
 if(['start','law-studies','shared-heat','checks'].includes(id)){
   doc.querySelector(':scope > .intro').after(equationNote);
 }
 document.title=pages[pos][1]+' · LeanSim user guide';
 if(id==='checks')wireBenchmarks(subjects);
 if(id==='benchmarks')wireReports(sub);
 if(id==='kernelir')wireKernelir();
 if(id==='science')wireScience();
 if(id==='law-studies')wireLawStudies();
 if(id==='gripper-gaps')wireGaps();
 pick.value=id;
 for(const a of nav.querySelectorAll('a[href^="#"]')){
    if(a.hash==='#'+id)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current');
 }
 if(id==='start'){
  $('tick').oninput=draw;plot=new ResizeObserver(draw);plot.observe($('figure'));draw();
 }
 if(p){wireProject(p);projectJump(p)}
 if(id==='agents')wireTasks(sub);
 if(id==='coverage')wireCoverage(sub);
 if(id==='subjects'){
   $('division').onchange=()=>location.hash='subjects/'+subjects.find(s=>s.division===$('division').value).id;
   $('subject').onchange=()=>location.hash='subjects/'+$('subject').value;
 }
 if(move){
    if(id==='agents'&&previousFocus?.startsWith('pick-')){
      if(matchMedia('(max-width:755px)').matches){$('case-title').focus({preventScroll:true});$('task-notes').scrollIntoView({block:'start'})}
      else $('pick-'+sub)?.focus({preventScroll:true});
    }
    else if(['subject','division'].includes(previousFocus)&&$(previousFocus))$(previousFocus).focus({preventScroll:true});
    else{window.scrollTo({top:0,behavior:'instant'});if(previousFocus!=='choose-topic')doc.focus({preventScroll:true})}
 }
 if(p && sub){
   const i=p.sections.slice(1).findIndex(s=>s.slug===sub);
   const h=sub==='agent'?$('part-agent'):i>=0?$('part-'+i):null;
   if(h)requestAnimationFrame(()=>{
      if(!h.isConnected)return;
      h.focus({preventScroll:true});
      h.scrollIntoView({block:'start',behavior:'instant'});
   });
 }
}
if(recipes) {
 let counter=0;
 nav.innerHTML=groups.map(([title,items],i)=>`${i===0?'':'<h3>'+esc(title)+'</h3>'}${items.map(x=>{const r=typeof x==='string',id=r?x:x[0],label=r?groupNames[x]:x[1];return `<a href="#${id}">${r?'<span class="rank">'+String(++counter).padStart(2,'0')+'</span>':''}${esc(label)}</a>`}).join('')}`).join('');
 pick.innerHTML=pages.map(([id,l])=>`<option value="${id}">${esc(l)}</option>`).join('');
 nav.querySelector('a[href="#law-studies"]').after(...equations);
 const chapters=document.createElement('optgroup');
 chapters.label='Equation guide';
 for(const a of equations)chapters.append(new Option(a.firstChild.textContent,a.getAttribute('href')));
 pick.querySelector('option[value="law-studies"]').after(chapters);
 pick.onchange=()=>{
   const chapter=equations.find(a=>a.getAttribute('href')===pick.value);
   if(!chapter){location.hash=pick.value;return}
   // Keep the current tutorial selected when returning through browser history.
   pick.value=nav.querySelector('a[aria-current="page"]').hash.slice(1);
   location.assign(chapter.href);
 };
 window.addEventListener('hashchange',()=>show(true));
 document.addEventListener('keydown',e=>{if(e.key==='/'&&!e.altKey&&!e.metaKey&&!e.ctrlKey&&!e.target.closest('input,textarea,select')){e.preventDefault();location.href='api.html?find=1'}});
 show();
}
