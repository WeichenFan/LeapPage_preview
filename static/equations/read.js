import {heater} from "./step.js";

const $=s=>document.querySelector(s);
const el=(tag,txt,cls)=>{
  const e=document.createElement(tag);
  if(txt!==undefined) e.textContent=txt;
  if(cls) e.className=cls;
  return e;
};
const base="static/equations/";
const notes={
  "bolted_wrist_junker_loosening": "The screw loses clamping force only if it is moving sideways and its initial bending force exceeds the friction limit. Axial stiffness enters the energy check but does not change the loss in this step.",
  "caster_wheel_shimmy_align": "With the sideways pull in the first example, the caster aligns around 0.2792 rad, where the turning forces balance. The 0.2 rad angle applies when the pull is straight ahead.",
  "drawer_offcenter_wedging_jam": "The jam test uses how far the hand leads or trails the drawer at the start of the step. The wrist force uses the difference after both move.",
  "heave_buoy": "In still water without outside support, a buoy heavier than the water its whole hull displaces sinks. At equal weights, any fully submerged depth balances the weight.",
  "joint_dwell_stiction_breakaway": "The first example uses a 1 s ageing time, 1 mm of slip to renew contact and 3.8 N·m of torque. At 1 mm/s the contact age stays at 1 s.",
  "piezo_stack": "The current changes the charge first. The reported force uses that charge before the tip moves, while the reported voltage uses the tip’s new position.",
  "swollen_bushing_interference_drag": "The friction reading has the same sign as the rod’s updated velocity. The force this friction exerts on the rod has the opposite sign, with viscous drag counted separately.",
  "wood_screw_pullout": "The resistance and warning use the length embedded at the start of the step and the speed at the end. The model leaves at least 2 mm of the fastener in the wood.",
  "zipper_slider_closure": "The horizontal example needs a 2.365 N pull to maintain 9.5 mm/s. This balances 2.175 N at the slider opening and 0.190 N of drag.",
  "tyre_relaxation": "The slip warning turns on at about 96.4% of peak traction in either direction. Equality counts and the warning stays on if traction later falls.",
  "bistable_snap_latch": "The hook helps insertion only when the travel halfway through the step is between one and two times the distance to the crest. Beyond twice that distance the hook pushes back again.",
  "buck_converter_lc": "In the lossless example the continuous circuit keeps its stored energy. The first 10 µs step takes the computed energy from 288 mJ to about 287.9712 mJ.",
  "dusty_fingertip_grip_loss": "With a 415 N clamp, the model gives a grip limit of 173.47 N at 80% dust coverage. The 136.95 N value assumes complete coverage.",
  "foam_plateau_drainage": "The quarter time estimates when a continuously draining foam would lose 25% of its initial liquid under fixed conditions. The first example advances 30.46 s in one step and drains about 25.15%.",
  "granular_food_scooping": "The first example accelerates the scoop from 0.08 to about 0.1043 m/s. Its cutting force is 3.9631 N, and grain drag raises the total resistance to 4.7974 N.",
  "hepa_filter_clogging": "The first example uses an effective diameter of 11 µm to model air resistance. The quoted microscope measurement of 6.57 ± 3.92 µm has an upper endpoint of 10.49 µm.",
  "plunger_pump_reflux": "The delivery valve opens only if chamber pressure starts above rail pressure. At equality it stays closed for that step even if pressure rises, and fluid can still leave through the bypass.",
  "thermal_spring": "The step requires at least 20% of the reference stiffness. It rejects 700 K with a softening coefficient of 0.005 per kelvin even though each input falls within its individual range.",
  "timing_belt_creep_stretch": "The first example starts with 215 N of pretension and 0.2 mm of accumulated creep. The slack side carries about 206.123 N after the step.",
  "wet_microhex_pad_friction": "The film moves toward the thickness set by humidity. It thins above that level and thickens below it.",
  "carpet_pile_wheel_drag": "The user supplies the target carpet depth. In the first example, rolling resistance is about 23.1754 N and the speed rises slightly from 1 to 1.00000894 m/s.",
  "erlang_delay_line": "At one mean delay, the eight terms in the continuous solution sum to 47259/35. This gives about 1.09408 V for the first example, which the discrete calculation approximates.",
  "gripper_pad_glazing_ageing": "The 60% check applies to elastic compression after subtracting permanent deformation. To stay within the stated limit on total jaw closure, check that closure separately against the original pad thickness.",
  "screw_cap_torque_uncap": "The reported thread and gasket torque uses the initial clamping force for friction and the updated gasket compression for thread motion. The example models a turning cap and gives no measured torque threshold for starting it.",
  "spalled_bearing_defect_drag": "The warning records whether the total drag limit has reached 0.15 N·m. A high radial load can trigger it even with an undamaged bearing at rest and zero friction torque.",
  "thermoelectric_cooler": "A valid step need not lead to a steady temperature. With zero current and no heat loss to the surroundings, a 10 W load adds 10 J of stored energy per second."
};
const files={model:"contract.json",kernelir:"kernelir.json",gpu:"kernel.cu",lean:"Step.lean"};
const panel=$("#law-panel"), tabs=[...document.querySelectorAll("#views button")];
const select=$("#domain"), find=$("#filter"), list=$("#matches"), browse=$("#open-list");
const media=matchMedia("(max-width: 850px)");
let catalog=[], active="", current="", loaded=0, currentData=null, urlTimer;
const path=(id,view)=>"#"+id+(view==="model"?"":"/"+view);
const pretty=s=>s.replaceAll("_"," ");
const num=n=>n.toLocaleString("en-US");
const slug=s=>s.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g,"").replace(/[_-]/g," ");
const p=(s,cls)=>el("p",s,cls), code=s=>el("code",s);
function block(s,label){
  const pre=el("pre"); pre.append(code(s)); pre.tabIndex=0; pre.setAttribute("aria-label",label);return pre;
}
function disclosure(label,...nodes){
  const d=el("details"); d.append(el("summary",label), ...nodes);return d;
}
function table(rows,headers=null){
  const wrap=el("div",undefined,"eq-table"),t=el("table");
  if(headers){
    const tr=t.createTHead().insertRow();
    for(const title of headers){const c=el("th",title);c.scope="col";tr.append(c)}
  }
  const body=t.createTBody();
  for(const row of rows){
    const tr=body.insertRow();
    row.forEach((v,i)=>{
      const cell=el(i?"td":"th");if(!i)cell.scope="row";
      cell.append(v instanceof Node?v:String(v??"—"));tr.append(cell);
    });
  }
  wrap.append(t);return wrap;
}
function facts(items){
  const out=el("div",undefined,"eq-facts");
  for(const [n,k] of items){const g=el("div");g.append(el("b",n),el("span",k));out.append(g)}
  return out;
}
function limit(label,text){
  const d=el("div",undefined,"eq-limit"); d.append(el("b",label+" "),text);return d;
}
function note(s){
  const d=p("");
  for(const token of s.split(/(https?:\/\/[^\s<>"']+)/g)){
    if(!/^https?:\/\//.test(token)){d.append(token);continue}
    const href=token.replace(/[.,;)]+$/,"");
    try{
      const u=new URL(href); const a=el("a",u.host.replace(/^www\./,"")+" ↗");
      a.href=u.href;a.rel="noopener";d.append(a,token.slice(href.length));
    }catch{d.append(token)}
  }
  return d;
}
function entries(x){return Object.entries(x||{})}
function equations(c){
  const r=[];
  for(const [k,v] of entries(c.const))r.push([code(k),code(String(v[1]))]);
  for(const [k,v] of entries(c.fun))r.push([code(k),code(v[1])]);
  for(const [k,,expression] of c.let||[])r.push([code(k),code(expression)]);
  for(const [k,v] of entries(c.rate))r.push([code("d("+k+")/dt"),code(v)]);
  for(const [k,v] of entries(c.next))r.push([code("next."+k),code(v)]);
  for(const [k,v] of entries(c.observe))r.push([code(k),code(v)]);
  for(const [k,v] of entries(c.event))r.push([code(k),code(v[0])]);
  for(const [k,,v] of c.measure||[])r.push([code(k),code(v)]);
  return r;
}
function model(x,c){
  if(active==="ohmic_heater"){
    panel.append(p("Reverse the current and the voltage drop reverses too. The work is the same in either direction. At zero current it falls to zero.","lead"));
    const v=el("div");panel.append(v);heater(v);
  }else{
    const a=notes[x.id]||x.explanation||c.about.split(/(?:Source:|References?:|https?:\/\/)/)[0].trim();
    panel.append(p(a||c.title,"lead"));
    if(x.check)panel.append(limit("Try this.",x.check));
  }
  if(active==="flyby")panel.append(limit("Scope.","This step maps incoming velocities to outgoing velocities. The Voyager scene uses acceleration along a trajectory."));
  const expr=equations(c);
  panel.append(el("h3","Equations"));
  if(expr.length)panel.append(table(expr,["Quantity","Expression"]));
  else panel.append(p("The step uses an indexed model. Expand the complete specification below for its terms and indices."));
  if(c.rate)panel.append(p("Rates describe change per unit time. Open KernelIR for the discrete update."));
  const r=x.slots.map(v=>[code(v.name),v.unit,v.meaning||pretty(v.role),(v.lower===null&&v.upper===null)?"—":[v.lower??"−∞",v.upper??"∞"].join(" to ")]);
  panel.append(disclosure("Inputs, outputs and units",table(r,["Name","Unit","Meaning","Limits"])));
  const scope=disclosure("Assumptions and limits");
  if(x.id==="caster_wheel_shimmy_align"){
    scope.append(p("The towing force acts along +x. The sideways force acts along +y. The equilibrium angle is τ₀ / K, where τ₀ = l Fᵧ + d Fₓ and K = l Fₓ − d Fᵧ. The next angle is compared to this value, including equality at the tolerance."));
  } else if(c.frame)scope.append(note(c.frame));
  for(const v of c.limits||[])scope.append(note(v));
  if(c.require?.length)scope.append(table(c.require.map(([n,v])=>[n,code(v)]),["Requirement","Test"]));
  panel.append(scope);
  const ex=c.cases?.find(v=>v.kind==="closed_form")||c.cases?.[0];
  if(ex){
    const d=disclosure("A reference case",p("Read the input, expected result and tolerance recorded with the contract. This is a reference calculation, separate from a device run."),block(JSON.stringify(notes[x.id]?Object.fromEntries(entries(ex).filter(([k])=>k!=="source")):ex,null,2),"Reference case"));
    panel.append(d);
  }
  panel.append(disclosure("Original description and specification",notes[x.id]?p("This is the archived text. For the interpretation of this step and its numerical settings, use the model note above."):note(c.about),block(currentData,"Physical contract")));
}
function program(x,g){
  panel.append(p("The step names each output and states when it is valid. KernelIR stores the operations in a graph. An operation can supply several later calculations.","lead"));
  panel.append(facts([[g.nodes.length,"KernelIR nodes"],[g.lowered.nodes.length,"Lowered operations"],[g.outputs.length,"State slots"]]));
  panel.append(el("h3","Step program"),block(g.step,"Registered step program"));
  const inputs=x.slots.filter(v=>v.role==="param"||v.role==="action");
  const state=x.slots.filter(v=>v.role!=="param"&&v.role!=="action");
  const id=n=>"%"+n;
  const expr=g.nodes.map(n=>{
    const arg=n.op==="var"?state[n.value]?.name:n.op==="inp"?inputs[n.value]?.name:n.value;
    return id(n.id)+" = "+n.op+" "+(arg??n.args.map(id).join(", "));
  });
  const outputs=g.outputs.map((k,i)=>"next."+state[i].name+" = "+id(k));
  panel.append(el("h3","KernelIR graph"),p("Each % number is a node ID. An input or state slot supplies a value. Every other node reads earlier values. Only reachable nodes are listed, so IDs can skip numbers."),block(expr.join("\n")+"\n\n"+outputs.join("\n"),"KernelIR expression graph"));
  const l=g.lowered, words=x.slots.map((v,i)=>id(i)+" = "+v.name);
  l.nodes.forEach(([k,op,...args],i)=>{
    const text=k==="lit"?args[0]+"/"+args[1]+"  ["+op+"]":k==="ite"?"if "+id(args[0])+" "+op+" "+id(args[1])+" then "+id(args[2])+" else "+id(args[3]):op+" "+args.map(id).join(", ");
    words.push(id(l.base+i)+" = "+text);
  });
  l.outputs.forEach((k,i)=>words.push("next."+state[i].name+" = "+id(k)));
  l.guards.forEach(([op,a,b])=>words.push("guard "+id(a)+" "+op+" "+id(b)));
  panel.append(disclosure("Primitive operations shared by both backends",p("Lowering rewrites the expressions in a smaller instruction set and renumbers the values. State and input slots come first. A constant carries an exact fraction and its binary64 bit pattern."),block(words.join("\n"),"Lowered graph")));
}
function gpu(x,s){
  const m=x.evidence.measurement;
  panel.append(p("LeapCore emits CUDA C++ with inline PTX. Each thread advances one world. The downloadable file is the compiler input generated from this law’s primitive graph.","lead"));
  if(m){
    panel.append(facts([[num(m.points),"Recorded inputs"],[[m.steps].flat().join(" and "),"Steps per run"],[num(m.different),"Differing rows"]]));
    panel.append(limit("Recorded test.",m.gpu+". The comparison covers the sampled rows and run lengths. It gives no error bound at other inputs."));
  }
  panel.append(el("h3","GPU source"),block(s,"CUDA C++ and inline PTX"),
               disclosure("From CUDA to the device",p("The CUDA compiler produces PTX, a virtual instruction set. For supported operations, the instruction check compares the PTX computation with the primitive graph under common operation semantics. The driver then translates the PTX for a particular device."),p("This source matches the registration. The measurement above comes from the archived test of the stored module. Opening this tab performs no compilation or GPU execution.")));
}
function lean(x,s){
  const check=el("a","Download the KernelIR correspondence proof ↗","sl-proof");
  check.href="static/solvers/laws/"+x.id+".lean";
  check.download=x.id+"-refinement.lean";
  const support=el("a","shared Lean theorem");
  support.href="static/solvers/KernelIRRefinement.lean";
  const text=p("A separate proof checks that the expanded KernelIR expressions, outputs and range tests map to this graph. It imports the ");
  text.append(support,".");
  panel.append(el("h3","From KernelIR to the graph"),text,check,el("h3","From the graph to the law"));
  const statement="theorem verdict : "+x.goal+" := judged";
  panel.append(p("Over the real numbers, the graph must compute the declared outputs on every valid step. On a refused step it must preserve the old values and set the invalid flag.","lead"),block(statement,"Statement of the step theorem"));
  const n=x.states;
  panel.append(p("The three numbers specify "+n+" state slots, "+(x.slots.length-n)+" inputs and the invalid flag at index "+(n-1)+". Indexing starts at zero."));
  panel.append(el("h3","What the proof covers"),table([
      ["Structure","The graph is well formed and has the stated numbers of inputs and state slots."],
      ["Valid step","Each real output equals the next value specified in the contract."],
      ["Refusal","The invalid flag becomes 1. The other state slots keep their previous values."],
      ["Definedness","The selected output expressions are defined under the formal operation rules."]]));
  panel.append(limit("Scope.","The theorem concerns this written update. It does not establish physical accuracy, floating-point error or the scientific interpretation of a variable."));
  panel.append(el("h3","Lean source"),p("This file contains the graph, the contract definitions and the proof of their agreement. It imports LeapLib.Compiler.LawJudge from the LeanSim checkout."),block(s,"Lean statement and proof"),p("Recorded dependencies include "+x.evidence.axioms.join(", ")+"."));
}
function attached(x,v,href){
  const evidence=disclosure("Source and verification record",
    p("The four files come from one registered entry. Regenerated graph, GPU source and proof text were checked against its stored fingerprints. This page reads that record. It does not run Lean or the GPU."));
  const names={registration:"Entry",contract:"Contract",program:"Step",graph:"Primitive graph",cuda:"CUDA source",ptx:"PTX module",statement:"Lean statement",lean:"Lean proof"};
  evidence.append(block(Object.entries(names).map(([k,t])=>t+"\n"+x.evidence[k]).join("\n\n"),"SHA-256 fingerprints"));
  const source=el("a","Source on GitHub ↗");
  source.href="https://github.com/WeichenFan/LeanSim/tree/"+x.revision+"/leapsim/agentic/laws/"+x.id;
  evidence.append(source);
  const foot=el("div",undefined,"eq-file");
  const link=el("a","Download "+files[v],"law-link");
  link.href=href;link.download=files[v];
  foot.append(link,el("span","LeapCore · "+x.id,"eq-stamp"));
  panel.append(evidence,foot);
}
function matches(){
  const q=slug(find.value.trim()), chosen=select.value;
  const filtered=catalog.filter(x=>(!chosen||x.group===chosen)&&(!q||slug([x.title,x.id,x.group,x.full,...x.slots.map(v=>v.name+" "+v.unit+" "+v.meaning)].join(" ")).includes(q)));
  list.replaceChildren();
  for(const x of filtered){
    const a=el("a");a.href="#"+x.id;
    a.append(el("span",String(x.i).padStart(2,"0")),x.title);a.title=x.full;
    if(active===x.id)a.setAttribute("aria-current","true");list.append(a);
  }
  if(!filtered.length)list.append(p("No matching law. Try a different name or clear the subject filter."));
  const n=filtered.length;$("#match-count").textContent=n+(n===1?" law":" laws");
  browse.firstChild.nodeValue=(q||chosen?"Matching laws":"Browse all laws")+" ";
}
function expand(on){browse.setAttribute("aria-expanded",String(on))}
function reveal(){
  const a=list.querySelector("[aria-current]");
  if(!a||!list.clientHeight)return;
  const r=a.getBoundingClientRect(),b=list.getBoundingClientRect();
  if(r.bottom>b.bottom||r.top<b.top)list.scrollTop+=r.top-b.top-list.clientHeight*.38;
}
function failure(title,text){
  const b=el("button","Reload page");b.type="button";b.onclick=()=>location.reload();
  panel.replaceChildren(el("h3",title),p(text),b);panel.setAttribute("aria-busy","false");
}
async function loadText(url){
  const r=await fetch(url);
  if(!r.ok)throw new Error("Unavailable file");
  return r.text();
}
async function read(){
  const [id,view]=location.hash.slice(1).split("/");
  if(id==="verification"&&active){$("#verification").scrollIntoView();return}
  const x=catalog.find(l=>l.id===id)||catalog[0];
  const v=Object.hasOwn(files,view)?view:"model";
  const token=++loaded;
  active=x.id;current=v;
  document.body.removeAttribute("data-law");
  $("#law-name").textContent=x.title;
  document.title=x.title+" · Equations · LeanSim";
  $("#domain-id").textContent=x.group+"   /   "+String(x.i).padStart(2,"0")+" of "+catalog.length;
  $("#question").textContent=x.question||x.full;
  for(const btn of tabs){
    const on=btn.dataset.view===v;btn.setAttribute("aria-selected",String(on));btn.tabIndex=on?0:-1;
    if(on)panel.setAttribute("aria-labelledby",btn.id);
  }
  const caution=$("#alert"),hist=x.evidence.coverage;
  const scope=hist==="historical_mismatch"?"The real-step proof is available. A historical GPU library fingerprint differs under the current check. Full replay is unresolved.":hist==="archived_normalized_only"?"Only the normalized historical library record is available. The original compilation environment cannot be reconstructed from this record alone.":"";
  const warning=active==="capstan_belt_drive"?"Seven boundary cases disagree about step validity. Automatic reuse is blocked. ":"";
  caution.textContent=warning+scope;caution.hidden=!caution.textContent;
  for(const [k,i] of [["prev",-1],["next",1]]){
    const other=catalog[(x.i-1+i+catalog.length)%catalog.length],a=$("#"+k);
    a.href=path(other.id,v);a.textContent=i<0?"← "+other.title:other.title+" →";
  }
  for(const a of list.querySelectorAll("a")){
    if(a.hash==="#"+active)a.setAttribute("aria-current","true");else a.removeAttribute("aria-current");
  }
  reveal();
  panel.setAttribute("aria-busy","true");panel.replaceChildren(p("Loading "+x.title+"…"));
  const url=base+"laws/"+x.id+"/"+files[v];
  try{
    const data=await loadText(url);
    if(token!==loaded)return;
    currentData=data;
    panel.replaceChildren();
    const value=(v==="model"||v==="kernelir")?JSON.parse(data):data;
    ({model,kernelir:program,gpu,lean})[v](x,value);
    attached(x,v,url);panel.setAttribute("aria-busy","false");
    document.body.dataset.law=active;
    if(id==="verification")$("#verification").scrollIntoView();
  }catch(err){
    if(token===loaded)failure("This view could not load","Check your connection and reload to fetch the selected source.");
    console.error(err);
  }
}
function go(hash){
  if(location.hash===hash)read();else location.hash=hash;
}
for(const [i,b] of tabs.entries()){
  b.onclick=()=>go(path(active,b.dataset.view));
  b.onkeydown=e=>{
    const j=({ArrowRight:(i+1)%4,ArrowLeft:(i+3)%4,Home:0,End:3})[e.key];
    if(j===undefined)return;e.preventDefault();tabs[j].focus();tabs[j].click();
  };
}
function moved(e){
  const a=e.target.closest("a");if(!a||e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
  e.preventDefault();expand(false);go(a.hash);
  if(media.matches||e.currentTarget!==list)$("#reading").scrollIntoView();
}
list.addEventListener("click",moved);$(".eq-route").addEventListener("click",moved);
find.oninput=select.onchange=()=>{matches();list.scrollTop=0;expand(true)};
find.onkeydown=e=>{
  if(e.key==="Escape"){find.value="";matches();expand(false)}
  if(e.key==="Enter"||e.key==="ArrowDown"){e.preventDefault();expand(true);const a=list.querySelector("a");if(a)e.key==="Enter"?a.click():a.focus()}
};
browse.onclick=()=>{expand(browse.getAttribute("aria-expanded")!=="true");reveal()};
$("#permalink").onclick=async function(){
  try{
    await navigator.clipboard.writeText(location.href.split("#")[0]+path(active,current));
    this.textContent="Link copied";clearTimeout(urlTimer);urlTimer=setTimeout(()=>this.textContent="Copy link",1600);
  }catch{location.hash=path(active,current);this.textContent="Link in address bar"}
};
async function start(){
  try{
    const data=JSON.parse(await loadText(base+"overview.json"));
    catalog=data.laws.map((x,i)=>({...x,i:i+1,revision:data.revision}));
    for(const group of new Set(catalog.map(x=>x.group)))select.add(new Option(group,group));
    matches();addEventListener("hashchange",read);await read();
  }catch(err){failure("The catalog could not load","Try reloading the manual.");console.error(err)}
}
start();
