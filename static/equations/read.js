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
let currentStatement="";
const path=(id,view)=>"#"+id+(id===active&&currentStatement?"/"+view+"/"+currentStatement:view==="model"?"":"/"+view);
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
const topic=$("#topic"), kinds=[...document.querySelectorAll("#kinds button")];
const categories={law:"Laws",operator:"Solvers",method:"Solvers",theory:"Research",report:"Research"};
const scopeNames={reference:"Source only",step:"Complete step",component:"Component",iteration:"Iteration"};
const label=x=>x.kind==="operator"?scopeNames[x.item.scope]:({method:"Worked example",law:"Law",theory:"Research",report:"Model report"})[x.kind];
let subset=[], category="", studies;
const plain=s=>slug(String(s||"")).replace(/[.\s/·]+/g," ").trim();
function topics(){
  const old=topic.value,groups=new Map();
  for(const x of catalog){
    if(select.value&&x.group!==select.value)continue;
    if(category&&categories[x.kind]!==category)continue;
    if(!groups.has(x.group))groups.set(x.group,new Set());
    groups.get(x.group).add(x.topic);
  }
  topic.replaceChildren(new Option("All subsubjects",""));
  for(const [g,names] of groups){
    const list=select.value?topic:el("optgroup");
    if(list!==topic){list.label=g;topic.append(list)}
    for(const name of names)list.append(new Option(name,g+"/"+name));
  }
  if([...topic.options].some(o=>o.value===old))topic.value=old;
}
function arrows(){
  const at=subset.findIndex(x=>x.id===active),n=subset.length;
  const row=$(".eq-route");row.hidden=!n||(n===1&&at===0);
  if(row.hidden)return;
  for(const [id,delta] of [["prev",-1],["next",1]]){
    const a=$("#"+id);
    const other=subset[at<0?(delta>0?0:n-1):(at+delta+n)%n];
    a.href=path(other.id,current||"model");
    a.textContent=delta<0?"← "+other.title:other.title+" →";
    a.hidden=at<0&&n===1&&delta<0;
  }
}
// Research records have their own statement identities and evidence.
async function theoryViews(x,v){
  const out=document.createDocumentFragment(), r=x.item;
  const key=x.id.slice("theory.".length), base="static/research/";
  const valid=s=>typeof s==="string"&&/^[a-zA-Z0-9_-]+$/.test(s);
  const text=s=>typeof s==="string"&&s.trim().length>0;
  const digest=s=>typeof s==="string"&&/^[a-f0-9]{64}$/i.test(s);
  const heading=s=>el("h3",s);
  const title=s=>s.replaceAll("_"," ").replace(/^./,c=>c.toUpperCase());
  const link=(name,href,download)=>{
    const a=el("a",name,download?"law-link":undefined);
    a.href=href;
    if(download)a.download=download;
    return a;
  };
  const requireRecord=ok=>{if(!ok)throw Error("Incomplete research record")};
  requireRecord(x.kind==="theory"&&valid(key)&&x.id==="theory."+key&&
    ["model","kernelir","gpu","lean"].includes(v)&&Array.isArray(r.references)&&
    Object.hasOwn(r.statements,r.primary));
  const selectedId=Object.hasOwn(r.statements,x.statement)?x.statement:r.primary;
  const ids=Object.keys(r.statements), route="theory.html#"+key;
  const record=t=>route+"/"+t;
  for(const t of ids){
    const s=r.statements[t];
    requireRecord(valid(t)&&text(s.declaration)&&text(s.statement)&&Array.isArray(s.references)&&
      s.references.every(i=>Number.isInteger(i)&&i>=0&&i<r.references.length));
  }
  const hasFiles=r.sources===key&&valid(r.sources);
  const subject=valid(r.subject)&&key==="subject_"+r.subject;
  const stamp=subject?"Subject experiment":"Research model";

  function sources(s){
    const d=document.createDocumentFragment();
    const direct=new Set(s.references);
    if(!r.references.length)return p("No reference is listed for this model.");
    const list=items=>{
      const ol=el("ol");
      for(const ref of items){
        const row=el("li");
        let citation=el("strong",ref.title);
        try{
          const u=new URL(ref.url);
          if(u.protocol==="https:"||u.protocol==="http:"){
            citation=link(ref.title+" ↗",u.href);
            citation.target="_blank";citation.rel="noopener noreferrer";
          }
        }catch{ /* Keep the citation as text when the record has no usable URL. */ }
        row.append(citation);
        if(ref.place)row.append(p(ref.place,"eq-stamp"));
        if(ref.equation&&ref.equation!=="Context only"){
          const eq=p("","eq-stamp");eq.append(code(ref.equation));row.append(eq);
        }
        if(ref.scope)row.append(p(ref.scope));
        ol.append(row);
      }
      return ol;
    };
    if(direct.size){
      const items=[...direct].map(i=>r.references[i]);
      d.append(disclosure("Sources for this statement ("+items.length+")",list(items)));
    }else{
      d.append(p("The record assigns no source directly to this statement. The references give background for the model."));
    }
    const other=r.references.filter((_,i)=>!direct.has(i));
    if(other.length)d.append(disclosure("Background references ("+other.length+")",list(other)));
    return d;
  }

  function evidence(s){
    const ids=[
      ["Statement",s.statementHash],["Theorem",s.proofHash],["Definitions",r.module],
      ["Proof module",r.proof],["Challenge export",r.comparison],["Solution export",r.solution],
      ["Equation sheet",r.sheet],["Model specification",r.contract]
    ].filter(([,h])=>digest(h));
    const d=disclosure("Verification record",
      p("The check concerns the declaration and hypotheses as written. Experimental accuracy and numerical implementation require separate evidence."));
    const rows=[];
    if(Array.isArray(r.checkers)&&r.checkers.length)rows.push(["Recorded checkers",r.checkers.join(", ")]);
    if(Array.isArray(s.axioms))rows.push(["Axioms used",s.axioms.join(", ")||"None"]);
    if(rows.length)d.append(table(rows));
    if(ids.length)d.append(block(ids.map(([k,h])=>k+"\n"+h).join("\n\n"),"Recorded SHA-256 fingerprints"));
    if(!hasFiles)d.append(p("This archive includes the statement and its record. It lists no separate Lean source download for this entry."));
    return d;
  }

  function formula(s){
    const eq=s.equation||r.equation;
    const rows=[];
    if(eq)rows.push([s.equation?"Relation":"Model equation",code(eq)]);
    if(s.assumptions||r.assumptions)rows.push(["Assumptions",s.assumptions||r.assumptions]);
    if(s.units)rows.push(["Units",s.units]);
    return table(rows);
  }

  function statement(t){
    const s=r.statements[t], d=document.createDocumentFragment();
    const lines=[];
    for(const [label,pair] of [["Statement",s.lines],["Proof",s.proofLines]]){
      if(Array.isArray(pair)&&pair.length===2&&pair.every(Number.isSafeInteger))
        lines.push(label+" lines "+pair.join("–"));
    }
    d.append(p(s.declaration,"eq-stamp"),block(s.statement,"Exact Lean statement for "+title(t)));
    if(lines.length)d.append(p(lines.join("   ·   "),"eq-stamp"));
    d.append(link("Open this statement in the research record ↗",record(t)));
    return d;
  }

  const selected=el("div");
  function render(t){
    const s=r.statements[t], d=document.createDocumentFragment();
    const claim=s.claim||r.question, scope=s.limit||r.scope;
    const reasoning=s.derivation||r.derivation;
    if(claim&&claim!==x.question&&claim!==x.full)d.append(p(claim,"lead"));
    if(v==="model"){
      d.append(heading(s.equation?"Relation and assumptions":"Model and assumptions"),formula(s));
      if(scope)d.append(limit("Scope.",scope));
      if(reasoning)d.append(p(reasoning));
      if(s.challenge)d.append(disclosure("A boundary case",p(s.challenge)));
      d.append(disclosure("Exact Lean statement",statement(t)),sources(s));
    }else{
      d.append(heading("Exact Lean statement"),statement(t));
      if(scope)d.append(limit("Scope.",scope));
      if(reasoning)d.append(p(reasoning));
      d.append(disclosure("Equation and assumptions",formula(s)),sources(s));
    }
    d.append(evidence(s));
    selected.replaceChildren(d);
  }

  if(v==="kernelir"||v==="gpu"){
    out.append(p(v==="kernelir"?"This research record has no linked KernelIR program or correspondence proof.":
      "This research record has no linked GPU kernel or device comparison.","lead"),
      limit("Evidence.","The Lean statements concern the research model. A separate law or solver with the same name can use different equations, assumptions and numerical steps."));
    const jump=p("");
    jump.append(link("Read the model",path(x.id,"model")),"   ·   ",link("Inspect the Lean statements",path(x.id,"lean")));
    out.append(jump);
  }else{
    if(ids.length>1){
      const label=el("label",undefined,"eq-picker-line"), pick=el("select");
      label.append(el("span","Statement"),pick);
      pick.style.cssText="min-width:0;max-width:100%;flex:1;border:1px solid var(--rule);border-radius:5px;padding:9px;background:var(--page);color:var(--ink);font:inherit;font-size:16px";
      ids.forEach((t,i)=>{
        const opt=el("option",(i+1)+" / "+ids.length+"   ·   "+title(t));
        opt.value=t;pick.append(opt);
      });
      pick.value=selectedId;
      pick.addEventListener("change",()=>{
        currentStatement=pick.value===r.primary?"":pick.value;
        history.replaceState(null,"",path(x.id,v));
        $("#permalink").textContent="Copy link";
        render(pick.value);
      });
      out.append(label);
    }
    render(selectedId);
    out.append(selected);
  }

  if(ids.length>1)out.append(disclosure("All "+ids.length+" statement links",
    table(ids.map((t,i)=>[String(i+1),link(title(t)+" ↗",record(t))]),["No.","Research record"])));
  else if(v==="gpu"||v==="kernelir")out.append(link("Read the exact statement ↗",record(r.primary)));
  const more=p("");
  more.append(link("Open the full research model ↗",route));
  if(subject)more.append("   ·   ",link("Subject experiment ↗","./#subject/"+r.subject));
  const foot=el("div",undefined,"eq-file");
  if(hasFiles){
    for(const [part,caption] of [["statements","Definitions"],["proofs","Proofs"]]){
      const name=r.sources+"-"+part+".lean";
      foot.append(link(caption,base+name,name));
    }
  }
  if(subject)foot.append(link("Subject records",base+"subject-proofs.json","subject-proofs.json"));
  foot.append(link("All statements",base+"theory.json","theory.json"),el("span",stamp+" · "+key,"eq-stamp"));
  out.append(more,foot);
  return out;
}

// Build the selected view off screen. The reader commits only the latest request.
function exchangeDemo(key){
  const wrap=el("section",undefined,"exchange-demo");
  wrap.setAttribute("aria-labelledby","exchange-question");
  const question=el("h3","Is the first cell at least 380 K after one step?");
  question.id="exchange-question";
  const label=el("label","Initial temperature of cell A");
  label.htmlFor="exchange-initial";
  const value=el("output");
  value.setAttribute("for",label.htmlFor);
  const input=el("input");
  input.id=label.htmlFor;input.type="range";
  input.min="380";input.max="420";input.step="1";input.value="400";
  const controls=el("div",undefined,"exchange-controls");
  controls.append(label,value,input);
  const clear=el("button","Reset to 400 K");clear.type="button";
  const list=el("div",undefined,"exchange-list");
  const rows=["Euler","Heun","Exact"].map(name=>{
    const row=el("div",undefined,"exchange-row");
    const scale=el("span",undefined,"exchange-scale");
    scale.setAttribute("aria-hidden","true");
    const dot=el("span");scale.append(dot);
    const number=el("span"),status=el("span");
    row.append(el("span",name),scale,number,status);
    if("exchange."+name.toLowerCase()===key)row.classList.add("selected");
    list.append(row);
    return {dot,number,status};
  });
  const summary=p("");summary.setAttribute("role","status");
  function redraw(){
    const initial=Number(input.value), gap=initial-300;
    input.setAttribute("aria-valuetext",initial+" kelvin");
    value.textContent=initial+" K";
    // The equal cells are insulated. One step uses hG/C = 1/4.
    const T=[initial-gap/4,initial-3*gap/16,300+gap*(1+Math.exp(-.5))/2];
    rows.forEach(({dot,number,status},i)=>{
      dot.style.left=(T[i]-350)/55*100+"%";
      number.textContent=T[i].toFixed(2)+" K";
      status.textContent=T[i]>=380?"Yes":"No";
    });
    const answers=T.map(t=>t>=380);
    summary.textContent=answers.every(x=>x===answers[2])?
      "Both give the correct yes or no answer. Their predicted temperatures still differ.":
      (answers[0]===answers[2]?"Euler":"Heun")+" gives the correct yes or no answer. Both methods conserve energy.";
    clear.disabled=initial===400;
  }
  input.addEventListener("input",redraw);
  clear.addEventListener("click",()=>{input.value="400";redraw();input.focus()});
  wrap.append(question,p("Compare cell A after 0.25 s. Cell B starts at 300 K. The vertical mark shows 380 K."),
    controls,list,summary,clear,p("The browser evaluates the formulas in this example. The GPU tests below use a separate, fixed set of inputs.","exchange-note"));
  redraw();
  return wrap;
}

async function methodViews(x,v){
  const out=document.createDocumentFragment();
  const r=x.item, worked=x.kind==="method", ref=!worked&&r.scope==="reference";
  const key=worked?r.id:r.key, source=worked?r.path:r.source;
  const scopes={step:"Complete step",component:"Component",iteration:"Single iteration",reference:"Source only"};
  const files={model:worked?"summary.json":"operators.json",kernelir:"kernelir.json",gpu:"kernel.cu",lean:"Step.lean"};
  const count=n=>Number.isSafeInteger(n)&&n>=0, text=s=>typeof s==="string"&&s.trim();
  function check(ok){if(!ok)throw Error("Incomplete or inconsistent solver record")}
  check(Object.hasOwn(files,v)&&text(key)&&(worked?/^(?:\w+|exchange\.(?:euler|heun))$/.test(key):
    x.kind==="operator"&&/^\w+\.\w+$/.test(key)&&Object.hasOwn(scopes,r.scope)));
  check(text(source)&&/^leapcore\/[a-zA-Z0-9_./]+$/.test(source)&&
        source.split("/").every(t=>t&&t!=="."&&t!==".."));
  const base="static/solvers/", dir=base+(worked?"":"operators/")+key+"/";
  const archive="solvers.html#"+(worked?key+(v==="model"?"":"/"+v):
    "operators/"+key+(ref||v==="model"?"":v==="kernelir"?"/ir":"/"+v));
  const index=base+(worked?"methods":"operators")+".json";
  const link=(s,url,download,cls)=>{
    const a=el("a",s,cls);a.href=url;
    if(download)a.download=download;
    return a;
  };
  const heading=s=>el("h3",s);
  const links=(...nodes)=>{
    const row=p("");
    nodes.forEach((n,i)=>{if(i)row.append("   ·   ");row.append(n)});
    return row;
  };
  const related=()=>link("Browse the source index ↗","solvers.html#source/"+source);
  const demo=()=>link(worked?"Open the worked example ↗":"Open the operator entry ↗",archive);
  const download=(name,title)=>link(title||"Download "+name,dir+name,key+"-"+name);
  const file=(title,url,name)=>{
    const foot=el("div",undefined,"eq-file");
    foot.append(link("Download "+title,url,name,"law-link"),el("span","LeapCore · "+key,"eq-stamp"));
    return foot;
  };
  const raw=async name=>{
    const s=await loadText(dir+name);
    check(text(s)&&!/^\s*</.test(s));
    return s;
  };
  const pinned=/^[a-f0-9]{40}$/i.test(x.revision);
  const sourceLinks=()=>pinned?links(related(),link("Source on GitHub ↗",
    "https://github.com/WeichenFan/LeanSim/blob/"+x.revision+"/"+source)):links(related());
  if(ref){
    const gap={
      model:"The index identifies the implementation. A separate model with named variables, equations and input limits is unavailable here.",
      kernelir:"There is no linked KernelIR program for this entry. The source index lists functions and their locations.",
      gpu:"There is no linked generated kernel or GPU comparison for this entry. The source alone cannot establish device behavior.",
      lean:"There is no linked proof for this entry. A reference to a test file does not establish a theorem."
    };
    out.append(p(gap[v],"lead"),limit("Source only.","The file may contain several routines. Its inclusion in the index says nothing about their accuracy."),
      heading("Implementation"),table([["File",code(source)],["Entry",code(key)]]),sourceLinks());
    const example={
      "leapcore/orbit/encounter/law.py":["flyby","A gravity assist"],
      "leapcore/thermal/network.py":["contact_heun","Two cells in contact"],
      "leapcore/continuum/material_beam.py":["pure_bending","A beam under load"]
    }[source];
    if(example){
      const more=p("A separate worked example uses this file. Its evidence applies only to that calculation. ");
      more.append(link(example[1]+" ↗","solvers.html#"+example[0]));
      out.append(more);
    }
    out.append(links(demo()),file("operator index",index,"operators.json"));
    return out;
  }

  const [summary,body]=await Promise.all([
    worked?raw("summary.json").then(s=>JSON.parse(s)):null,
    v==="model"?null:raw(files[v])
  ]);
  if(worked){
    check(summary?.id===key&&count(summary.tested)&&count(summary.valid)&&summary.valid<=summary.tested&&
      Array.isArray(summary.facts)&&summary.facts.every(f=>text(f.label)&&text(f.verdict)));
  }else{
    check(count(r.cases)&&Array.isArray(r.facts)&&r.facts.every(text));
  }
  const claims=worked?summary.facts:r.facts;
  const claimTable=()=>worked?
    table(claims.map(f=>[f.label,f.kind,f.verdict]),["Statement","Relation","Record"]):
    table(claims.map((f,i)=>[String(i+1),f]),["No.","Declared statement"]);
  const tests=()=>worked?
    facts([[summary.tested,"H100 inputs"],[summary.valid,"Accepted"],[summary.tested-summary.valid,"Outside the range"]]):
    facts([[r.cases,"GPU test inputs"],[claims.length,"Declared statements"]]);

  function modelView(){
    out.append(p(worked?r.what:r.description,"lead"));
    if(!worked&&key==="linear.elimination"){
      out.append(link("Apply this solver to heat, concentration and two-state occupancy ↗","guide.html#science"));
    }
    if(worked&&key.startsWith("exchange.")){
      out.append(exchangeDemo(key));
      const partner=key==="exchange.euler"?"heun":"euler";
      out.append(link("Inspect "+(partner==="heun"?"Heun":"Euler")+" on the same problem ↗","#method.exchange."+partner));
    }
    out.append(heading("Equations"));
    const eq=worked?r.equation.split(/\s+·\s+/):[r.equation];
    out.append(table([[worked?r.area:scopes[r.scope],code(eq.join("\n"))]]));
    if(worked)out.append(el("h4","State and inputs"),p(r.ports));
    out.append(limit("Scope.",worked?r.scope:r.limits),heading("What the step checks"),claimTable(),tests());
    if(worked&&key==="contact_heun")out.append(link("Vary the thermal conductance ↗","solvers.html#experiment"));
    if(worked&&key==="spd2")out.append(link("Try the related residual check ↗","solvers.html#linear-spd"));
  }

  function irView(){
    // Some rational literals exceed the exact integer range of a JavaScript number.
    const g=JSON.parse(body,(_,n,ctx)=>Number.isInteger(n)&&!Number.isSafeInteger(n)?
      (ctx?.source??"see original JSON"):n);
    const [states,inputs,actions]=worked?[g.n_state,g.n_inp,g.n_act]:g.sizes;
    check([states,inputs,actions].every(count)&&g.states?.length===states&&g.outputs?.length===states);
    if(worked)check(g.name===key&&Array.isArray(g.operations)&&Array.isArray(g.graph?.nodes));
    else check(Array.isArray(g.nodes)&&Array.isArray(g.guards)&&Array.isArray(g.claims));
    const ops=worked?g.operations:g.nodes.map(([op,args,value],id)=>({id,op,args,value}));
    const id=i=>"v"+i;
    const literal=a=>Array.isArray(a)?a.join("/"):String(a);
    // A reachable subgraph can skip unused node IDs. Preserve its original numbering.
    const seen=new Set();
    const lines=ops.map(({id:i,op,args,value})=>{
      check(count(i)&&!seen.has(i)&&text(op)&&Array.isArray(args)&&args.every(k=>seen.has(k)));
      seen.add(i);
      const parts=args.map(id);
      if(value!=null)parts.push(literal(value));
      return id(i)+" = "+op+"("+parts.join(", ")+")";
    });
    check(g.outputs.every(k=>seen.has(k)));
    g.outputs.forEach((k,i)=>lines.push("next."+g.states[i]+" = "+id(k)));
    out.append(p(worked?r.ports:"The program records the calculation, the expressions used to test its inputs and the claims about its outputs.","lead"),
      facts([[states,"State slots"],[inputs,"Inputs"],[actions,"Actions"]]),heading("Ordered expressions"),
      p("Read from top to bottom. The operations var, inp and act read state, input and action slots respectively. Each group starts at zero."),
      block(lines.join("\n"),"KernelIR operations and output order"));
    if(worked){
      check(g.ranges?.length===states+inputs+actions);
      const slot=i=>i<states?g.states[i]:i<states+inputs?"inp "+(i-states):"act "+(i-states-inputs);
      out.append(disclosure("Slot ranges",p("Additional tests can constrain several slots together."),
        table(g.ranges.map((t,i)=>[code(slot(i)),t?code("["+t.join(", ")+"]"):"No individual range"]))),
        disclosure("Expanded operations and graph",p("Expansion gives "+g.primitive_terms.length+
          " terms. The lower-level graph has "+g.graph.nodes.length+" nodes and its own numbering. The witness maps terms to graph values."),
          block(JSON.stringify({witness:g.witness,graph:g.graph},null,2),"Term mapping and primitive graph")));
    }else{
      const tests=g.guards.map(([i,lo,hi])=>[code(id(i)),lo==null?"—":code(literal(lo)),hi==null?"—":code(literal(hi))]);
      if(tests.length)out.append(disclosure("Input tests",table(tests,["Expression","Lower","Upper"])));
      out.append(disclosure("Claim expressions",block(JSON.stringify(g.claims,null,2),"Claim names and operand indices")));
    }
    out.append(disclosure("Original KernelIR record",block(body,"Original JSON with all literals")));
  }

  function deviceView(){
    out.append(p("One GPU thread advances one row. Use its output only if the kernel returns a validity flag of 1 for that row.","lead"),
      tests(),p(worked?"The recorded H100 flags agreed with the reference graph. Accepted outputs matched bit for bit.":
        "The library reports bitwise agreement with the graph on the sampled inputs. This entry lists the sample size without an accepted-row breakdown."),
      limit("Scope.","These are recorded comparisons. This page does not run a GPU or measure the accuracy of the physical model."),
      heading("GPU source"),p("LeapCore generates CUDA C++ with inline PTX. The driver translates the compiled PTX for the device."),
      block(body,"CUDA C++ and inline PTX"));
  }

  function proofView(){
    out.append(p("The correspondence proof connects the expanded KernelIR expressions, ordered outputs and input tests to the primitive graph. The step theorem checks the declared facts and numerical bounds under its arithmetic assumptions.","lead"),
      links(download("Refinement.lean","Download the correspondence proof"),link("Shared Lean theorem",base+"KernelIRRefinement.lean")),
      disclosure("Declared statements",claimTable()));
    if(worked){
      const b=summary.rounding;
      if(b&&Array.isArray(b.states)&&b.states.length===b.one_step?.length){
        const many=b.steps>1&&b.many_steps?.length===b.states.length;
        const bounds=b.states.map((s,i)=>[code(s),b.one_step[i],...(many?[b.many_steps[i]]:[])]);
        out.append(disclosure("Recorded FP64 bounds",p("Each entry bounds the discrepancy from real arithmetic in that state’s units. The proof specifies the allowed inputs and any branch conditions."),
          table(bounds,["State","One step",...(many?["Up to "+b.steps+" steps"]:[])]),
          ...(b.ties?.length?[p("Near the listed comparison thresholds the bound allows either branch. See the verification record for the distances.")]:[])));
      }
    }
    out.append(limit("Scope.","Read the hypotheses and exact formulas in the Lean file. The claims do not establish physical accuracy, driver behavior or the correctness of a larger simulation."),
      heading("Lean source"),block(body,"Step theorem and correspondence proof"));
  }

  ({model:modelView,kernelir:irView,gpu:deviceView,lean:proofView})[v]();
  const evidence=disclosure("Source and verification record",table([
    ["Scope",worked?"Worked method":scopes[r.scope]],["Related source",code(source)],
    ...(pinned?[["Source revision",code(x.revision)]]:[])]),sourceLinks());
  if(worked){
    const records=[["Graph",summary.graph_sha256],["GPU source",summary.source_sha256],
      ["PTX",summary.ptx_sha256],["Correspondence source",summary.refinement?.source_sha256]];
    evidence.append(links(download("summary.json","Verification record"),link("Method index",index)),
      block(records.filter(([,h])=>h).map(([k,h])=>k+"\n"+h).join("\n\n"),"Recorded SHA-256 fingerprints"));
  }else{
    evidence.append(links(link("Operator index",index),download("Refinement.lean","Correspondence proof")));
  }
  const catalogFile=v==="model"&&!worked;
  out.append(evidence,links(demo()),catalogFile?file("operator index",index,"operators.json"):
    file(files[v],dir+files[v],key+"-"+files[v]));
  return out;
}

function matches(){
  const query=plain(find.value),q=query.split(" ").filter(Boolean);
  subset=catalog.filter(x=>(!select.value||x.group===select.value)
    &&(!topic.value||x.group+"/"+x.topic===topic.value)
    &&(!category||categories[x.kind]===category)
    &&q.every(word=>x.search.includes(word)));
  const box=document.createDocumentFragment();
  let group="",part="";
  for(const x of subset){
    if(group!==x.group||part!==x.topic){
      const h=el("div",undefined,"eq-section");
      if(!select.value)h.append(el("span",x.group)," / ");
      h.append(x.topic);box.append(h);
      group=x.group;part=x.topic;
    }
    const a=el("a");a.href="#"+x.id;
    if(x.kind==="theory"&&query){const k=x.item.keys.find(key=>plain(key)===query);if(k)a.href+="/lean/"+k}
    a.append(el("b",x.title),el("small",x.kind==="method"?"Example":x.kind==="operator"?({reference:"Source",step:"Step",iteration:"Iteration",component:"Part"})[x.item.scope]:label(x)));
    a.title=x.title+" · "+label(x)+" · "+x.id;
    if(active===x.id)a.setAttribute("aria-current","true");box.append(a);
  }
  const n=subset.length;
  if(!n)box.append(p("No matches. Try a shorter search or clear the filters."));
  list.replaceChildren(box);
  $("#match-count").textContent=num(n)+(n===1?" entry":" entries");
  $("#reset").hidden=!(q.length||select.value||category||topic.value);
  browse.firstChild.nodeValue=n===catalog.length?"Browse the library ":"Show "+n+(n===1?" entry ":" entries ");
  for(const b of kinds)b.setAttribute("aria-pressed",String(b.value===category));
  arrows();
}
function filterChanged(){
  matches();list.scrollTop=0;expand(true);
}
function resetFilters(){
  select.value=topic.value=find.value=category="";
  topics();matches();reveal();
}
$("#reset").onclick=()=>{resetFilters();find.focus()};
for(const b of kinds)b.onclick=()=>{category=b.value;topics();filterChanged()};
select.onchange=()=>{topic.value="";topics();filterChanged()};
topic.onchange=()=>{if(topic.value&&!select.value){select.value=topic.value.split("/")[0];topics()}filterChanged()};
find.oninput=filterChanged;
function normalize(data,solvers,examples,directory){
  const records=[];
  const add=(row,extra)=>{
    const {id,kind}=row,topic=directory.topics[id];
    if(!topic)throw Error("No subject for "+id);
    const x={...row,group:topic[0],topic:topic[1]};
    x.search=plain([id,x.title,x.group,x.topic,x.full,x.question,label(x),categories[kind],extra].join(" "));
    records.push(x);
  };
  for(const law of data.laws){
    add({...law,revision:data.revision,kind:"law"},[law.group,...law.slots.map(v=>[v.name,v.unit,v.meaning].join(" "))].join(" "));
  }
  for(const item of solvers.entries){
    add({id:item.key,title:item.title,full:item.description||"Source record for "+item.source,item,kind:"operator",revision:solvers.revision},
      [item.equation,item.limits,item.source,item.scope,(item.facts||[]).join(" "),
       item.key==="linear.elimination"?"physics heat chemistry concentration biology two-state occupancy symmetric exchange backward Euler":""].join(" "));
  }
  for(const item of examples){
    add({id:"method."+item.id,title:item.title,full:item.ask,item,kind:"method",revision:solvers.revision},
        [item.what,item.area,item.path,item.equation].join(" "));
  }
  for(const item of directory.research){
    add({id:"theory."+item.key,title:item.title,full:item.question,item,kind:"theory"},item.terms+" "+item.keys.join(" "));
  }
  for(const item of directory.reports||[]){
    add({id:"report."+item.id,title:item.title,full:item.question,item,kind:"report"},item.terms);
  }
  const cmp=(a,b)=>a.localeCompare(b,"en",{sensitivity:"base",numeric:true});
  return records.sort((a,b)=>cmp(a.group,b.group)||cmp(a.topic,b.topic)||cmp(a.title,b.title)||cmp(a.id,b.id));
}
async function otherView(x,v){
  if(x.kind==="theory"){
    if(!studies)studies=loadText("static/research/theory.json?v=1228v").then(JSON.parse).catch(err=>{studies=null;throw err});
    const item=(await studies)[x.item.key];
    if(!item)throw Error("No statement record");
    return theoryViews({...x,item,statement:currentStatement},v);
  }
  if(x.kind==="report")return reportViews(x,v);
  return methodViews(x,v);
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
  const [id,view,statement]=location.hash.slice(1).split("/");
  if(id==="verification"&&active){$("#verification").scrollIntoView();return}
  const x=catalog.find(l=>l.id===id)||catalog.find(l=>l.id==="ohmic_heater");
  if(!x)throw Error("Default model missing");
  const v=Object.hasOwn(files,view)?view:"model";
  const token=++loaded;
  active=x.id;current=v;
  currentStatement=x.kind==="theory"&&x.item.keys.includes(statement)?statement:"";
  if(!subset.some(d=>d.id===x.id))resetFilters();
  $("#permalink").textContent="Copy link";
  document.body.removeAttribute("data-law");
  $("#law-name").textContent=x.title;
  document.title=x.title+" · Library · LeanSim";
  $("#domain-id").textContent=[x.group,x.topic,label(x)].join("  /  ");
  $("#question").textContent=x.question||x.full;
  for(const btn of tabs){
    const on=btn.dataset.view===v;btn.setAttribute("aria-selected",String(on));btn.tabIndex=on?0:-1;
    if(on)panel.setAttribute("aria-labelledby",btn.id);
  }
  const caution=$("#alert"),hist=x.evidence?.coverage;
  const scope=hist==="historical_mismatch"?"The real-step proof is available. A historical GPU library fingerprint differs under the current check. Full replay is unresolved.":hist==="archived_normalized_only"?"Only the normalized historical library record is available. The original compilation environment cannot be reconstructed from this record alone.":"";
  const warning=active==="capstan_belt_drive"?"Seven boundary cases disagree about step validity. Automatic reuse is blocked. ":"";
  caution.textContent=warning+scope;caution.hidden=!caution.textContent;
  arrows();
  for(const a of list.querySelectorAll("a")){
    if(a.hash.split("/")[0]==="#"+active)a.setAttribute("aria-current","true");else a.removeAttribute("aria-current");
  }
  reveal();
  panel.setAttribute("aria-busy","true");panel.replaceChildren(p("Loading "+x.title+"…"));
  const url=base+"laws/"+x.id+"/"+files[v];
  try{
    if(x.kind!=="law"){
      const fragment=await otherView(x,v);
      if(token!==loaded)return;
      currentData=null;panel.replaceChildren(fragment);panel.setAttribute("aria-busy","false");
      document.body.dataset.law=active;
      if(id==="verification")$("#verification").scrollIntoView();
      return;
    }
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

find.onkeydown=e=>{
  if(e.key==="Escape"){find.value="";matches();expand(false)}
  if(e.key==="Enter"||e.key==="ArrowDown"){e.preventDefault();expand(true);const exact=subset.findIndex(x=>x.id===find.value.trim()||x.kind==="theory"&&x.item.keys.includes(find.value.trim()));const a=exact>=0?list.querySelectorAll("a")[exact]:list.querySelector("a");if(a)e.key==="Enter"?a.click():a.focus()}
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
    const resources=[base+"overview.json","static/solvers/operators.json","static/solvers/methods.json?v=2",base+"catalog.json?v=lib2"];
    const values=await Promise.all(resources.map(async url=>JSON.parse(await loadText(url))));
    catalog=normalize(...values);
    for(const group of new Set(catalog.map(x=>x.group)))select.add(new Option(group,group));
    topics();
    matches();addEventListener("hashchange",read);await read();
  }catch(err){failure("The catalog could not load","Try reloading the manual.");console.error(err)}
}
start();
