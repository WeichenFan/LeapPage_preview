const related={
  "calorimetry": "sapphire.html",
  "ceramic": "ceramics.html",
  "debye": "chrysoberyl.html",
  "capillary": "wetting.html",
  "diffusion": "./#subject/thermo",
  "resonance": "./#subject/vibrations",
  "spectroscopy": "spectra.html",
  "flexure": "lead.html",
  "indentation": "steel.html",
  "beams": "lead.html",
  "argon": "liquid.html",
  "sliding": "pushing.html",
  "dielectric": "dielectric.html",
  "waves": "granite.html",
  "coverage": "pushing.html",
  "solar": "solar.html",
  "acoustic": "acoustic.html"
};
const el=id=>document.getElementById(id);
const tag=(name,text,cls='')=>{const node=document.createElement(name);node.textContent=text;node.className=cls;return node};
function render(data){
 const key=el('law'),target=el('target'),models=Object.keys(data);
 const describe={
   half_angle:'The identity covers nonnegative time and any real wall position. Choosing the earliest positive root, handling rounding and deciding which trials count as contact are separate numerical checks.',
   source_units:'This compares the encoded dimensions or conversions. It cannot certify how an instrument was calibrated.',
   guards_match:'The domain tests agree with the formalized conditions. Their physical adequacy requires separate review.',
   equation_rhs:'Given the stated hypotheses, the algebraic rate agrees with the adopted equation.',
   step_zero:'A step of zero duration recovers the stated initial values.',
   step_derivative:'The derivative of the update at zero step length recovers the specified rate.',
   step_is_method:'The update agrees with the selected numerical method in exact arithmetic.',
   local_error_bound:'Read the comparison expression carefully. A zero residual against an Euler formula does not imply zero error against the continuous solution.',
   outputs_match:'The declared outputs are compared at the specified sample times.',
   events_match:'Event labels match the encoded conditions. This does not rule out a missed event between samples.',
   hypotheses_consistent:'A witness shows the listed premises can hold together. It cannot establish that all physical states satisfy them.',
   full_chain:'This combines the stated components. The source interpretation and every modeling assumption remain separate obligations.',
   pd_envelope:'This bound covers every nonnegative real time and every point of the stated initial box. It applies only to the fixed continuous controller.',
   pd_energy_rate:'The expression is the directional derivative of a quadratic energy along the fixed equation. Its sign alone does not prove the tighter clearance bound.',
   touch:'The quadratic identifies candidate contact times on a held segment. The implementation still has to select a positive root inside the interval.',
   tangent:'A stationary contact is also a repeated-root candidate. This is a necessary condition.',
   all_steps:'Induction applies to the scalar trajectory initialized at unit displacement and zero velocity.',
   energy_envelope:'The step restriction belongs to the real-valued amplitude model. A numerical trajectory has separate rounding and projection errors.'
 };
 const nice=s=>s.replaceAll('_',' ').replace(/^./,ch=>ch.toUpperCase());
 const groups=new Map();
 for(const [id,row]of Object.entries(data)){
   const group=row.division||'Research models';
   if(!groups.has(group)){
     const o=document.createElement('optgroup');o.label=group;groups.set(group,o);key.append(o);
   }
   groups.get(group).append(new Option(row.title,id))
 }
 function draw(){
   const id=key.value,r=data[id],t=target.value,item=r.statements[t],refs=item.references;
   el('trace-count').textContent=r.title+'  /  '+Object.keys(r.statements).length+(r.subject?' checked statement':' checked statements')+(id==='coverage'?' · Finite counts and ratios':related[id]?' · Rational numbers':'');
   for(const k of ['question','assumptions','scope'])el(k).textContent=r[k];
   el('relation').textContent=item.equation||r.equation;
   if(item.claim){
     el('question').textContent=item.claim;
     el('assumptions').textContent=item.assumptions;
     el('scope').textContent=item.limit;
   }
   el('open-study').textContent=related[id]?'Related experiment ↗':'Open experiment ↗';
   el('open-study').href=related[id]||(r.subject?'./#subject/'+r.subject:id==='rebound'?'impact.html':
       id==='friction'?'friction.html':
       id==='lattice'?'./#crystal':
       id==='relaxation'?'memory.html':
       id==='elastic'?'elastomer.html':
       id==='uncertainty'?(['order','consistent','fourlevel','contraction','misleading','refinement'].includes(t)?'thermal.html':'realism.html'):
       id==='electricity'?(['series','parallel','parallelheat','feedback','voltage','powerbalance'].includes(t)?'./#subject/electrical':'wires.html'):
       id==='glass'?(['power','analyzer','threefilters','brewster'].includes(t)?'./#subject/optics':'glass.html'):
       id==='viscosity'?(['dilution','brackets','compound','kinematic','shear','slip','viscometer'].includes(t)?'viscosity.html':'./#subject/fluids'):
       id==='mechanics'?(['heldout','decision','uncertain'].includes(t)?'realism.html':['bar','seriesbar','parallelbar','compliance','modulus','lateral','volume','energy','work'].includes(t)?'./#subject/materials':'oscillator.html'):id==='heat'?(['residual','uncertainty','reference','expansion'].includes(t)?'monel.html':'thermal.html'):id==='paper_transfer'?'writing.html#balance':id==='vertical_mode'?'fusion.html':id==='monatomic_crystal'?'./#crystal':'./#law/'+id);
   el('context').textContent=r.subject?'This source motivates the exercise. The statement on this page is our mathematical check of one part of it.':refs.length?'The following sources inform this statement. The model adds the assumptions above.':'This target is derived inside the model. These sources provide background for the model as a whole.';
   if(id==='argon'&&t==='degree'){
     el('context').textContent='Each unordered pair contributes once to each atom’s neighbor count. The radial distribution function (RDF) measures local density relative to a reference density. A measured curve alone cannot identify a unique pair interaction.';
   }
   if(id==='sliding'&&t==='deviation'){
     el('context').textContent='The bound compares surface means in one Cartesian frame. It cannot predict the scatter of individual pushes or identify a friction law from the endpoints alone.';
   }
   if(id==='dielectric'&&t==='circle'){
     el('context').textContent='The semicircle is a constraint on the fitted Debye mode. The polymer study measures storage and loss at three locations. Held readings can lie outside the fitted arc.';
   }
   if(id==='waves'&&t==='variance'){
     el('context').textContent='The mean of four shear speeds minimizes the sum of squared errors for those same channels. Their spread gives a lower bound in hindsight. It cannot tell us how well a model will predict a new load or how uncertain the readings are.';
   }
   if(id==='coverage'&&t==='rank'){
     el('context').textContent='The rank picks the 451st smallest calibration error. It gives no guarantee for the next 500 pushes. A change in the distribution of errors can substantially change the fraction inside the radius.';
   }
   if(id==='coverage'&&t==='bonferroni'){
     el('context').textContent='This calculation combines two rank fractions. It does not assert that future pushes have uniform ranks. The pushing experiment reports the observed intersection of the two limits separately.';
   }
   if(id==='solar'&&t==='loss'){
     el('context').textContent='Here G means shunt conductance. The solar study uses g for conductance and G for irradiance. The series loss Ri² is evaluated at one operating point. A change in resistance can move the maximum to a different voltage and current.';
   }
   if(id==='solar'&&t==='series'){
     el('context').textContent='The two currents share one terminal voltage and the same light source. Measurements on different dates do not hold all of these conditions fixed.';
   }
   if(id==='solar'&&t==='sampling'){
     el('context').textContent='The solar study takes the largest product of voltage and current at the same sample. Turning its gap to the continuous peak into a numerical bound would require evidence for L and h.';
   }
   if(id==='acoustic'&&t==='balance'){
     el('context').textContent='The two squares in the reflected fraction remove the sign of reactance x. One absorption value alone cannot determine both resistance and reactance. A transmitted wave would also carry away some of the energy missing from the reflection.';
   }
   if(id==='acoustic'&&t==='phase'){
     el('context').textContent='Here a denotes the absorption coefficient of a backed sample and q the imaginary part of the reflected pressure ratio. Opposite reactances change q without changing a.';
   }
   if(id==='acoustic'&&['layer','plenum','air'].includes(t)){
     el('context').textContent='In this short equation a denotes the predicted absorption coefficient at one frequency. The relevant variable appears in parentheses. The setup holds the other model inputs fixed as specified above.';
   }
   if(id==='indentation'){
     el('context').textContent='The steel scans record residual depth after unloading. They cannot calibrate a Hertz relation between load and approach during contact.';
   }
   if(id==='beams'){
     el('context').textContent='The 2H study reports breaking loads. Those measurements alone cannot establish the shear response or the dynamics of a beam cell. ';
     const link=tag('a','Read the bending law used for 2H leads ↗');
     link.href='#flexure/moment';
     link.addEventListener('click',event=>{
       if(event.metaKey||event.ctrlKey||event.shiftKey||event.altKey||event.button!==0)return;
       window.addEventListener('hashchange',()=>el('target').focus(),{once:true});
     });
     el('context').append(link);
   }
   el('refs').replaceChildren();
   for(const a of (refs.length?refs.map(i=>r.references[i]):r.references)){
     let li=tag('li',''),link=tag('a',a.title+' ↗');
     link.href=a.url;link.rel='noopener';link.target='_blank';
     li.append(link,tag('p',a.place,'trace-loc'));
     if(a.equation&&a.equation!=='Context only')li.append(tag('p',a.equation,'trace-eq'));
     li.append(tag('p',a.scope));el('refs').append(li)
   }
   el('decl').textContent=item.declaration;
   el('statement').textContent=item.statement;
   el('statement').scrollTop=0;
   el('statement-range').textContent='Statement lines '+item.lines.join('–')+' · Proof lines '+item.proofLines.join('–');
   el('permalink').href='#'+id+'/'+t;
   el('meaning').textContent=item.derivation||r.derivation||describe[t]||'The scope is the proposition as written, with the named definitions and hypotheses. It does not certify a physical system.';
   el('extra').hidden=!item.units;
   if(item.units){
     el('dimensions').textContent=item.units;
     el('counter').textContent=item.challenge;
     el('statement-file').href='static/research/'+r.sources+'-statements.lean';
     el('proof-file').href='static/research/'+r.sources+'-proofs.lean';
   }
   el('hashes').replaceChildren();
   const values={'Axioms used':item.axioms.join(', ')||'None','Equation sheet':r.sheet,'Law contract':r.contract,'Statement SHA-256':item.statementHash,'Theorem SHA-256':item.proofHash,'Definition module':r.module,'Proof module':r.proof,'Challenge export':r.comparison,'Solution export':r.solution};
   for(const [label,value]of Object.entries(values))if(value)el('hashes').append(tag('dt',label),tag('dd',value));
 }
 function choose(name,decl){
    key.value=models.includes(name)?name:'vertical_mode';
    const r=data[key.value],names=Object.keys(r.statements);
    target.replaceChildren(...names.map((k,i)=>new Option(String(i+1).padStart(2,'0')+'  '+nice(k),k)));
    target.value=names.includes(decl)?decl:r.primary;draw()
 }
 function route(){const [name,decl]=location.hash.slice(1).split('/');choose(name,decl)}
 function update(){history.replaceState(null,'','#'+key.value+'/'+target.value)}
 key.onchange=()=>{choose(key.value);update()};
 target.onchange=()=>{draw();update()};
 window.addEventListener('hashchange',route);
 route();el('trace-main').hidden=false;el('load-note').hidden=true
}
fetch(new URL('theory.json?v=1228m',import.meta.url)).then(r=>r.json()).then(render).catch(()=>{el('load-note').textContent='The statement index could not load. Refresh the page or use the download below.'});
