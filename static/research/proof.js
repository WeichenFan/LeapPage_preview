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
  "acoustic": "acoustic.html",
  "freezing": "freezing.html",
  "rheology": "rheology.html",
  "stiffness": "stiffness.html",
  "bendingmodes": "bendingmodes.html",
  "rocking": "rocking.html",
  "abrasion": "abrasion.html",
  "soil": "retention.html"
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
   el('trace-count').textContent=r.title+'  /  '+Object.keys(r.statements).length+(r.subject?' checked statement':' checked statements')+(id==='coverage'?' · Finite counts and ratios':Object.hasOwn(related,id)?' · Rational numbers':'');
   for(const k of ['question','assumptions','scope'])el(k).textContent=r[k];
   el('relation').textContent=item.equation||r.equation;
   if(item.claim){
     el('question').textContent=item.claim;
     el('assumptions').textContent=item.assumptions;
     el('scope').textContent=item.limit;
   }
   const sourceOnly=related[id]===null;
   el('open-study').textContent=sourceOnly?'Read first source ↗':related[id]?'Related experiment ↗':'Open experiment ↗';
   el('open-study').href=sourceOnly?r.references[refs[0]].url:related[id]||(r.subject?'./#subject/'+r.subject:id==='rebound'?'impact.html':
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
   if(id==='freezing'&&t==='square'){
     el('context').textContent='Here x and y are the two thicknesses, a = kR is a resistance length and D is the integrated temperature difference. The duct study takes a = 0 for this baseline. The identity checks the algebra after a cooling dose has been supplied. It cannot establish the observed rate of ice growth.';
   }
   if(id==='freezing'&&t==='convection'){
     el('context').textContent='For the duct model d is the temperature difference, P the total area-specific resistance and w an opposing heat flux. A fit to the first half hour can represent several missing effects. It does not isolate heat transfer by convection.';
   }
   if(id==='freezing'&&t==='averaging'){
     el('context').textContent='The duct study first averages available repeat thicknesses at a fixed time. Squaring before that average would give a different fit whenever repeats differ. The identity here gives the discrepancy for two equal weights.';
   }
   if(id==='rheology'&&t==='sweep'){
     el('context').textContent='Suppose the two paths give 4 Pa and 10 Pa at the same rate. Any single prediction from 4 to 10 Pa has a mean absolute error of 3 Pa across the pair. Predicting 10 Pa gives zero error on the return alone. These example values illustrate the bound and are independent of the measured ink data.';
   }
   if(id==='rheology'&&t==='apparent'){
     el('context').textContent='Here a and b are two apparent viscosities, t/g and u/h. Pooling the stresses and dividing by the pooled rates gives extra weight to the higher rate. ';
     const link=tag('a','Read the single-rate definition ↗');
     link.href='#rheology/ratio';
     link.addEventListener('click',event=>{
       if(event.metaKey||event.ctrlKey||event.shiftKey||event.altKey||event.button!==0)return;
       window.addEventListener('hashchange',()=>el('target').focus(),{once:true});
     });
     el('context').append(link);
   }
   if(id==='rheology'&&t==='ratio'){
     el('context').textContent='A positive shear rate g in inverse seconds and a measured stress t in pascals give an apparent viscosity e in Pa·s. A difference from a separately stored viscosity column requires its own explanation.';
   }
   if(id==='stiffness'&&t==='shear'){
     el('context').textContent='Here ν denotes Poisson’s ratio, written n in the statement. Subtracting the two stress equations gives 2G(1+ν) = E. This fixes the sign in an intermediate display of the textbook. The identity assumes isotropy at a given state. It does not predict how stiffness changes with temperature.';
   }
   if(id==='stiffness'&&t==='mean'){
     el('context').textContent='The identity treats three equally weighted lines at one temperature. The wall forecast averages 14 lines by the same distributive rule. Agreement of these two ways to calculate a mean gives no guarantee that the mean describes an individual wall.';
   }
   if(id==='stiffness'&&t==='constant'){
     el('context').textContent='In this example the value at the anchor lies on the assumed line. The steel comparison holds a measured 400 °C value for a familiar specimen and the mean of those readings for a new wall. Neither value has to lie on its fitted line.';
   }
   if(id==='stiffness'&&t==='influence'){
     el('context').textContent='Increasing one of three numbers by d and decreasing another by d leaves their mean unchanged. The same cancellation can occur when averaging signed prediction errors. Taking absolute errors first prevents that cancellation.';
   }
   if(id==='stiffness'&&['calibration','slope','secant','residual'].includes(t)){
     el('context').textContent='The algebra uses two endpoint responses and a line through them. The 316L study fits five temperatures by least squares. A two-point calculation cannot bound its extrapolation errors without additional assumptions.';
   }
   if(id==='soil'){
     const text={
       separation:'Read H as HyProp and W as WP4. The lower cutoff includes pF 3. The test excludes pF 4.2. The filters distinguish rows, although a single sample ID can supply both sets. The instrument changes with the range.',
       boundary:'Increasing pF by one multiplies head magnitude by ten. With H expressed in centimetres, the threshold lies between 15,848 and 15,849 cm. The comparison uses the supplied pF directly. A rounded head can put a point on the wrong side.',
       cross:'Here U and V are squared saturations at a common x = h/b = αh. Comparing separately fitted water contents also involves their endpoint values and individual scales. The algebra cannot choose a model from data.',
       weight:'In this constructed example one method misses by 0.15 once and the other misses by 0.06 three times. Pooling four readings favors the first. Giving the two sample IDs equal weight favors the second. The experiment reports both averages.',
       midpoint:'At the reciprocal scale, the squared van Genuchten saturation is one half. Taking the positive square root gives a saturation of about 0.707, while Brooks–Corey is still at one for the tied scale.',
       counter:'A plateau at wet heads gives a lower bound on the entry head. On the opposite branch alone, water contents depend on the product (s−r)√b. This can leave b and s ambiguous even if the forecast is stable.',
       transfer:'X and Y are h²S² and k²T². P and Q are the residuals of the two squared saturation equations for the same α. The cross difference eliminates α. It checks consistency with that curve only.',
       isotone:'The smallest worst correction replaces both readings by their midpoint. Without a measurement model the algebra alone cannot justify changing the data.'
     };
     if(text[t])el('context').textContent=text[t];
   }
   if(id==='abrasion'){
     const text={
       normal:'E is bed lowering in metres per second. K is energy per impact in joules. Connecting them requires an impact rate, exposed fraction and a volume law. The half-capacity maximum assumes that speed, cost, width, hop length and capacity stay fixed.',
       peak:'The parabola peaks at half capacity when all other factors stay fixed. Changing speed or hop length with supply can move the maximum.',
       partition:'Here K is incoming kinetic energy and R is rebound energy. Their difference can include heat, deformation and sound. Volume loss needs a separate measurement.',
       quantity:'Incident energy K and apparent loss D give different denominators. A volume per incident joule cannot establish the work needed to detach that volume.',
       volume:'Under the assumed proportional law, T is total removed volume and η is volume per incident joule. Knowing the count N gives T/N. Estimating η also requires the energy K per impact.',
       fit:'For synthetic volumes of 8 and 12 mm³ at 2 and 4 J, least squares gives 3.2 mm³/J. The absolute errors are 1.6 and 0.8 mm³. A different slope minimizes the larger error.',
       crossover:'For synthetic volumes of 8 and 12 mm³ at 2 and 4 J, the unique minimax slope is 10/3 mm³/J. Its errors are −4/3 and +4/3 mm³. The 3.2 mm³/J least-squares slope has a larger worst error of 1.6 mm³.',
     };
     const area=el('context');
     area.textContent=(text[t]||'The statements separate channel lowering from volume removed in individual impacts.')+' The examples use assumed inputs. ';
     const steps=[['normal','Channel rate E'],['partition','Impact energy K'],['volume','Total volume T'],['fit','Least squares'],['crossover','Minimax slope']];
     const row=tag('span','');
     area.append(document.createElement('br'),row);
     for(const [key,label] of steps){
       if(key===t)continue;
       if(row.childNodes.length)row.append(' · ');
       const link=tag('a',label);
       link.href='#abrasion/'+key;
       link.addEventListener('click',event=>{
         if(event.metaKey||event.ctrlKey||event.shiftKey||event.altKey||event.button!==0)return;
         window.addEventListener('hashchange',()=>el('target').focus(),{once:true});
       });
       row.append(link);
     }
   }
   if(id==='rocking'&&t==='restoration'){
     el('context').textContent='The ideal pivot preserves the sign of angular velocity through upright. It multiplies speed by e and kinetic energy by e². The dimensions set e in the ideal forecast. The other forecast borrows e from one larger block.';
   }
   if(id==='rocking'&&['energy','confusion','twice'].includes(t)){
     el('context').textContent='Kinetic energy depends on the square of angular velocity. PEER uses r for the retained energy fraction. The rocking study uses e for the angular speed ratio, so r = e² at each ideal switch.';
   }
   if(id==='rocking'&&t==='loss'){
     el('context').textContent='The study estimates e as the positive square root of K/H on the larger calibration block. H and K are rises of the centre above upright. A sampled peak may fall short of the true turning point.';
   }
   if(id==='rocking'&&t==='angle'){
     el('context').textContent='Measure from vertical. The opposite leg is the half-width b and the adjacent leg is the half-height h. This resolves the reciprocal printed in the text after equation (2). The proof compares rational ratios, without evaluating an arctangent.';
   }
   if(id==='rocking'&&t==='crossing'){
     el('context').textContent='The first recorded swing crosses from negative to positive. Negating both angle readings gives the sign convention used here and leaves the time fraction unchanged. Interpolation estimates crossing time only. It adds no readings to the score.';
   }
   if(id==='rocking'&&['direction','reflection','translation'].includes(t)){
     el('context').textContent='These are linearized branch equations. The wooden-block forecasts instead use nonlinear gravity between edge changes. The branch identities alone do not decide the impact rule at upright.';
   }
   if(id==='rocking'&&['frequency','ratio'].includes(t)){
     el('context').textContent='The squared parameter sets a time scale. It does not imply a constant period. The swing amplitude and loss at each edge change also affect the observed times between crossings.';
   }
   if(id==='bendingmodes'&&t==='thermal'){
     el('context').textContent='Here s and t are squared angular frequencies, E and F are moduli and a is a common length scale factor. Total mass stays fixed while mass per length changes. The analogy with steel sets a = 1 and fixes the mode, supports and finite-thickness correction. It neglects rotary inertia and assumes no load or distributed foundation. Expansion may still affect the fitted slopes.';
   }
   if(id==='bendingmodes'&&t==='inverse'){
     el('context').textContent='In the measurement formula, p and q stand for squared frequencies, u and v for the two positive correction factors. Only equal factors cancel in the simplified relation. The experimental forecast uses measured frequencies directly and does not infer a modulus from them.';
   }
   if(id==='bendingmodes'&&t==='angular'){
     el('context').textContent='The proof uses any positive rational multiplier c. Converting hertz to angular frequency multiplies both frequencies by 2π. Their ratio is unchanged by the same cancellation in real arithmetic.';
   }
   if(id==='bendingmodes'&&t==='transfer'){
     el('context').textContent='The two targets must share a prediction z in the chosen units. Two bars at the same temperature can share a normalized forecast while their predictions in hertz differ because their reference frequencies differ.';
   }
   if(id==='bendingmodes'&&t==='normal'){
     el('context').textContent='This algebraic example has two observations. The study uses all early readings on each calibration bar. Its least-squares fit minimizes error on the squared frequency ratio, while the reported score uses absolute error on the frequency index.';
   }
   if(id==='bendingmodes'&&t==='estimate'){
     el('context').textContent='This inequality divides the error by the positive comparison value g. The experimental one-point test instead measures the error as a fraction of the fixed 24 °C reference for each bar.';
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
fetch(new URL('theory.json?v=1228v',import.meta.url)).then(r=>r.json()).then(render).catch(()=>{el('load-note').textContent='The statement index could not load. Refresh the page or use the download below.'});
