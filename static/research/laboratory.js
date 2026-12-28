import {drawLab} from './labs-paper.js?v=lean1';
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
  const ids=Object.keys(subjects);
  const ordinal=id=>String(ids.indexOf(id)+1).padStart(2,'0');
  el('explore-title').textContent='Browse all '+ids.length;
  const questions = {"mechanics":{"question":"Does a wider swing take longer?","change":"Release the 1 m pendulum from 10°, then 120°.","read":"The period is the time to swing out and back.","cue":"Watch the bob linger near each end of the wider arc.","limit":"The bob starts at rest and loses no energy."},"astronomy":{"question":"Can two different arcs sweep out equal areas?","change":"Increase eccentricity while keeping the year fixed.","read":"The sweep rate is steady on each orbit and lower on narrower ellipses.","cue":"Compare the two shaded sectors as the path stretches.","limit":"The ellipse ignores disturbances from other bodies."},"vibrations":{"question":"How long until two tones line up again?","change":"Keep one tone at 5 Hz and double the gap from 0.5 to 1 Hz.","read":"Doubling the gap halves the time between beat peaks.","cue":"Follow the outer curves from one broad crest to the next.","limit":"Both tones keep equal amplitudes and fixed frequencies."},"waves":{"question":"Where does a vibrating string stay still?","change":"Step through the modes of a 1 m string.","read":"Each extra half wave raises the frequency by 50 Hz.","cue":"Count the still points between the fixed ends.","limit":"The string has constant tension and no bending stiffness."},"acoustics":{"question":"Why does this pipe skip the even harmonics?","change":"Compare the first two resonances of a pipe closed at one end.","read":"The second resonance is three times the first frequency.","cue":"Pressure swings most at the closed end and stays fixed at the opening.","limit":"The model puts the pressure node exactly at the opening."},"chaos":{"question":"When does a fixed point lose stability?","change":"Move the logistic map parameter through 3.","read":"A positive exponent means tiny offsets grow near this point.","cue":"Look for the split in the dots where the solid line turns dashed.","limit":"This local test alone cannot establish chaos."},"molecular":{"question":"Can neighboring atoms move in opposite directions?","change":"Compare modes 1 and 16 in the 32-site chain.","read":"Every moving site in a mode shares the displayed frequency.","cue":"In mode 16, adjacent displacement bars point opposite ways.","limit":"This is one standing wave in a periodic chain of ideal springs."},"materials":{"question":"Why does a stretched sheet get narrower?","change":"Raise the tensile stress along the horizontal axis.","read":"Negative transverse strain means the sheet contracts vertically.","cue":"Compare the ellipse with the dashed circle at its top and bottom.","limit":"The drawing magnifies small, uniform strains 300 times."},"contact":{"question":"Does pressing twice as deep take twice the force?","change":"Press the sphere 5 µm into the surface, then 10 µm.","read":"Doubling the indentation takes about 2.83 times the force.","cue":"The contact patch widens and the pressure peak rises.","limit":"Hertz contact assumes smooth elastic surfaces and a small patch."},"thermo":{"question":"Can a rod cool at one end without losing heat?","change":"Advance time with the two ends initially 10 K above and below the mean.","read":"The amplitude gives each end’s distance from the mean temperature.","cue":"Watch the solid curve flatten against its dashed starting shape.","limit":"The rod is uniform, insulated and free of internal heat sources."},"fluids":{"question":"Where does fluid move fastest in a pipe?","change":"Increase the pressure drop along the 1 m pipe.","read":"The flow rate gives the volume passing through each second.","cue":"The longest arrow sits on the axis. Speed falls to zero at the wall.","limit":"The model assumes steady, fully developed laminar flow."},"granular":{"question":"How much space can equal disks fill?","change":"Tilt the square lattice from 90° to 60°.","read":"The percentage gives the share of each cell covered by disks.","cue":"Watch two more neighbors touch as the outlined cell narrows.","limit":"The calculation repeats one ordered cell indefinitely."},"plasma":{"question":"When does a growing displacement start to fade?","change":"Move the gain in this one-variable example across 1.","read":"A negative growth rate means the displacement decays.","cue":"At a gain of 1 the curve lies flat along the starting level.","limit":"This analogy omits geometry and delays and gives no machine settings."},"electrical":{"question":"Why does a capacitor charge more slowly over time?","change":"Advance time after switching on a 5 V supply.","read":"The capacitor voltage rises as the voltage across the resistor falls.","cue":"Compare the rise over the first and last 10 ms.","limit":"The supply switches instantly and the capacitor has no leakage."},"magnetism":{"question":"What tightens the helix of a moving charge?","change":"Double the magnetic field from 1 T to 2 T.","read":"The radius of each turn halves at the same transverse speed.","cue":"Compare the height of the loops. The drawing rescales their length.","limit":"The charge moves in a uniform field without collisions."},"optics":{"question":"When does light stop escaping the glass?","change":"Raise the angle from the normal through 41° and 42°.","read":"The percentage shows how much s-polarized light returns to the glass.","cue":"The ray in air skims the boundary, then disappears.","limit":"The model treats one flat interface without absorption or scattering."},"photonics":{"question":"Where does light from a single slit cancel out?","change":"Move the marker from the center toward either edge.","read":"Intensity is the brightness relative to the central peak.","cue":"At −1 and 1 the curve touches zero above the first dark bands.","limit":"The slit is evenly lit and the detector is far away."},"energy":{"question":"How much heat could become useful work?","change":"Raise the hot bath temperature while the cold bath stays at 300 K.","read":"Efficiency caps the share of incoming heat converted to work.","cue":"At 300 K the pressure–volume loop collapses to a single curve.","limit":"This upper bound assumes a reversible cycle."},"robotics":{"question":"Can a folded arm reach its own shoulder?","change":"Bend the elbow from full extension to 180°.","read":"The two unequal links leave a minimum reach of 0.25 m.","cue":"The tip’s circle shrinks to the edge of the central hole.","limit":"The planar joints turn freely without collisions or loads."},"control":{"question":"How far will the response overshoot its target?","change":"Increase damping toward the critical ratio of 1.","read":"Overshoot measures the first peak’s excess as a percentage of the step.","cue":"Watch the crest drop toward the horizontal target at 1.","limit":"This second-order model has no delay or saturation."},"dynamics":{"question":"What makes two opposing pendulums swing faster?","change":"Stiffen the spring linking the pivots.","read":"The angular frequency rises as the spring adds restoring torque.","cue":"Both bobs move inward together, then apart.","limit":"The pendulums are identical and swing through small angles."},"geometry":{"question":"Where does a tilted rotation carry a point?","change":"Turn the point about the axis marked (1, 2, 2).","read":"The signed x coordinate reaches its minimum at 180°.","cue":"Follow the highlighted arc back to its start at 360°.","limit":"This formula fixes the axis and puts the pivot at the origin."},"estimation":{"question":"How much should one range reading count?","change":"Vary the noise variance of a 12 m reading.","read":"The updated standard deviation measures the remaining uncertainty.","cue":"With less noise the peak narrows and moves toward 12 m.","limit":"The prior and measurement noise are independent and Gaussian."},"learning":{"question":"Can a stronger correction miss the target?","change":"Move the gain past 10 s⁻¹ for a single 0.1 s step.","read":"Noise leaves a minimum expected squared error of 0.0004 m².","cue":"Compare the equal heights at gains of 5 and 15.","limit":"This one-step calculation contains no policy training."},"probability":{"question":"Could a particle cross a line and come back?","change":"Give the particle more time to reach a barrier 1 m away.","read":"The chance of a hit includes paths that have already returned.","cue":"Trace the marker across to the percentage axis at 1 s, then 4 s.","limit":"Motion is continuous along one line with no drift."},"computation":{"question":"Can a numerical step add energy?","change":"Advance both oscillator calculations by the same number of steps.","read":"A ratio above 1 means forward Euler has added energy.","cue":"One path spirals outward while the other stays near the reference circle.","limit":"The exact ratio applies to this linear oscillator in real arithmetic."},"optimization":{"question":"When does a bigger step take you farther away?","change":"Raise the gradient step size through 0.4.","read":"A spectral radius above 1 means error grows along at least one axis.","cue":"Watch the steps zigzag ever farther across the center of the bowl.","limit":"The calculation uses exact gradients and one fixed step size."},"differential":{"question":"Which signal dominates after five seconds?","change":"Advance time for two signals that both start at 1.","read":"The value gives the fraction of the slower signal still present.","cue":"At 5 s compare the two dots on the same vertical line.","limit":"The signals decay independently with no external input."},"signals":{"question":"Can 200 Hz and 800 Hz look identical?","change":"Switch between those tones at 1,000 samples per second.","read":"Both sets of samples give the same alias frequency of 200 Hz.","cue":"At 800 Hz both curves pass through every sample dot.","limit":"The samples alone cannot identify the original tone."},"verification":{"question":"How quickly does a reachable interval shrink?","change":"Repeat the rule that halves each value and adds 1.","read":"Each update halves the gap between the extreme reachable values.","cue":"The left endpoint moves inward while the right stays at 2.","limit":"This arithmetic example checks one rule and runs no proof assistant."},"quantum":{"question":"What does one more node cost in energy?","change":"Step through the states of a particle in a box.","read":"Energy rises from 1 to 4 to 9 times the ground-state energy.","cue":"Count the interior zeros between the peaks of probability density.","limit":"Infinitely high walls rule out tunneling."},"solidstate":{"question":"Where does the frequency curve flatten?","change":"Move the wave vector toward the edge at π/a.","read":"A flatter slope means the wave’s group velocity is closer to zero.","cue":"Compare the solid curve with its dashed tangent near the origin.","limit":"Each cell holds one atom coupled only to its nearest neighbors."},"statmech":{"question":"Which speed is most common in a hotter gas?","change":"Heat the gas from 300 K to 900 K.","read":"The most likely speed is the position of the distribution’s peak.","cue":"The peak moves right and broadens relative to the dashed 300 K curve.","limit":"The gas is classical and in thermal equilibrium."},"relativity":{"question":"How long is one tick on a moving clock?","change":"Set the clock’s speed as a fraction of the speed of light.","read":"For a 1 µs tick, the Lorentz factor gives the lab time in microseconds.","cue":"The light path tilts farther from vertical as the clock speeds up.","limit":"Both frames move uniformly and gravity is absent."},"earth":{"question":"How far apart will two seismic waves arrive?","change":"Move the receiver from 100 km to 200 km away.","read":"Doubling the distance doubles the delay from the P wave to the S wave.","cue":"Watch the faster front pass the receiver before the slower one arrives.","limit":"Both waves follow the same straight path at fixed speeds."},"climate":{"question":"What happens when a planet reflects more light?","change":"Increase albedo, the fraction of sunlight reflected.","read":"Less absorbed sunlight lowers the temperature needed for heat balance.","cue":"The reflected arrow lengthens as the outgoing heat arrows shrink.","limit":"This effective radiating temperature assumes a sphere with no atmosphere."}};
  const diagrams = new Set('materials contact thermo granular electrical photonics geometry estimation learning probability computation differential signals verification quantum solidstate statmech'.split(' '));
  let current,topic,value,cssW=0,cssH=0,active=false,raf,clock=0,last=0;
  let running=!reduced.matches, sweeping=false, phase=0;
  const values=new Map(), visited=new Map();
  const plays=()=>diagrams.has(current)?sweeping:running;
  function render(){
    const reading=drawLab(ctx,current,value,clock,cssW,cssH);
    const formatted=number(reading,topic.result.unit);
    if(el('study-reading').textContent!==formatted)el('study-reading').textContent=formatted;
  }
  function animate(t){
    raf=null;
    if(!plays()||!active||document.hidden||!current||el('directory').open)return;
    const dt=last?Math.max(0,Math.min((t-last)*.001,.08)):0;
    clock+=dt;last=t;
    if(sweeping){
      const {min,max}=topic.parameter;
      phase=(phase+dt/6)%2;
      dial.valueAsNumber=min+(1-Math.abs(phase-1))*(max-min);
      if(dial.valueAsNumber!==value) change(false);
    }else render();
    raf=requestAnimationFrame(animate);
  }
  function schedule(){
    if(raf)cancelAnimationFrame(raf);raf=null;last=0;
    const play=el('study-play'), sweep=diagrams.has(current);
    play.textContent=plays()?'Pause':'Play';
    play.dataset.playing=String(plays());
    play.setAttribute('aria-label',play.textContent+(sweep?' parameter sweep':' illustration'));
    el('study-mode').textContent=sweep?'Parameter sweep':'Time rescaled';
    if(plays()&&active&&!document.hidden&&current&&!el('directory').open)raf=requestAnimationFrame(animate);
  }
  function change(manual=true){
    if(manual&&sweeping){sweeping=false;schedule()}
    value=dial.valueAsNumber;
    if(manual)values.set(current,value);
    const formatted=number(value,topic.parameter.unit,8);
    dial.setAttribute('aria-valuetext',formatted);
    el('study-value').textContent=formatted;
    render();
  }
  function resize(){
    const rect=stage.getBoundingClientRect(),scale=Math.min(2,window.devicePixelRatio||1);
    cssW=rect.width;cssH=rect.height;
    if(cssW<2||cssH<2)return;
    stage.width=Math.round(cssW*scale);stage.height=Math.round(cssH*scale);
    ctx.setTransform(stage.width/cssW,0,0,stage.height/cssH,0,0);
    if(current)render();
  }

  function references(){
    const why=el('study-detail'), how=el('study-tasks');
    why.replaceChildren();how.replaceChildren();
    const lhs=add(why,'div'),rhs=add(why,'div');
    add(lhs,'h4','Reading the equation');
    add(lhs,'p',topic.equation,'study-math').id='study-eqn';
    add(lhs,'p',topic.abstract);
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
    add(ex,'h4','What to look for');
    add(ex,'p',questions[current].cue+' '+questions[current].limit);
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
    current=id;topic=subjects[id];sweeping=false;
    const info=questions[id],family=topic.division;
    visited.set(family,id);
    if(prev?.division!==family){
      for(const b of menu.children)b.setAttribute('aria-pressed',b.textContent===family);
      areas.replaceChildren();
      el('study-field').value=family;
      el('study-topic').replaceChildren();
      for(const slug of groups.get(family)){
        const b=add(areas,'button',subjects[slug].name);b.type='button';b.dataset.subject=slug;
        b.dataset.ordinal=ordinal(slug);
        el('study-topic').add(new Option(subjects[slug].name,slug));
        b.addEventListener('click',()=>choose(slug));
      }
    }
    for(const b of areas.children)b.setAttribute('aria-pressed',b.dataset.subject===id);
    el('study-topic').value=id;
    el('study-index').textContent=ordinal(id)+' / '+ids.length;
    el('study-title').textContent=topic.name;
    el('study-question').textContent=info.question;
    el('study-blurb').textContent=info.change;
    el('study-read').textContent=info.read;
    el('study-param').textContent=topic.parameter.label;
    el('study-measure').textContent=topic.result.label;
    el('study-python').href='guide.html#subjects/'+id;
    const href='#subject/'+id;
    el('study-link').href=href;
    stage.setAttribute('aria-label',topic.name+'. '+info.cue+' '+info.limit);
    const {min,max,step}=topic.parameter;
    Object.assign(dial,{min,max,step,value:values.get(id)??topic.parameter.value,disabled:false});
    if(prev!==topic)for(const item of el('explore').querySelectorAll('details[open]'))item.open=false;
    clock=0;change();references();schedule();
    el('explore').dataset.selected=id;
    if(write)history.replaceState(null,'',href);
  }
  for(const [id,s] of Object.entries(subjects)){
    if(!groups.has(s.division))groups.set(s.division,[]);
    groups.get(s.division).push(id);
  }
  for(const [name,slugs] of groups){
    el('study-field').add(new Option(name,name));
    const b=add(menu,'button',name);b.type='button';
    b.addEventListener('click',()=>choose(visited.get(name)??slugs[0]));
  }
  el('study-field').onchange=e=>choose(visited.get(e.target.value)??groups.get(e.target.value)[0]);
  el('study-topic').onchange=e=>choose(e.target.value);
  function advance(n){choose(ids[(ids.indexOf(current)+n+ids.length)%ids.length])}
  el('study-next').onclick=()=>advance(1);
  el('study-prev').onclick=()=>advance(-1);
  el('study-reset').onclick=()=>{
    clock=0;dial.value=topic.parameter.value;change();schedule();
  };
  const panel=el('directory'), query=el('directory-query'), directory=el('directory-list');
  function listSubjects(){
    directory.replaceChildren();
    const words=query.value.toLocaleLowerCase().trim().split(/\s+/);
    for(const [name,slugs] of groups){
      const visible=slugs.filter(id=>{
        const s=subjects[id],info=questions[id];
        const corpus=[name,s.name,s.abstract,s.parameter.label,s.result.label,info.question,info.change].join(' ').toLocaleLowerCase();
        return words.every(w=>corpus.includes(w));
      });
      if(!visible.length)continue;
      const group=add(directory,'div',null,'directory-groups');
      add(group,'h4',name);
      for(const id of visible){
        const item=add(group,'button',subjects[id].name);item.type='button';
        item.dataset.subject=id;item.title=questions[id].question;
        if(current===id)item.setAttribute('aria-current','true');
        item.onclick=()=>{choose(id);panel.close();(areas.offsetWidth?areas.querySelector('[aria-pressed=true]'):el('study-topic')).focus({preventScroll:true})};
      }
    }
    el('directory-empty').hidden=!!directory.childElementCount;
  }
  el('directory-open').onclick=()=>{query.value='';listSubjects();panel.showModal();schedule();query.focus()};
  el('directory-close').onclick=()=>panel.close();
  panel.addEventListener('close',schedule);
  panel.addEventListener('click',e=>{
    if(e.target!==panel)return;
    const r=panel.getBoundingClientRect();
    if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)panel.close();
  });
  query.oninput=listSubjects;
  query.onkeydown=e=>{
    if(e.key==='Enter'&&!e.isComposing){e.preventDefault();directory.querySelector('button')?.click()}
  };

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
  el('study-play').onclick=()=>{
    if(diagrams.has(current)){
      const {min,max}=topic.parameter;
      sweeping=!sweeping;
      if(sweeping)phase=(value-min)/(max-min);
      else values.set(current,value);
    }else running=!running;
    schedule();
  };
  dial.addEventListener('input',()=>change());
  dial.addEventListener('pointerdown',()=>{if(sweeping){sweeping=false;values.set(current,value);schedule()}});
  reduced.addEventListener('change',()=>{running=!reduced.matches;sweeping=false;schedule()});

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
