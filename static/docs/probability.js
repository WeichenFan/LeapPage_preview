import {$,sample,linked,table,details} from './shared.js';

const gapCode="from leapcore.sets.box_share import union_share\n\nfor g in (30, 31):\n    both = [(30 - g, {\"u\": -2, \"v\": s}, True) for s in (-2, 2)]\n    either = [[(g - 30, {\"u\": 2, \"v\": -s}, False)] for s in (-2, 2)]\n    for label, axes in ((\"u and v\", None), (\"u only\", {\"u\"})):\n        lo = 1 - union_share(either, axes)\n        hi = union_share([both], axes)\n        print(f\"{g} mm, uniform {label}: [{lo}, {hi}]\")";
const gapOutput="30 mm, uniform u and v: [1/4, 1/4]\n30 mm, uniform u only: [0, 1/2]\n31 mm, uniform u and v: [1/16, 1/16]\n31 mm, uniform u only: [0, 1/4]";
const rectangle=(a,b,style)=>'<rect x="'+(135+86*a)+'" y="15" width="'+86*(b-a)+'" height="172" fill="'+style+'"/>';
function region(d,known) {
  if(!known){
    const divider=Math.max(-1,d-1);
    return rectangle(-1,divider,'var(--accent)')+rectangle(divider,d,'url(#gap-hatch)');
  }
  const vertices=d<=0?[[-1,-1-d],[d,0],[-1,1+d]]:[[-1,-1],[d-1,-1],[d,0],[d-1,1],[-1,1]];
  return '<polygon fill="var(--accent)" fill-opacity=".76" points="'+vertices.map(([x,y])=>[135+86*x,101-86*y].join(',')).join(' ')+'"/>';
}
export function gripperGaps(header){
  return header('Simulation','LeapCore · probability','What changes when each finger closes by 1 mm?',
    'At a nominal distance of 31 mm, the chance that both fingers lie within 30 mm of the centre plane is 1 in 16 under the model below. Move each finger 1 mm closer and the chance rises to 1 in 4.')+
  `<figure class="gap-figure">
    <div class="gap-body">
      <div class="gap-ctrl">
        <label for="gap-mean">Distance per finger <strong id="gap-mm"></strong></label>
        <input id="gap-mean" aria-describedby="gap-how" type="range" min="28" max="32" step=".25" value="31">
        <div class="gap-axis" aria-hidden="true"><span>28</span><span>30</span><span>32 mm</span></div>
        <label for="gap-law">Known input distributions</label>
        <select id="gap-law"><option value="both">Both uniform and independent</option><option value="one">Opening uniform, offset unknown</option></select>
        <div class="gap-read"><span>Probability of passing both tests</span><output id="gap-result" for="gap-mean gap-law"></output></div>
      </div>
      <svg viewBox="0 0 257 230" role="img" aria-labelledby="gap-plot-title gap-plot-text">
        <title id="gap-plot-title">How opening and offset change the result</title>
        <desc id="gap-plot-text"></desc>
        <defs><pattern id="gap-hatch" width="6" height="6" patternUnits="userSpaceOnUse"><path d="M-1 1L1 -1M0 6L6 0M5 7L7 5" stroke="var(--accent)" stroke-width="1.5"/></pattern></defs>
        <g id="gap-region"></g>
        <path d="M49 101H221M135 15V187" stroke="var(--doc-trace)" stroke-dasharray="3 4"/>
        <path fill="none" stroke="currentColor" d="M49 15H221V187H49Z"/>
        <g fill="currentColor" text-anchor="middle" font-size="11">
          <text x="35" y="19">1</text><text x="35" y="105">0</text><text x="35" y="190">−1</text>
          <text x="49" y="202">−1</text><text x="135" y="202">0</text><text x="221" y="202">1</text>
          <text x="135" y="221">Opening error, u</text><text transform="translate(14 101) rotate(-90)">Sideways offset, v</text>
        </g>
      </svg>
    </div>
    <figcaption id="gap-how"></figcaption>
  </figure>
  <section><h3>Describe the two errors</h3>
  <p>In the LeapSim drawer example, the action <code>[0, 0, 0, -0.1]</code> reduces each finger’s target by 1 mm when the drive has room to move. The target span shrinks from 62 to 60 mm. For this calculation, take a single instant and call the nominal distance from one face to the centre plane <i>g</i>.</p>
  <p>Let <i>u</i> open the two fingers together and <i>v</i> shift the pair sideways. Each varies from −1 to 1. In millimetres the two distances are <b>g + 2(u + v)</b> and <b>g + 2(u − v)</b>. We chose these errors to illustrate the geometry.</p>
  <p>Both distances must be strictly below 30 mm. Equivalently, <b>u + |v| &lt; (30 − g) / 2</b>. For two independent uniform inputs the probability is the fraction of the square that passes.</p></section>
  <section><h3>Compute both bounds on CPU</h3>
  <p>After <a href="#setup">installation</a>, run the code below. A tuple <code>(c, a, True)</code> tests whether <code>c + a·z &gt; 0</code>. The two tests in one group must both pass. Two separate groups capture either failure, including equality.</p>
  ${sample('Python',gapCode,'py')}${sample('Expected output',gapOutput,'out')}</section>
  <div class="interpret"><section><h3>Why does the probability quadruple?</h3><p>At 31 mm the triangle has base 1 and height ½. At 30 mm both double, so the area grows by a factor of four.</p></section>
  <section><h3>What if the offset is unknown?</h3><p>At 30 mm an offset of zero lets every negative <i>u</i> pass. An offset of 1 prevents every pass. The interval from 0 to ½ covers those input laws. It has no statistical confidence level.</p></section></div>
  <p>This test describes geometry at one instant. It cannot tell you whether the fingers exert enough force to lift an object or complete a drawer task.</p>
  <section><h3>Continue</h3><div class="mini-nav">${linked(['leapcore.sets.box_share.union_share'])}<a href="#robotics">Control a robot arm</a><a href="#state-checks">Check a state value</a></div></section>`;
}
const pct=x=>Number((100*x).toFixed(6))+'%';
export function wireGaps(){
  const distance=$('gap-mean'),law=$('gap-law');
  function draw(){
    const g=Number(distance.value), d=(30-g)/2,known=law.value==='both';
    const p=d<=0?(1+d)**2/4:.25+d/2;
    const result=known?pct(p):pct(Math.max(0,d/2))+' – '+pct((1+d)/2);
    $('gap-mm').textContent=g.toFixed(2)+' mm';
    distance.setAttribute('aria-valuetext',g.toFixed(2)+' millimetres');
    $('gap-result').textContent=result;
    $('gap-region').innerHTML=region(d,known);
    const desc=known?'The red area shows every pair that passes. The whole square represents all possible pairs.':'Solid red marks openings that pass at every offset. Hatched openings pass at some offsets. Only the horizontal width counts.';
    $('gap-plot-text').textContent='At '+g+' mm the result is '+result+'. '+desc;
    $('gap-how').textContent=desc;
  }
  distance.addEventListener('input',draw);
  law.addEventListener('change',draw);
  draw();
}

const ohm="from leapsim.agentic import registry\n\nheater = registry.load(\"ohmic_heater\")\npulse = {\"resistance\": 4.0, \"duration\": 0.25, \"current\": -3.0}\nresult = heater.guarded(pulse, backend=\"cpu\", numerical=True)\nif not result[\"ok\"]:\n    raise ValueError(result[\"reason\"])\nprint(tuple(result[\"state\"][k] for k in (\"drop\", \"power\", \"work\")))";
const outside="outside = heater.guarded(dict(pulse, current=11.0),\n                         backend=\"cpu\", numerical=True)\nprint(outside[\"status\"], outside[\"numerical\"][\"status\"])\nassert not outside[\"ok\"]\nassert outside[\"state\"] is None and outside[\"flags\"] is None";
const grasp="from leapsim.agentic import registry\n\ngrasp = registry.load(\"eccentric_grasp_torsional_slip\")\nrow = dict(\n    F_grip=15.160218878899581, F_tang=10.571949279713884,\n    I_obj=0.03135739017484017, c_rot=0.007303348688359836,\n    c_stick=22.14197916713746, dt=0.01536733857064782,\n    grasp_drooped=0, mu_pad=0.6973480636502036,\n    omega_obj=2.9715937719802046, phi_obj=-0.30613361369129977,\n    r_patch=0.024606918724163592, tau_ext=0.08968917515297684,\n)\nevents = grasp.guarded(row, backend=\"cpu\")\nvalues = grasp.guarded(row, backend=\"cpu\", numerical=True)\nprint(events[\"ok\"], values[\"status\"], values[\"state\"])";
export function stateChecks(header){
  return header('Reference','LeapSim · registered laws','When can you use a computed value?',
    'Two calculations can agree that an event occurred and still disagree about the force or energy. Check the values before passing them to a controller or another law.')+
  `<section><h3>1. Check a pulse of current</h3>
  <p>Pass −3 A through a 4 Ω resistor for 0.25 s. Under the passive sign convention the voltage drop is −12 V. The resistor dissipates 36 W and receives 9 J. You can use this example on CPU after <a href="#setup">installation</a>.</p>
  ${sample('Python',ohm,'py')}${sample('Expected output · V, W, J','(-12.0, 36.0, 9.0)','out')}</section>
  <section><h3>2. Try a request outside the model</h3>
  <p>The registered example covers current from −10 A to 10 A. In the same Python session, try 11 A. The guard stops at the range check and leaves the numerical comparison unrun.</p>
  ${sample('Python · continue above',outside,'py')}${sample('Expected output','refused not_run','out')}</section>
  <section><h3>3. Check a grasp close to slipping</h3>
  <p>Near the friction limit, two calculations can produce the same slip decision. In this regression case, the holding torque, friction torque and dissipated power miss the numerical tolerance. You can reproduce the difference with the same inputs for both checks.</p>
  ${details('Run the grasp example',sample('Python',grasp,'py')+sample('Expected output','True disagreed None','out'))}
  ${table(['Result','What to do'],[
    ['<code>agreed</code>','Use the state only if <code>ok</code> is true and you requested the checks your task needs.'],
    ['<code>refused</code>','Read the reason and check the input range and units.'],
    ['<code>disagreed</code>','Inspect <code>frames[i].numerical</code> before using any later step.'],
    ['<code>ambiguous</code>','Keep the case unresolved. Check how each input was recorded.']
  ])}</section>
  <section><h3>What the guard checks</h3><p>By default the guard checks event decisions and ranges. On GPU it also checks agreement with CPU execution. With <code>numerical=True</code>, each step starts from its actual floating-point state. The guard compares continuous outputs with independently evaluated targets and requires exact agreement on flags.</p>
  <p>For a rounded target <i>y</i>, the absolute tolerance is <code>1e−10 + 1e−8 × |y|</code>. The comparison uses the binary inputs, their shortest decimal forms and any supplied decimal readings. Pass the original readings with <code>decimals=</code> if the way an input was recorded matters.</p>
  <p>A passed check applies to that step at that input. It gives no bound on accumulated error, other inputs or agreement with a physical measurement.</p></section>
  <section><h3>Continue</h3><div class="mini-nav">${linked(['leapsim.agentic.registry.Entry.guarded','leapsim.agentic.shared_error.audit'])}<a href="#law-studies">Explore the physical laws</a></div></section>`;
}
