import {sample,table,details} from './shared.js';

const rev='0c2f9843accf0c9dd2571bb75e9a6e73dec9224a';
const link=(file,label)=>`<a href="https://github.com/WeichenFan/LeanSim/blob/${rev}/${file}">${label}</a>`;
const proof=(name,label=name)=>link('lean/LeapLib/Science/'+name+'.lean',label);
const setup=`git clone https://github.com/WeichenFan/LeanSim.git
cd LeanSim
git checkout --detach ${rev}
python -m venv .venv
. .venv/bin/activate
python -m pip install -e .`;
const solve=`import numpy as np
from leapcore.science import physics, chemistry, biology

temp = physics.heat_step(
    [300, 340], conductance_W_per_K=2, capacity_J_per_K=4, dt_s=1
)
conc = chemistry.concentration_step([3, 1], rate_per_s=0.5, dt_s=1)
prob = biology.occupancy_step([1, 0], rate_per_s=0.5, dt_s=1)

np.testing.assert_allclose(temp, [310, 330])
np.testing.assert_allclose(conc, [2.5, 1.5])
np.testing.assert_allclose(prob, [0.75, 0.25])`;
const amounts=`from fractions import Fraction
import numpy as np
from leapcore.chemistry import Species, advance
from leapcore.science import chemistry

# Both labels carry one carbon atom. The common volume is 2 m³.
labels = {key: Species((("C", 1),)) for key in ("A", "B")}
transfer = {"net": {"A": -1, "B": 1}}
start = {"A": 3, "B": 1}
c = chemistry.concentration_step([1.5, 0.5], rate_per_s=0.5, dt_s=1)

end = advance(labels, start, transfer, {"net": Fraction(1, 2)})
assert end == {"A": Fraction(5, 2), "B": Fraction(3, 2)}
np.testing.assert_allclose(2 * c, [float(end["A"]), float(end["B"])])`;
const check=`PYTHONPATH=. python -m unittest tests.core.test_science_exchange tests.core.test_science_inventory
(cd lean && lake build LeapLib.Science.ExchangeInventory LeapLib.Compiler.KernelIRRefinement)
PYTHONPATH=. python tests/core/exchange_proof.py > lean/ExchangeCheck.lean
(cd lean && lake env lean ExchangeCheck.lean)`;

export function science(header){
  return header('LeapCore','Physics, chemistry and biology','One exchange equation, three models',
    'A hot body cools as its neighbor warms. The same equation describes two concentrations or two state probabilities when the rates in both directions agree. Try one second of exchange, then check what the model conserves.')+
  `<section><h3>Run one step</h3>
  <p>You can explore the time step here and inspect the <a href="equations.html#linear.elimination">two-row solver</a> without installing anything. To open the GitHub source links or clone LeanSim, sign in with an account that has repository access.</p>
  <p>The Python examples use ${link('docs/science_exchange.md','LeanSim revision '+rev.slice(0,7))} on Linux with Python 3.10 or newer.</p>
  ${details('Install this revision',sample('Shell',setup))}
  ${sample('Python',solve,'py')}
  ${table(['Model','Inputs','Conserved in the model'],[
    [link('leapcore/science/physics.py','Heat'),'Equal heat capacities of 4 J/K and conductance of 2 W/K','Energy relative to a fixed reference'],
    [link('leapcore/science/chemistry.py','Concentration'),'Fixed volume, one-to-one exchange at 0.5 s⁻¹','Total concentration of 4 mol/m³'],
    [link('leapcore/science/biology.py','Occupancy'),'Two aggregate fractions, each transition at 0.5 s⁻¹','Total probability of 1']
  ])}
  <p>Inputs may contain batches of pairs with shape <code>(…, 2)</code>. Use finite, nonnegative values. For occupancy, each pair must sum to one within eight binary64 machine epsilons. Pass <code>backend="cuda"</code> with a matching CuPy installation for GPU execution. The default is <code>reference</code>.</p></section>
  <section><h3>How much of the gap remains?</h3>
  <p>For initial values <i>x</i> and <i>y</i>, the rate of change of the first is <i>k</i>(<i>y</i> − <i>x</i>). The second changes by the opposite amount. For heat, divide conductance by heat capacity to get <i>k</i>. In one backward Euler step of duration <i>h</i>, set <i>z = hk</i> and solve for <i>u</i> and <i>v</i>.</p>
  ${sample('Backward Euler','(1 + z)u − zv = x\n(1 + z)v − zu = y\n\nu + v = x + y\nu − v = (x − y) / (1 + 2z)','out')}
  <p>Each example has <i>z</i> = ½, so one step halves the gap. The registered solver accepts 0 ≤ <i>z</i> ≤ ½. Use smaller steps for longer intervals. Very small positive products that round the diagonal to one are rejected.</p>
  <figure>
  <label class="scrubber">Steps in one second <input type="range" min="0" max="6" step="1" id="science-steps" value="0" aria-describedby="science-report"><output for="science-steps" id="science-n">1</output></label>
  <div class="sheet" id="science-gap"></div>
  <figcaption id="science-report" aria-live="polite"></figcaption>
  </figure>
  <p class="small">The browser evaluates the formulas at <i>k</i> = 0.5 s⁻¹ for an initial gap of one. For <i>n</i> equal steps the remaining gap is (1 + 1/<i>n</i>)<sup>−<i>n</i></sup>. The continuous model gives exp(−1). ${proof('ExchangeTime','The Lean time bound')} covers discretization in real arithmetic. Rounding is outside that bound.</p></section>
  <section><h3>Can the total be right when the transfer is wrong?</h3>
  <p>Start with 3 and 1 mol in a common volume of 2 m³. The solver changes the first concentration by −0.25 mol/m³. Multiply by the volume to get a transfer of 0.5 mol.</p>
  ${table(['Transfer','Final amounts','Total','Step equation'],[
    ['0.50 mol','2.50 and 1.50 mol','4 mol','Satisfied'],
    ['0.25 mol','2.75 and 1.25 mol','4 mol','Violated']
  ],0)}
  <p>${proof('ExchangeInventory','ExchangeInventory.unit_witness')} checks both outcomes. The example below uses ${link('docs/chemical_amounts.md','exact rational amounts')} for two abstract labels with identical elemental composition.</p>
  ${details('Check the conversion in Python',sample('Python',amounts,'py'))}</section>
  <section><h3>Follow the calculation into Lean</h3>
  <p>The ${link('leapcore/science/_exchange.py','shared solver')} rescales each pair and reverses the second sign to reuse the ${link('leapcore/methods/linear/elimination.py','KernelIR elimination graph')}. The ${link('tests/core/exchange_proof.py','generated proof')} checks its input conditions and real outputs against ${proof('Exchange','the exchange equations')}. The ${link('leapcore/solvers/packed.py','packed CUDA kernel')} solves the two rows. Host packing, floating-point arithmetic and device execution have numerical tests.</p>
  <p>Explore the underlying two-row solver in the equations library. Its entries apply to the elimination step. The generated proof above adds the model-specific input and output transformations.</p>
  <nav class="mini-nav" aria-label="Two-row linear solver"><a href="equations.html#linear.elimination">Model</a><a href="equations.html#linear.elimination/kernelir">KernelIR</a><a href="equations.html#linear.elimination/gpu">GPU code</a><a href="equations.html#linear.elimination/lean">Lean proof</a></nav>
  <p>From the repository root, with the pinned Lean toolchain and Mathlib installed, run the checks below.</p>
  ${sample('Shell',check)}
  <p>These calculations assume a rate. Matching an observed change alone cannot establish a biological transition or distinguish it from a change in population composition.</p></section>
  <section><h3>Related Lean results</h3>
  ${table(['Question','What the theorem establishes'],[
    [proof('ThermalBalance','Unequal time intervals'),'In the three-cell balance, weight each average power by its own duration to recover total energy.'],
    [proof('FractureEnergy','One split or two charges?'),'A declared two-cell split with positive area and energy per area permits one surface cost. Double counting violates the balance.'],
    [proof('MinimumImage','Periodic boundaries'),'For positive box lengths, ordering the indices resolves half-box ties while preserving decisions based on squared distance.'],
    [proof('ReversibleExchange','Unequal transition rates'),'The signed rate imbalance contracts under backward Euler. This extension is a Lean result. The Python calls above require equal rates.'],
    [proof('SampleOverlap','Overlapping samples'),'Two counts from the same finite population can leave the shared count undetermined. The check returns a positive count only when both bounds agree.']
  ])}</section>`;
}

export function wireScience(){
  const input=document.getElementById('science-steps');
  function draw(){
    const n=2**Number(input.value);
    const discrete=(1+1/n)**(-n), exact=Math.exp(-1);
    const value=n+' '+(n===1?'step':'steps');
    document.getElementById('science-n').value=String(n);
    input.setAttribute('aria-valuetext',value);
    const rows=[['Backward Euler',discrete,'#a5423b'],['Continuous model',exact,'#315b67']];
    document.getElementById('science-gap').innerHTML=`<svg viewBox="0 0 500 114" role="img" aria-label="Remaining gap after ${value}. Backward Euler ${discrete.toFixed(5)}. Continuous model ${exact.toFixed(5)}.">
      ${rows.map(([label,y,color],i)=>`<g transform="translate(16 ${i*52+21})">
        <text font-size="15" fill="#202327">${label}</text>
        <text x="468" text-anchor="end" font-size="15" fill="#202327">${y.toFixed(5)}</text>
        <rect y="9" width="468" height="10" fill="#dbdad4"/>
        <rect y="9" width="${y*468}" height="10" fill="${color}"/></g>`).join('')}
    </svg>`;
    document.getElementById('science-report').textContent=
      'After '+value+', the absolute error is '+Math.abs(discrete-exact).toFixed(6)+
      '. The proven upper bound for this example is 1/'+(2*n)+' = '+(0.5/n).toFixed(7)+'.';
  }
  input.oninput=draw;
  draw();
}
