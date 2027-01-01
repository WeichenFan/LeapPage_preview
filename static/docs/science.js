import {sample,table,details} from './shared.js';

const rev='5c38a5c9bb00102808a7417f1770bfc634d513b9';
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

const foundations=new Set(["dynamics.impulse_work","chemistry.isotope_mean","biology.area_density","dynamics.damping_power","chemistry.partial_pressure","biology.mixture_variance","uncertainty.spectral_variance","chemistry.reversible_pair","biology.mean_contrast"]);
const methods=[
  ["dynamics.impulse_work","Impulse and kinetic work","Science.ImpulseLedger","Mass m in kg, signed initial velocity u in m/s, force F in N and time h in s. J = F h, v = u + J/m, W = J (u+v)/2. Constant net force in one dimension. Excludes variable mass and contact impulse estimation."],
  ["chemistry.isotope_mean","Binary isotope mass","Science.BinaryMoments","Two isotope masses a, b in u and the first isotope atom fraction p. M = p a + (1−p)b. Two isotopes only. A sample mean does not establish a standard atomic weight."],
  ["biology.area_density","Density from surveyed area","Science.CategoryCounts","Nonnegative aggregate count estimate n and two disjoint sampled areas a, b in m². D = n/(a+b). Use equal detection and compatible count definitions. Does not correct sampling bias or infer a mechanism."],
  ["dynamics.damping_power","Power of viscous damping","Science.DampedMotion","Damping coefficient b in kg/s and signed velocity v in m/s. F = −b v, P = F v. Instantaneous contribution of a single linear damper. No integrator or full energy trajectory."],
  ["chemistry.partial_pressure","Partial pressures of an ideal gas pair","Science.IdealMixture","Amounts a, b in mol, supplied positive RT in J/mol and common volume V in m³. p₁ = a RT/V, p₂ = b RT/V, p = p₁+p₂. Common absolute temperature. RT is supplied in SI. Excludes nonideal interactions and gauge pressure."],
  ["biology.mixture_variance","Two-group population variance","Science.BinaryMoments","Aggregate means a, b in s, population variances x, y in s² and first-group share p. μ = p a + (1−p)b, V = p x + (1−p)y + p(1−p)(a−b)². Mixture moments on the same scale. Group variances are population moments."],
  ["uncertainty.spectral_variance","Two-level spectral moments","Science.BinaryMoments","Two eigenvalues a, b in one declared unit and probability p of the first outcome. μ = p a + (1−p)b, V = p(1−p)(a−b)². Input probabilities are supplied. This does not diagonalize an operator or prepare a state."],
  ["chemistry.reversible_pair","Implicit reversible exchange","Science.ReversibleExchange","Initial amounts A, B in mol, forward and reverse rates a, b in 1/s and duration h in s. A′ = (A + h b(A+B))/(1+h(a+b)), B′ = (B + h a(A+B))/(1+h(a+b)). One backward Euler step for a closed pair with constant rates. Stability does not give a small discretization error."],
  ["biology.mean_contrast","Uncertainty of a difference of means","Science.CovarianceBounds","Variances x, y in s², effective sizes n, m and covariance c of the two means in s². V = x/n + y/m − 2c, c² n m ≤ x y. Marginal mean variances must be x/n and y/m. Overlap counts alone do not determine covariance. The determinant guard is rounded on device."],
  ["thermal.heated_cells","Heat in three cells","Science.ThermalBalance","Solve the backward Euler balance with three prescribed cell energies. Each capacity and conductance is one in SI units."],
  ["thermal.radiation","Radiative heat exchange","Science.Radiation","Transfer h k (T₁⁴ − T₂⁴) between bodies. The time-step guard limits temperature crossing in the exact model."],
  ["circuits.charge_jump","Capacitance change","Science.Capacitor","Hold charge Q fixed. The final voltage is Q/C₂ and the energy change is Q²(1/C₂ − 1/C₁)/2."],
  ["acoustics.phasor_transfer","Two layers with phase components","Science.AcousticTransfer","Supply the real and imaginary parts of two phase factors. For (c,s) and (d,t), signed intensity scales by (c² + s²)(d² + t²). The kernel bound starts at these inputs."],
  ["acoustics.transfer","Two layers with angles","Science.AcousticTransfer","The exact trigonometric model preserves signed intensity. The floating-point model lacks a bound for device sine and cosine."],
  ["chemistry.inventory","Balanced inventory","Chemistry.Extent","Apply four simultaneous reaction extents to seven amounts. Each column conserves the specified element and charge totals."],
  ["chemistry.shared_reactant","Shared reactant","Chemistry.SharedReactant","For withdrawals x and y from r mol, check the combined budget x + y ≤ r. Checking each withdrawal separately can overspend."],
  ["chemistry.decay_split","Split decay step","Chemistry.Decay","Compare two backward Euler factors with one longer step. For positive durations and rate k, splitting gives a smaller remaining fraction."],
  ["chemistry.dilution","Changing volume","Chemistry.Dilution","Update amounts by the column (−1, 2, −1), then divide by the final volume. Solvent changes the volume."],
  ["chemistry.quotient","Reaction quotient","Chemistry.Equilibrium","Evaluate the dimensionless ideal quotient for A + B ⇌ C at a supplied extent. The extent is an input."],
  ["biology.clock_duration","Clock alignment","Science.PairedMeasurement","Convert two ordered ticks to a signed duration using a common slope and the difference of the two clock offsets."],
  ["biology.baseline_variance","Shared baseline","Science.PairedMeasurement","A shared baseline cancels in a difference. Two uncorrelated copies add twice the baseline variance under the stated covariance assumptions."],
  ["biology.weighted_delay","Weighted deletion","Science.WeightedDelay","Compare a retained mean with the combined mean obtained from both group weights. Marginal counts alone cannot supply the paired means."],
  ["biology.window_contrast","Matched windows","Science.PairedMeasurement","Subtract two endpoint changes. First check the population, endpoints, units, clock and window with contrast_inputs. The graph receives only the four times."]
];
const methodURL=key=>'#science/'+key;
const partial='acoustics.transfer';
function methodsPage(header,sub){
  const item=methods.find(row=>row[0]===sub);
  const description=header('LeapCore','Physics, chemistry and biology',
    item?item[1]:'Check a scientific method',
    item?item[3]:'Choose a calculation to inspect the equation, generate the Lean check and test the compiled GPU kernel on its examples.');
  const index=table(['Method','KernelIR key','Verification'],methods.map(([key,name])=>[
    `<a href="${methodURL(key)}">${name}</a>`,`<code>${key}</code>`,
    key===partial?'Rounding open¹':'Lean + GPU'
  ]));
  const list=`<section><h3>Method index</h3>
    <p>${link('docs/science_foundations.md','Compare two populations with the same mean and variance')} · ${link('docs/science_sources.md','Course references and textbook credits')}</p>
    ${index}
    <p>Lean + GPU covers the one-step graph, guards, declared identities, rounding bounds, PTX and finite device examples. These checks assume the stated floating-point model and faithful driver translation.</p>
    <p>¹ The angle interface has a checked real equation and device examples. Its rounding proof remains open. For a checked kernel using supplied components, see <a href="#science/acoustics.phasor_transfer">phase components</a>.</p>
    <p>The biology entries operate on aggregate measurements. They cannot establish a causal mechanism or recover unobserved pairing.</p>
    <p><a href="#science">Return to the exchange tutorial</a> · ${link('docs/adding_methods.md','Add a method')}</p></section>`;
  if(!item)return description+list;
  const [key,,module]=item;
  const checkGraph=`python -m leapcore.kernelir show ${key} --view kernelir
python -m leapcore.kernelir show ${key} --view cuda
(cd lean && lake build LeapLib.Compiler.KernelIRRefinement LeapLib.${module})
python -m tests.core.science_proof ${key} > MethodCheck.lean
(cd lean && lake env lean ../MethodCheck.lean)`;
  const run=`python -m leapcore.kernelir verify ${key} --fresh --device-cases`;
  const gpu=key===partial?
    `<p>The strict check below is expected to stop before launch. To supply phase components directly, use <a href="#science/acoustics.phasor_transfer">acoustics.phasor_transfer</a>. Include upstream trigonometric error separately.</p>`:
    `<p>With CUDA and CuPy available, run one step. The check requires a Lean proof and matching compiled PTX. It then compares the valid rows with the CPU graph and checks that one out-of-range row is rejected.</p>`;
  return description+`<section><nav class="mini-nav"><a href="#science/methods">All methods</a>
    ${link('leapcore/methods/'+key.replace('.','/')+'.py','KernelIR builder')}
    ${link('lean/LeapLib/'+module.replace('.','/')+'.lean','Lean equations')}
    ${link(foundations.has(key)?'docs/science_foundations.md':'docs/science_methods.md','Input order and units')}</nav>
    <h3>Inspect the calculation</h3>
    <p>Run from the repository root with the pinned Lean toolchain and Mathlib. GitHub links require repository access.</p>
    ${details('Install this revision',sample('Shell',setup))}
    ${sample('Shell',checkGraph)}
    <h3>Check the compiled step</h3>${gpu}${sample('Shell',run)}
    <p>On success, <code>one_step</code> gives an absolute error bound for each state. <code>bit_matches</code> counts equal FP64 bit patterns on the examples. The comparison uses absolute and relative tolerances of 10⁻¹³.</p>
    <p>A floating-point guard can pass near an exact boundary. For example, 1 + 2⁻⁵⁴ rounds to 1 in binary64. With 1 mol available, taking 1 and then 2⁻⁵⁴ leaves a negative remainder. Check the exact inequality or include a rounding margin when that distinction matters.</p>
    </section>`+list;
}

export function science(header,sub){
  if(sub)return methodsPage(header,sub);
  return header('LeapCore','Physics, chemistry and biology','One exchange equation, three models',
    'A hot body cools as its neighbor warms. The same equation describes two concentrations or two state probabilities when the rates in both directions agree. Try one second of exchange, then check what the model conserves.')+
  `<section><nav class="mini-nav"><a href="#science/methods">Browse scientific methods</a><a href="#science/chemistry.inventory">Check a GPU kernel in Lean</a></nav><h3>Run one step</h3>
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
  if(!input)return;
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
