import {sample,table,details} from './shared.js';

const rev='fb26c12789e34e6ff45115889ec9dab72a7dcefc';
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
const courses=[
  ["Pre-university","Physics",["dynamics.pivot_moment","dynamics.flight_arc","dynamics.reversed_arcs","orbits.radial_work","acoustics.wave_intensity","circuits.series_energy","dynamics.field_balance","dynamics.halving_intervals","dynamics.mass_density","acoustics.phase_defect","circuits.pair_resistance","dynamics.impulse_residuals","fluids.face_loading","dynamics.pulse_impulse","dynamics.impulse_work"]],
  ["Pre-university","Chemistry",["chemistry.density_fraction","chemistry.ion_electrons","chemistry.ternary_mass","chemistry.shell_balance","chemistry.neutral_dipole","chemistry.group_counts","chemistry.aliquot_balance","chemistry.limiting_yield","chemistry.countercharge","chemistry.charge_amount","chemistry.mass_partition","chemistry.path_heat","chemistry.ligand_charge","chemistry.atom_fraction","chemistry.isotope_mean"]],
  ["Pre-university","Biology",["biology.wrapped_duration","biology.offset_duration","biology.branch_flow","biology.group_scatter","biology.ratio_interval","biology.category_partition","biology.rounded_total","biology.composition_split","biology.missing_interval","biology.window_mean","biology.area_uncertainty","biology.area_density"]],
  ["Undergraduate","Physics",["dynamics.damping_drift","circuits.flux_change","thermal.entropy_rate","elasticity.axial_work","dynamics.forced_phasor","dynamics.damping_power"]],
  ["Undergraduate","Chemistry",["chemistry.photon_wavelength","chemistry.gas_volume_change","chemistry.decay_levels","chemistry.activity_ratio","chemistry.gibbs_margin","geometry.oriented_triple","chemistry.pressure_envelope","chemistry.partial_pressure"]],
  ["Undergraduate","Biology",["biology.common_origin","biology.rounding_band","biology.stratum_estimate","biology.mixture_variance"]],
  ["Graduate","Physics",["linear.hermitian_action","fluids.shear_power","linear.mode_residual","uncertainty.spectral_redistribution","uncertainty.spectral_variance"]],
  ["Graduate","Chemistry",["chemistry.normalized_weights","chemistry.lever_fractions","chemistry.exchange_window","chemistry.split_defect","chemistry.reversible_pair"]],
  ["Graduate","Biology",["biology.equal_error_contrast","biology.sampling_gap","biology.variance_envelope","biology.covariance_interval","biology.mean_contrast"]]
];
function category(key){
  const match=courses.find(([, ,keys])=>keys.includes(key));
  if(match)return match;
  return ['',key.startsWith('biology.')?'Biology':key.startsWith('chemistry.')?'Chemistry':'Physics'];
}
const methods=[
  ["dynamics.pivot_moment","Signed moment about a pivot","Science.Torque","Force f in N and signed perpendicular arm r in m give N m. Use the signed perpendicular arm, zero for a line through the pivot.","moment = f * r","f ∈ [-32, 32], r ∈ [-8, 8]",[-32,-8]],
  ["dynamics.flight_arc","Constant-gravity flight","Science.Flight","Initial x and y in m, signed velocities v and w in m/s, gravity g in m/s² and time t in s give x and y in m. Constant downward gravity, no drag or ground collision.","horizontal = x + t * v, height = y + t * (w - g * t / 2)","x ∈ [-32, 32], y ∈ [0, 16], v ∈ [-12, 12], w ∈ [-12, 12], g ∈ [1, 15], t ∈ [0, 4]",[-32,0,-12,-12,1,0]],
  ["dynamics.reversed_arcs","Oppositely oriented arcs","Science.CircularPath","Radius r in m and successive positive and negative arc magnitudes a and b in rad give signed displacement and distance along the circle in m. The second arc reverses direction. Both magnitudes are nonnegative.","signed = r * (a - b), distance = r * (a + b)","r ∈ [1, 31], a ∈ [0, 6], b ∈ [0, 6]",[1,0,0]],
  ["orbits.radial_work","Inward work per unit mass","Science.RadialField","Field parameter mu in m³/s², outer radius r and inward travel h in m give initial acceleration in m/s² and work in J/kg. Positive inner radius for the entire displacement.","accel = mu / (r * r), work = mu * (1 / (r - h) - 1 / r)","mu ∈ [1, 31], r ∈ [5, 15], h ∈ [0, 4]",[1,5,0]],
  ["acoustics.wave_intensity","Two-wave intensity","Science.Interference","Amplitudes a and b in a shared scale and normalized coherence c give squared amplitude. Coherence is supplied directly and includes the phase effect.","intensity = (a - b)^2 + 2 * (1 + c) * a * b","a ∈ [0, 12], b ∈ [0, 12], c ∈ [-1, 1]",[0,0,-1]],
  ["circuits.series_energy","Series capacitor energy","Science.SeriesCapacitance","Capacitances a and b in F and common charge q in C give equivalent F, total V and energy in J. Fixed common charge and linear capacitors.","cap = a * b / (a + b), voltage = q / a + q / b, energy = q * voltage / 2","a ∈ [1, 15], b ∈ [1, 15], q ∈ [-8, 8]",[1,1,-8]],
  ["dynamics.field_balance","Transverse field balance","Science.CrossedFields","Charge q in C, transverse field e in V/m, signed velocity v in m/s and magnetic field b in T give N and balance speed in m/s. Perpendicular fields with a positive magnetic component. A neutral particle cannot identify velocity.","force = q * (e - v * b), balance = e / b","q ∈ [-8, 8], e ∈ [-16, 16], v ∈ [-8, 8], b ∈ [1, 7]",[-8,-16,-8,1]],
  ["dynamics.halving_intervals","Two complete half-lives","Science.HalfLife","Initial amount in mol and duration of one half-life in s give remaining amounts in mol after one and two intervals and total s. Whole intervals of a single exponential loss process.","first = amount / 2, second = first / 2, elapsed = 2 * scale","amount ∈ [0, 128], scale ∈ [1, 15]",[0,1]],
  ["dynamics.mass_density","Density in SI units","Science.Density","Mass in g and positive volume in cm³ give density in kg/m³. Single homogeneous sample or bulk density. Unit tags are checked by the caller.","density = 1000 * mass / volume","mass ∈ [0, 256], volume ∈ [1, 63]",[0,1]],
  ["acoustics.phase_defect","Residual of a matched phase pair","Science.WaveDelay","Two dimensionless input pairs (a,b) and (c,d) give their product components and squared distance from unity. Components are supplied. Phase coincidence does not determine travel time.","real = a * c - b * d, imag = b * c + a * d, defect = (real - 1)^2 + imag^2","a ∈ [-1, 1], b ∈ [-1, 1], c ∈ [-1, 1], d ∈ [-1, 1]",[-1,-1,-1,-1]],
  ["circuits.pair_resistance","Two resistor topologies","Science.ResistorPair","Two resistances in Ω and applied voltage v in V give series and parallel resistance in Ω and parallel current in A. Both branches have positive resistance with the same applied voltage.","series = a + b, parallel = a * b / series, current = v / a + v / b","a ∈ [1, 31], b ∈ [1, 31], v ∈ [-12, 12]",[1,1,-12]],
  ["dynamics.impulse_residuals","Two-body impulse residuals","Science.ImpulseLedger","Masses m,n in kg, velocities u,v and w,z in m/s, internal j and recorded external impulses a,b in N s give two residuals and their sum in N s. Internal impulse is negative on the first body. Cancellation in the total can hide errors.","first = m * (v - u) + j - a, second = n * (z - w) - j - b, total = first + second","m ∈ [1, 15], u ∈ [-8, 8], v ∈ [-8, 8], n ∈ [1, 15], w ∈ [-8, 8], z ∈ [-8, 8], j ∈ [-16, 16], a ∈ [-8, 8], b ∈ [-8, 8]",[1,-8,-8,1,-8,-8,-16,-8,-8]],
  ["fluids.face_loading","Horizontal pressure load","Science.ImmersedFace","Density in kg/m³, gravity in m/s², depth in m and area in m² give gauge pressure in Pa and force magnitude in N. Flat face at one depth, constant density and gravity. Other forces are external.","pressure = rho * g * h, force = pressure * area","rho ∈ [1, 1023], g ∈ [1, 15], h ∈ [0, 8], area ∈ [0, 4]",[1,1,0,0]],
  ["dynamics.pulse_impulse","Impulse of an unevenly sampled force","Science.PulseArea","Two durations a,b in s and three force readings x,y,z in N give impulse in N s and mean force in N. Linear interpolation on each interval, with positive durations.","impulse = (a * (x + y) + b * (y + z)) / 2, average = impulse / (a + b)","a ∈ [1, 7], b ∈ [1, 7], x ∈ [-8, 8], y ∈ [-8, 8], z ∈ [-8, 8]",[1,2,3,-1,2]],
  ["chemistry.density_fraction","Additive volume fraction","Science.DensityFraction","Low density a, high density b and bulk density rho in kg/m³ give the volume fraction of the denser constituent. Additive volumes with separated densities and a bulk value inside the interval.","fraction = (rho - a) / (b - a)","a ∈ [500, 1000], b ∈ [1500, 2000], rho ∈ [1000, 1500]",[500,1500,1000]],
  ["chemistry.ion_electrons","Electron inventory of an ion","Science.IonCharge","Atomic number and signed ionic charge in units of elementary charge give the electron count. Require integer inputs for an ion. The arithmetic is real-valued and rejects a negative count.","electrons = number - charge","number ∈ [1, 118], charge ∈ [-4, 4]",[1,1]],
  ["chemistry.ternary_mass","Three-isotope mean mass","Science.IsotopeMass","Three masses a,b,c in u and two supplied atom fractions p,q give third fraction and mean mass in u. The host checks common provenance. The graph guards the nonnegative remainder.","third = 1 - p - q, mean = c + p * (a - c) + q * (b - c)","a ∈ [1, 255], b ∈ [1, 255], c ∈ [1, 255], p ∈ [0, 1], q ∈ [0, 1]",[1,2,3,1,0]],
  ["chemistry.shell_balance","Chromium subshell bookkeeping","Science.ElectronShell","Argon core count, 3d count and 4s count give electron total and residual relative to 24. Integral counts. A zero residual cannot identify the ground configuration.","count = core + d + s, residual = count - 24","core ∈ [18, 18], d ∈ [0, 10], s ∈ [0, 2]",[18,5,1]],
  ["chemistry.neutral_dipole","Dipole of a neutral pair","Science.PointDipole","Magnitude q in elementary charges and positions (a,b,c) and (x,y,z) in nm give the three dipole components in e nm. First charge positive and second negative with equal magnitude. No charge estimation.","px = q * (a - x), py = q * (b - y), pz = q * (c - z)","q ∈ [0, 8], a ∈ [-8, 8], b ∈ [-8, 8], c ∈ [-8, 8], x ∈ [-8, 8], y ∈ [-8, 8], z ∈ [-8, 8]",[0,-8,-8,-8,-8,-8,-8]],
  ["chemistry.group_counts","Group and hydrate inventory","Science.FormulaCounts","Number of O atoms outside a group, O per group, multiplicity and water count give total O and water-derived H. Supply nonnegative integer counts after parsing. The host handles text and charge.","oxygen = base + group * copies + waters, hydrogen = 2 * waters","base ∈ [0, 24], group ∈ [0, 8], copies ∈ [1, 7], waters ∈ [0, 12]",[0,0,1,0]],
  ["chemistry.aliquot_balance","Withdrawal from a uniform mixture","Science.Aliquot","Starting amounts a,b in mol and withdrawn fractions f,g give combined withdrawn and retained mol. Separate homogeneous reservoirs with supplied fractions.","removed = f * a + g * b, retained = (1 - f) * a + (1 - g) * b","a ∈ [0, 16], b ∈ [0, 16], f ∈ [0, 1], g ∈ [0, 1]",[0,0,0,0]],
  ["chemistry.limiting_yield","Stoichiometric yield ceiling","Science.LimitingExtent","Stoichiometric coefficients a,b,p and reactant amounts x,y in mol give two budgets, maximum extent and theoretical product in mol. One specified balanced equation. The coefficient signs and atom balance are caller responsibilities.","left = x / a, right = y / b, extent = (left + right - abs(left - right)) / 2, amount = p * extent","a ∈ [1, 7], b ∈ [1, 7], p ∈ [1, 7], x ∈ [0, 16], y ∈ [0, 16]",[1,1,1,0,0]],
  ["chemistry.countercharge","Monovalent countercharge interval","Science.ChargeResidual","Lower and upper positive charge equivalents and compensating negative equivalents x in mol give the net residual interval in mol. Neutrality requires zero inside the interval. Charge alone cannot identify the species.","lower = lo - x, upper = hi - x","lo ∈ [0, 4], hi ∈ [4, 8], x ∈ [0, 12]",[0,4,0]],
  ["chemistry.charge_amount","Amount from a charge ledger","Science.Electrolysis","Current in A, duration in s, efficiency, supplied Faraday constant in C/mol and electron stoichiometry n give C and mol. Prescribed constant current and efficiency. Supply an integral electron stoichiometry.","charge = i * t, amount = charge * efficiency / (n * faraday)","i ∈ [0, 32], t ∈ [0, 60], efficiency ∈ [0, 1], faraday ∈ [96000, 97000], n ∈ [1, 7]",[0,0,0,96000,1]],
  ["chemistry.mass_partition","Saturation mass split","Science.Saturation","Available mass and fixed dissolution capacity in g give undissolved and dissolved mass in g. A prescribed saturation capacity at a fixed state. No kinetics or capacity estimation.","solid = (total - capacity + abs(total - capacity)) / 2, dissolved = total - solid","total ∈ [0, 32], capacity ∈ [0, 16]",[0,0]],
  ["chemistry.path_heat","Heat along a two-step path","Science.EnthalpyPath","Two molar enthalpy changes in kJ/mol and extent in mol give kJ/mol and kJ. State, direction, phase and common endpoint compatibility are supplied.","molar = first + last, heat = extent * molar","first ∈ [-512, 512], last ∈ [-512, 512], extent ∈ [0, 8]",[-512,-512,0]],
  ["chemistry.ligand_charge","Formal charge of two ligand groups","Science.CoordinationCharge","Metal oxidation state, two ligand multiplicities a,b and charges q,r give total ligand and complex charge in units of e. Grouped ligand identities and integral assignments are inputs.","ligands = a * q + b * r, net = metal + ligands","metal ∈ [-4, 8], a ∈ [0, 8], q ∈ [-4, 2], b ∈ [0, 8], r ∈ [-4, 2]",[-4,0,-4,0,-4]],
  ["chemistry.atom_fraction","Three-constituent atom accounting","Science.AtomMix","Amounts a,b,c in mol of formula units and atoms per unit x,y,z give total mol of atoms, first atom share and first formula-unit share. Positive integral multiplicities. Attribution is by constituent of origin.","total = a * x + b * y + c * z, first = a * x / total, formula = a / (a + b + c)","a ∈ [1, 7], b ∈ [1, 7], c ∈ [1, 7], x ∈ [1, 3], y ∈ [1, 3], z ∈ [1, 3]",[1,1,1,1,1,1]],
  ["biology.wrapped_duration","Duration across a counter rollover","Science.ClockWrap","Start and stop ticks on a 32-count clock and seconds per tick give ticks and seconds. Exactly one rollover. Supply integral readings with the stop below the start.","ticks = 32 - start + stop, duration = tick * ticks","start ∈ [16, 30], stop ∈ [0, 14], tick ∈ [1, 7]",[16,0,1]],
  ["biology.offset_duration","Offset contamination in a duration","Science.ObservationClock","Ordered endpoint times and supplied start and stop offsets in seconds give observed and corrected durations in s. Endpoints refer to the same clock scale. Unobserved offsets cannot be estimated.","observed = (stop + b) - (start + a), corrected = observed - (b - a)","start ∈ [0, 16], stop ∈ [16, 32], a ∈ [-4, 4], b ∈ [-4, 4]",[0,16,-4,-4]],
  ["biology.branch_flow","Three-resistance junction","Science.Junction","Pressure difference p in Pa and feed and branch resistances a,b,c in Pa s/m³ give node pressure in Pa and three flows in m³/s. Steady linear mathematical junction. Supply SI values before evaluation.","pressure = p * b * c / (b * c + a * (b + c)), feed = (p - pressure) / a, first = pressure / b, second = pressure / c","p ∈ [-16, 16], a ∈ [1, 7], b ∈ [1, 7], c ∈ [1, 7]",[-16,1,1,1]],
  ["biology.group_scatter","Decomposition of total scatter","Science.Scatter","Group sizes n,m, sums a,b in s and squared sums x,y in s² give within, total and between scatter in s². Nonnegative within-group scatter is checked. Supply disjoint groups and integral sizes.","within = x - a^2 / n + y - b^2 / m, total = x + y - (a + b)^2 / (n + m), between = total - within","n ∈ [2, 16], m ∈ [2, 16], a ∈ [-8, 8], b ∈ [-8, 8], x ∈ [0, 128], y ∈ [0, 128]",[2,2,0,0,0,0]],
  ["biology.ratio_interval","Interval for a ratio","Science.ScaleInterval","Ranges for a nonnegative numerator and a positive denominator in common units give dimensionless lower and upper endpoints. Each interval contains its stated value. Include rounding uncertainty before interpreting endpoints as bounds.","minimum = lo / upper, maximum = hi / lower","lo ∈ [0, 8], hi ∈ [8, 16], lower ∈ [1, 7], upper ∈ [7, 15]",[0,8,1,7]],
  ["biology.category_partition","Disjoint category shares","Science.CategoryCounts","Three disjoint aggregate counts give merged share, complement and excess share if category a is counted twice. Supply integer counts under a common partition and a positive count in the last category.","merged = (a + b) / (a + b + c), other = c / (a + b + c), duplicate = a / (a + b + c)","a ∈ [0, 16], b ∈ [0, 16], c ∈ [1, 15]",[2,3,5]],
  ["biology.rounded_total","Accumulated rounding budget","Science.RoundedTotals","Multiplicity n, reported unit and total energy, and both absolute rounding allowances in kJ give signed residual and radius in kJ. Compare absolute residual with the radius under the same serving convention. Supply integer multiplicity.","residual = n * value - total, radius = n * unit + extra","n ∈ [1, 31], value ∈ [0, 512], total ∈ [0, 16384], unit ∈ [0, 4], extra ∈ [0, 8]",[1,0,0,0,0]],
  ["biology.composition_split","Change in two-group composition","Science.PopulationChange","First-group shares p,q and paired aggregate rates a,b then c,d give composition, conditional and total changes in probability. Fix the initial rates when changing weights. Reversing this order changes the split. No causal inference.","composition = (q - p) * (a - b), conditional = q * (c - a) + (1 - q) * (d - b), total = composition + conditional","p ∈ [0, 1], q ∈ [0, 1], a ∈ [0, 1], b ∈ [0, 1], c ∈ [0, 1], d ∈ [0, 1]",[0,1,1,0,1,0]],
  ["biology.missing_interval","Missing outcome interval","Science.MissingCounts","Disjoint counts A only, B only, both, neither, missing give observed union size and three shares for observed, minimum and maximum. Integer cells with at least one observed negative. Missing outcomes can all be negative or all positive.","hits = a + b + common, reported = hits / (hits + neither), minimum = hits / (hits + neither + missing), maximum = (hits + missing) / (hits + neither + missing)","a ∈ [0, 12], b ∈ [0, 12], common ∈ [0, 8], neither ∈ [1, 15], missing ∈ [0, 12]",[0,0,0,1,0]],
  ["biology.window_mean","Duration-weighted average","Science.WindowWeight","Two aggregate rates in counts per day and window durations x,y in days give simple and weighted means and the signed discrepancy in the rate unit. Nonoverlapping windows and common support. The discrete day-count model uses integral durations.","simple = (a + b) / 2, weighted = (a * x + b * y) / (x + y), bias = simple - weighted","a ∈ [-8, 8], b ∈ [-8, 8], x ∈ [1, 31], y ∈ [1, 31]",[-8,-8,1,1]],
  ["biology.area_uncertainty","Uncertain survey denominator","Science.AreaBias","Aggregate count, reported area and absolute area error in m² give nominal and endpoint densities per m². The interval excludes zero area. Counts are held fixed and incomplete detection is outside this model.","nominal = count / area, lower = count / (area + error), upper = count / (area - error)","count ∈ [0, 128], area ∈ [5, 31], error ∈ [0, 4]",[0,5,0]],
  ["dynamics.damping_drift","Kinetic drift of explicit damping","Science.DampedMotion","Mass in kg, damping in kg/s, initial velocity in m/s and time in s give final velocity in m/s, work and discretization drift in J. Explicit velocity step at fixed position. Large steps can reverse direction.","speed = v - c * v * h / m, work = -c * v^2 * h, drift = (c * v * h)^2 / (2 * m)","m ∈ [1, 15], c ∈ [0, 4], v ∈ [-8, 8], h ∈ [0, 2]",[1,0,-8,0]],
  ["circuits.flux_change","Mean emf from signed flux","Science.Induction","Signed initial and final flux linkage in Wb and elapsed time in s give induced V. Fixed orientation, interval average only.","emf = (start - stop) / dt","start ∈ [-16, 16], stop ∈ [-16, 16], dt ∈ [1, 15]",[-16,-16,1]],
  ["thermal.entropy_rate","Two-reservoir entropy production","Science.ExchangeEntropy","Conductance g in W/K and absolute temperatures a and b in K give heat flow in W and entropy production in W/K. Instantaneous transfer between two fixed temperatures.","heat = g * (a - b), entropy = heat * (1 / b - 1 / a)","g ∈ [0, 12], a ∈ [128, 384], b ∈ [128, 384]",[0,128,128]],
  ["elasticity.axial_work","Two-node spring work and energy","Science.AxialWork","Stiffness k in N/m and displacements a and b in m give right-node force in N, work and energy in J. Linear two-node element. Work here is the displacement dotted with the final force.","force = k * (b - a), work = force * (b - a), energy = work / 2","k ∈ [1, 63], a ∈ [-8, 8], b ∈ [-8, 8]",[1,-8,-8]],
  ["dynamics.forced_phasor","Harmonic force balance","Science.ForcedBalance","Mass m in kg, damping c in kg/s, stiffness k in N/m, frequency w in rad/s and driving force f in N give two stiffness terms in N/m and two displacement components in m. Steady response with positive damping and frequency under the stated phasor convention.","detuning = k - m * w^2, loss = c * w, real = f * detuning / (detuning^2 + loss^2), imag = -f * loss / (detuning^2 + loss^2)","m ∈ [1, 3], c ∈ [1, 3], k ∈ [1, 7], w ∈ [1, 3], f ∈ [-8, 8]",[1,1,1,1,-8]],
  ["chemistry.photon_wavelength","Wavelength from two energy levels","Science.PhotonEnergy","Lower and upper levels in 10⁻¹⁸ J and supplied hc in 10⁻²⁷ J m give the gap in 10⁻¹⁸ J and wavelength in nm. Positive transition energy. The hc product is an input with the stated scaling.","gap = upper - lower, wavelength = hc / gap","lower ∈ [1, 3], upper ∈ [5, 9], hc ∈ [198, 200]",[1,5,198]],
  ["chemistry.gas_volume_change","Ideal mixture under a volume change","Science.IdealMixture","Amounts a,b in mol, R in J/(mol K), temperature in K and volumes v,w in m³ give initial, final and change in Pa. Closed ideal mixture at a fixed positive absolute temperature.","initial = (a + b) * r * t / v, final = (a + b) * r * t / w, delta = final - initial","a ∈ [0, 8], b ∈ [0, 8], r ∈ [8, 9], t ∈ [200, 400], v ∈ [1, 9], w ∈ [1, 9]",[0,0,8,200,1,1]],
  ["chemistry.decay_levels","Implicit full and half steps","Science.FirstOrderDecay","Initial quantity in mol, rate k in inverse seconds and duration h in s give full, midpoint and refined amounts in mol. Constant first-order loss with one or two backward Euler updates.","full = initial / (1 + k * h), half = initial / (1 + k * h / 2), twice = half / (1 + k * h / 2)","initial ∈ [0, 16], k ∈ [0, 8], h ∈ [0, 4]",[0,0,0]],
  ["chemistry.activity_ratio","Activity quotient for a binary association","Science.ReactionQuotient","Dimensionless activities a and b of reactants and c of product give the reaction quotient. One A plus one B forms one C. The bounded input box keeps denominators positive.","ratio = c / (a * b)","a ∈ [1, 7], b ∈ [1, 7], c ∈ [0, 8]",[1,1,0]],
  ["chemistry.gibbs_margin","Free energy sign margin","Science.GibbsSign","Activities a,b and equilibrium constant k give the dimensionless sign margin and ratio Q/K. Positive RT, common standard state and A ⇌ B stoichiometry. The sign follows from monotonicity of log. No logarithm is evaluated.","margin = b - a * k, ratio = b / (a * k)","a ∈ [1, 15], b ∈ [1, 15], k ∈ [1, 7]",[1,1,1]],
  ["geometry.oriented_triple","Oriented volume determinant","Science.Orientation","Three ordered edge vectors in nm give six times signed tetrahedral volume in nm³. Common origin and fixed label order. Near a zero determinant the sign needs a numerical margin.","volume = a * (e * z - f * y) - b * (d * z - f * x) + c * (d * y - e * x)","a ∈ [-4, 4], b ∈ [-4, 4], c ∈ [-4, 4], d ∈ [-4, 4], e ∈ [-4, 4], f ∈ [-4, 4], x ∈ [-4, 4], y ∈ [-4, 4], z ∈ [-4, 4]",[1,0,0,0,1,0,0,0,1]],
  ["chemistry.pressure_envelope","Compressibility pressure envelope","Science.GasEnvelope","Amounts in mol, product RT in J/mol, volume in m³ and supplied bounds on the bulk compressibility factor give ideal and endpoint pressures in Pa. An interval for the mixture factor alone does not select a unique pressure.","ideal = (a + b) * rt / v, lower = low * ideal, upper = high * ideal","a ∈ [1, 5], b ∈ [1, 5], rt ∈ [128, 512], v ∈ [1, 7], low ∈ [1, 2], high ∈ [2, 3]",[1,1,128,1,1,2]],
  ["biology.common_origin","Split duration on a common clock","Science.CommonClock","Ordered timestamps a, b, c and a shared origin in seconds give two intervals and total seconds. One common offset. Excludes drift or independently reset clocks.","early = (b - origin) - (a - origin), late = (c - origin) - (b - origin), span = early + late","a ∈ [0, 4], b ∈ [4, 8], c ∈ [8, 12], origin ∈ [-4, 4]",[0,4,8,-4]],
  ["biology.rounding_band","Rounding band for paired changes","Science.ContrastBounds","Two pairs of rounded times and their four reporting increments in seconds give contrast, radius and endpoints in s. Each rounding error is at most half the corresponding increment. Account for FP64 error separately.","change = b - a - (d - c), radius = (u + v + w + t) / 2, lower = change - radius, upper = change + radius","a ∈ [0, 16], b ∈ [0, 16], c ∈ [0, 16], d ∈ [0, 16], u ∈ [0, 2], v ∈ [0, 2], w ∈ [0, 2], t ∈ [0, 2]",[0,0,0,0,0,0,0,0]],
  ["biology.stratum_estimate","Variance of a weighted estimator","Science.StratumVariance","First stratum weight, two estimates in s, their variances and covariance in s² give weighted estimate in s and variance in s². Variance of a weighted estimate differs from the variance of a randomly drawn group member. This box guarantees feasible covariance.","mean = p * a + (1 - p) * b, variance = p^2 * x + (1 - p)^2 * y + 2 * p * (1 - p) * c","p ∈ [0, 1], a ∈ [0, 8], b ∈ [0, 8], x ∈ [1, 9], y ∈ [1, 9], c ∈ [-1, 1]",[0,0,0,1,1,-1]],
  ["linear.hermitian_action","Two-level Hermitian action","Science.TwoLevel","Coefficients s,t in the same energy unit and ket components a,b,c,d give the real and imaginary parts of each output component in that energy unit. Fixed Hermitian matrix with diagonal s and s+7t and upper entry −12it. Input normalization is external.","ar = s * a + 12 * t * d, ai = s * b - 12 * t * c, br = (s + 7 * t) * c - 12 * t * b, bi = (s + 7 * t) * d + 12 * t * a","s ∈ [-4, 4], t ∈ [-2, 2], a ∈ [-1, 1], b ∈ [-1, 1], c ∈ [-1, 1], d ∈ [-1, 1]",[1,0,1,0,0,0]],
  ["fluids.shear_power","Linear shear power density","Science.ShearDissipation","Dynamic viscosity mu in Pa s and signed rate in inverse seconds give Pa and W/m³. Steady simple shear without a normal stress.","stress = mu * rate, power = stress * rate","mu ∈ [1, 15], rate ∈ [-8, 8]",[1,-8]],
  ["linear.mode_residual","Two-mode eigenpair residual","Science.SpectralResidual","Real symmetric matrix entries a,b,c, vector x,y and candidate z give squared norm, squared residual and squared spectral gap in consistent normalized units. Zero vectors have a residual but supply no eigenvalue estimate. Identification also needs separation.","mass = x^2 + y^2, residual = ((a - z) * x + b * y)^2 + (b * x + (c - z) * y)^2, gap = (a - c)^2 + 4 * b^2","a ∈ [-4, 4], b ∈ [-4, 4], c ∈ [-4, 4], x ∈ [-2, 2], y ∈ [-2, 2], z ∈ [-8, 8]",[-4,-4,-4,-2,-2,-8]],
  ["uncertainty.spectral_redistribution","Two-outcome spectral redistribution","Science.SpectrumChange","Ordered outcomes a,b in one unit and first-outcome probabilities p,q give both means, their change and a bound in the same unit. Binary normalized weights. The general finite-spectrum inequality is in Lean.","before = b + p * (a - b), after = b + q * (a - b), change = after - before, bound = (b - a) * abs(q - p)","a ∈ [-8, 0], b ∈ [0, 8], p ∈ [0, 1], q ∈ [0, 1]",[-8,0,0,0]],
  ["chemistry.normalized_weights","Normalize two state weights","Science.StateWeights","Two supplied positive weights a,b in the same units give normalized populations. No temperature, energy or degeneracy inference.","first = a / (a + b), second = b / (a + b)","a ∈ [1, 31], b ∈ [1, 31]",[1,1]],
  ["chemistry.lever_fractions","Two-phase mass fractions","Science.LeverRule","Endpoint compositions a and b and bulk composition z in mass percent give dimensionless right and left fractions. Use ordered equilibrium endpoints and one composition scale.","right = (z - a) / (b - a), left = 1 - right","a ∈ [0, 2], b ∈ [6, 8], z ∈ [2, 6]",[0,6,2]],
  ["chemistry.exchange_window","Explicit exchange and positivity margin","Science.ExchangeStability","Two amounts in mol, rates a,b in inverse seconds and duration h in s give trial mol and two dimensionless diagonal weights. This diagnostic permits negative trial amounts. A feasible update needs nonnegative amounts.","first = x - h * (a * x - b * y), second = y + h * (a * x - b * y), left = 1 - h * a, right = 1 - h * b","x ∈ [0, 8], y ∈ [0, 8], a ∈ [1, 99], b ∈ [1, 9], h ∈ [0, 2]",[1,0,99,1,1]],
  ["chemistry.split_defect","Explicit exchange step defect","Science.PairDefect","Rates a,b in inverse seconds, time h in s and initial amounts x,y in mol give initial flux in mol/s and first amount in mol for one full and two half steps. Forward Euler under constant coefficients. Comparison measures step sensitivity.","flux = a * x - b * y, full = x - h * flux, halves = full + h^2 * (a + b) * flux / 4","a ∈ [0, 1], b ∈ [0, 1], h ∈ [0, 1], x ∈ [0, 8], y ∈ [0, 8]",[0,0,0,0,0]],
  ["biology.equal_error_contrast","Equal-variance contrast","Science.CorrelatedMeans","Common standard deviation sd in seconds and correlation rho give marginal variance, covariance and contrast variance in s². Two summary estimates of equal variance on the same scale.","marginal = sd^2, cov = rho * marginal, contrast = 2 * (marginal - cov)","sd ∈ [0, 12], rho ∈ [-1, 1]",[0,-1]],
  ["biology.sampling_gap","Separation of two sampled signals","Science.Sampling","Two normalized observations at one interval and the same pair at half the interval give two gaps and change in squared separation. Evaluates supplied sampled amplitudes. The cosine identity is established separately in Lean.","coarse = a - b, fine = c - d, gain = fine^2 - coarse^2","a ∈ [-1, 1], b ∈ [-1, 1], c ∈ [-1, 1], d ∈ [-1, 1]",[1,1,1,-1]],
  ["biology.variance_envelope","Contrast variance over correlation","Science.CovarianceBounds","Two standard deviations in seconds and correlation rho give minimum, supplied and maximum contrast variance in s². The interval covers all admissible correlations of two summaries. It does not infer the correlation.","lower = (a - b)^2, variance = a^2 + b^2 - 2 * rho * a * b, upper = (a + b)^2","a ∈ [0, 8], b ∈ [0, 8], rho ∈ [-1, 1]",[0,0,-1]],
  ["biology.covariance_interval","Covariance sensitivity of a contrast","Science.UncertainCov","Positive unequal coefficients a,b, marginal variances x,y in s² and covariance endpoints lo,hi in s² give contrast variance bounds in s². Positive coefficients give the smallest contrast variance at the upper covariance endpoint. The stated ranges ensure both endpoints are feasible.","lower = a^2 * x + b^2 * y - 2 * a * b * hi, upper = a^2 * x + b^2 * y - 2 * a * b * lo","a ∈ [1, 3], b ∈ [4, 8], x ∈ [1, 9], y ∈ [1, 9], lo ∈ [-1, 0], hi ∈ [0, 1]",[1,4,1,1,-1,0]],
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
    `<a href="${methodURL(key)}">${name}</a><br><small>${category(key).slice(0,2).filter(Boolean).join(' · ')}</small>`,`<code>${key}</code>`,
    key===partial?'Rounding open¹':'Lean + GPU'
  ]));
  const list=`<section><h3>Method index</h3>
    <p>${link('docs/science_operators.md','Equations by subject and level')} · ${link('docs/science_foundations.md','Compare two populations with the same mean and variance')} · ${link('docs/science_sources.md','Course references and textbook credits')}</p>
    <div class="chooser">
      <label>Subject<select id="science-subject"><option value="">All subjects</option><option>Physics</option><option>Chemistry</option><option>Biology</option></select></label>
      <label>Level<select id="science-level"><option value="">All levels</option><option>Pre-university</option><option>Undergraduate</option><option>Graduate</option></select></label>
      <label>Find a method<input id="science-query" type="search" placeholder="Impulse, density, variance…" autocomplete="off"></label>
    </div>
    <p id="science-count" role="status"></p>
    <div id="science-results">${index}</div>
    <p>Lean + GPU covers the one-step graph, guards, declared identities, rounding bounds, PTX and finite device examples. These checks assume the stated floating-point model and faithful driver translation.</p>
    <p>¹ The angle interface has a checked real equation and device examples. Its rounding proof remains open. For a checked kernel using supplied components, see <a href="#science/acoustics.phasor_transfer">phase components</a>.</p>
    <p>The biology entries operate on aggregate measurements. They cannot establish a causal mechanism or recover unobserved pairing.</p>
    <p><a href="#science">Return to the exchange tutorial</a> · ${link('docs/adding_methods.md','Add a method')}</p></section>`;
  if(!item)return description+list;
  const [key,,module,,formula,inputs,example]=item;
  const reference=formula?`<h3>Equation and inputs</h3>
    <p>${category(key).slice(0,2).join(' · ')}</p>
    <p><code>${formula}</code></p>
    <p>Supply the inputs in this order. The intervals include both endpoints.</p>
    <p><code>${inputs}</code></p>
    <p>The exact reference below also checks any required integer fields and joint constraints. Verify units and sampling assumptions before preparing a batch.</p>
    ${sample('Python',"from leapcore.science.operators import evaluate\nprint(evaluate('"+key+"', ["+example.join(', ')+"]))")}` : '';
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
    ${link(formula?'docs/science_operators.md':foundations.has(key)?'docs/science_foundations.md':'docs/science_methods.md','Input order and units')}</nav>
    ${reference}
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
  const results=document.getElementById('science-results');
  if(results){
    const area=document.getElementById('science-subject');
    const level=document.getElementById('science-level');
    const query=document.getElementById('science-query');
    const rows=results.querySelectorAll('tbody tr');
    function filter(){
      const q=query.value.trim().toLowerCase();
      let n=0;
      methods.forEach(([key,name,,text],i)=>{
        const [course,subject]=category(key);
        const visible=(!area.value||area.value===subject) && (!level.value||level.value===course)
          && (key+' '+name+' '+text).toLowerCase().includes(q);
        rows[i].hidden=!visible;
        if(visible)n++;
      });
      document.getElementById('science-count').textContent=n===0?'No matches. Try a different subject, level or search term.':n+' '+(n===1?'method':'methods');
    }
    area.onchange=level.onchange=query.oninput=filter;
    filter();
  }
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
