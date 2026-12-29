import {sample, table, details} from './shared.js';

const stack = `python -m leansim.examples.observe_stack
python -m leansim.examples.observe_stack --records 1027
python -m leansim.examples.observe_stack --full --records 32768`;

const device = `python -m pip install -e '.[cuda12]'
python -c 'import cupy as cp; print(cp.cuda.runtime.getDeviceCount(), cp.cuda.runtime.memGetInfo())'
python -m leansim.examples.observe_stack --device cuda:0 --full --records 32768
python -m leansim.examples.observe_stack --device cuda:0 --span kilometre --max-mib 32 --reserve-mib 512`;

const plan = `from leancore.assets.parts import PartBounds
from leancore.refinement import Budget, Camera, Focus, Level, demands, select

parts = [
    PartBounds("tool/pad", "tool", (0, 0, 0), (.01, .01, .01)),
    PartBounds("tray/rim", "tray", (.10, 0, 0), (.11, .01, .01)),
]
ladder = (Level(.01, 1, 32), Level(.001, 10, 320), Level(.0001, 100, 3200))
levels = {part.path: ladder for part in parts}
eye = Camera((.105, -.2, .005), (.105, 0, .005), (200, 200), pitch_m=.0001)
task = Focus("tool", .0001, required=True)
requests = demands(parts, levels, focus=[task], cameras=[eye])
decision = select(requests, Budget(work=110, scratch_bytes=3520))
previous = dict(zip((p.path for p in parts), decision.levels))
assert previous == {"tool/pad": 2, "tray/rim": 1}
assert decision.unmet == ("tray/rim",)`;

const reject = `try:
    select(requests, Budget(work=100, scratch_bytes=3520))
except ValueError as error:
    print("Stopped before stepping", error)
else:
    raise AssertionError("Expected a 101-unit minimum")`;

const prepare = String.raw`python -m leansim.examples.prepare_object --demo --out NEW --name cube \
  --scale-m .001 --mass .05 --friction .8 --xy .4 0 --expect-m .04 .04 .04`;

function comparisons() {
  return table(['Experiment', 'What to compare', 'What stays in memory or at full detail'], [
    ['<a href="resolution.html#chain">01 · Chain</a>', 'At 279 bond evaluations per step, the task reduced peak force error from 12.017 to 0.0302 pN compared with the camera alone.', 'Inactive modes pause. Their state stays in memory.'],
    ['<a href="resolution.html#gap">02 · Gas gap</a>', 'Adaptive used 45.49% fewer velocity updates than Full. Check strip heat error too.', 'The budget covers one packed distribution. The dense state, temporary arrays and full comparison need extra room.'],
    ['<a href="resolution.html#drawer">03 · Drawer</a>', 'Adaptive and Full delivered 3.370 J to the pull. Camera delivered 0.848 J.', 'The pull keeps all 64 cells in Adaptive. Insulation separates the nine sections.'],
    ['<a href="resolution.html#contact">04 · Press</a>', 'Adaptive tripped at tick 53 and lifted at 54. Offscreen lifted at 56.', 'Only the sensor grid changes. Mechanics use the same solver and time step.'],
    ['<a href="resolution.html#plates">06 · Plates</a>', 'At step 21 the offscreen force was positive in Full and Adaptive. Camera only predicted a negative force.', 'All four runs retain the same physical state size. The adaptive run evaluates 12,132 bonds over 36 intervals.']
  ], -1, 'Recorded comparisons under the example settings') +
    details('Run the five comparisons',
      sample('Shell · CPU', `python -m leansim.examples.observe_plate --device cpu --history
python -m leansim.examples.observe_chain --steps 24 --budget 306 --history
python -m leansim.examples.observe_drawer --mode adaptive --work 400 --history`) +
      `<p>For the drawer, repeat with <code>--mode camera</code>, then <code>--mode full --work 20000</code>.</p>` +
      sample('Shell · CUDA', `python -m leansim.examples.observe_gap --device cuda --worlds 2 --steps 100 --slots 88
python -m leansim.examples.observe_contact --device cuda --work 24`));
}

export function resolution(header) {
  return header('Worked project', 'CPU · optional CUDA', 'Choose simulation detail',
    'Keep a contact or sensor in focus even when the camera looks away. Give the view whatever work and memory remain.') +
    `<p class="small">Start in the <a href="#setup">source checkout</a> with NumPy. The first two steps need no robot files.</p>
    <h3>1. Reduce the budget and watch the gauges</h3>
    <p>In the <a href="resolution.html#stack">eight-strand spring stack</a>, the task reads the east end. A microscope looks at the west end. Run all three commands and compare <code>force_N</code> and <code>unmet</code>.</p>` +
    sample('Shell · CPU', stack) +
    table(['Records', 'Spring detail', 'Output fields'], [
      ['2,050', '1,024 at each end, plus two aggregate spans', '49,200 bytes'],
      ['1,027', '1,024 at the east end. The west view appears in <code>unmet</code>.', '24,648 bytes'],
      ['32,768', 'Every spring gets its own force, extension and energy.', '786,432 bytes']
    ]) +
    `<p>Expect about <strong>7.16 pN</strong> at the same extension. All three use the same static equilibrium formula for repeating linear springs. Changing the output detail leaves the end force unchanged. Try <code>--no-insert</code> to change the stiffness instead.</p>` +
    details('Move to CUDA and budget device memory',
      `<p>Use the <a href="#setup">installation guide</a> to match the runtime. These commands assume CUDA 12 and the first visible device.</p>` +
      sample('Shell · CUDA 12', device) +
      `<p>The kilometre example represents 32 trillion ideal springs in 49,200 bytes of output fields. Expanding them would require 768 TB for those fields alone. This calculation covers static balance only.</p>
      <p>The last command caps field storage at 32 MiB or the free memory after subtracting 512 MiB, whichever is smaller. In Python, <code>Budget.from_device(work=110, reserve_bytes=512*1024**2)</code> takes a snapshot on the current CuPy device. It reserves no memory. Allow for persistent state, allocator overhead, diagnostics and work still in flight.</p>`) +
    `<h3>2. Keep the pad resolved</h3>
    <p>Give each physical leaf a list of levels. Each <code>Level</code> specifies spacing in metres, work units and scratch bytes per synchronization window. Here the tool requires 0.1 mm detail. The camera requests the same pitch for the tray.</p>` +
    sample('Python · select levels on CPU', plan, 'py') +
    `<p>The pad gets level 2 and the rim gets level 1, or 1 mm. Together they cost 110 work units and 3,520 scratch bytes. Missed views appear in <code>unmet</code>. A view beyond the finest available model also appears in <code>unsupported</code>.</p>` +
    details('Stop safely when a required level cannot fit',
      `<p>Continue in the same Python session. The pad costs 100 units and even the coarsest rim needs one. Expect a <code>ValueError</code> before any state changes.</p>` +
      sample('Python · deliberately too little work', reject, 'py') +
      `<p>Handle errors from both <code>demands</code> and <code>select</code> before advancing. Reduce the batch or increase the available budget if cost is the issue. A required pitch beyond the solver’s finest level needs a different model.</p>`) +
    `<h3>3. Apply it to a lift task</h3>
    <p>Start with the <a href="#own-task">imported object lesson</a>. Use a fresh directory for the demo cube or replace <code>--demo</code> with a local OBJ, STL or numeric V/F NPZ and supply its scale, dimensions, mass, friction and placement.</p>` +
    sample('Shell · prepare the example cube', prepare) +
    `<ol>
      <li>Check <code>NEW/report.json</code> for three 40 mm spans. Load <code>NEW/object.json</code> in the lift lesson and check that the goal requires a 30 mm rise for three consecutive controls. This import uses a single convex hull.</li>
      <li>For a solver with selectable detail, identify the finger pads and the object contact region in one frame. Use <code>articulated_parts(scene, tree_index, q)</code> from <code>leancore.assets.rig</code> on supported trees. Charge each physical leaf once. Overlapping bounds do not create new masses.</li>
      <li>Replace the illustrative costs with measured ones. Mark the contact paths as required. Rebuild requests when the pose, task or camera changes. A parent focus covers its descendants. Cameras skip occlusion checks.</li>
      <li>Have the solver transfer the existing state, step at the chosen levels and return forces or fluxes. Only after a successful step pass <code>previous=previous</code> to the next <code>demands</code> call.</li>
    </ol>
    <p class="small">The selector plans work. For the lift to adapt, connect it to a solver that implements the chosen contact laws and state transfers. Importing a mesh leaves the solver unchanged.</p>
    <h3>4. Check the physical result</h3>
    <p>Repeat the same initial state and controls with <code>select(requests, budget, full=True)</code> and enough budget for every finest level. Compare the full trajectory, task outcome and signed balance errors. Measure peak live memory and synchronized elapsed time separately from work counts.</p>` +
    comparisons() +
    `<div class="action-links"><a href="resolution.html#stack">Inspect the spring stack ↗</a><a href="resolution.html#plates">Compare plate forces ↗</a><a href="api.html#leancore.refinement.Budget">Budget API ↗</a><a href="#own-task">Build the lift task ↗</a><a href="#extend">Add a material law ↗</a></div>`;
}
