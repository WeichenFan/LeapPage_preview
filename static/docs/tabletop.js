import {esc,load,sample,details} from './shared.js';

const install = `python3 -m venv .venv
. .venv/bin/activate
python -m pip install -e '.[cuda12]'
SCRIPT=examples/franka_tabletop/transfer.py
python "$SCRIPT" --help`;

const paths = `DATA="$HOME/leapsim-data"
export LEAPSIM_FRANKA_SPEC="$DATA/tasks42/franka_spec.json"
export LEAPSIM_BAKED="$DATA/baked"
export LEAPSIM_HUB_CACHE="$HOME/.cache/leapsim/hub/v1"
RECEIVER=tray
python "$SCRIPT" inspect --receiver "$RECEIVER"`;

const execute = `OUT="$(mktemp -d)/transfer"
echo "$OUT"
python "$SCRIPT" run --receiver "$RECEIVER" --out "$OUT"`;

const read = `python - "$OUT" <<'PY'
import json, sys
from pathlib import Path
import numpy as np

out = Path(sys.argv[1])
report = json.loads((out / "metrics.json").read_text())
assert report["passed"]
with np.load(out / "episode.npz", allow_pickle=False) as z:
    x = z["state"][:-1, :18].copy()
    y = z["action"].copy()
    assert len(x) == len(y) and z["terminated"][-1]
    assert np.isfinite(x).all() and np.isfinite(y).all()
    print(x.shape, y.shape)
    print(z["terms"][-1].tolist())
PY`;

const sourceLink = '<a href="https://github.com/WeichenFan/LeapSim">LeapSim source</a>';
const dojoLink = '<a href="https://robodojo-benchmark.com/doc/usage/install-and-download/">RoboDojo installation</a>';
const labLink = '<a href="https://github.com/NVlabs/RoboLab">RoboLab</a>';

export function tabletop(header) {
  return header('Worked project','Franka · CUDA · 20 Hz','Carry a cube to a tray',
    'Give two simulated arms the same joint targets. Close the fingers on just one arm. Can you tell from the saved positions and contact impulses which cube actually travelled?') +
    `<div class="fg-pair">
      <a href="tabletop.html" class="fg-image"><img src="static/tabletop/zoom.webp" alt="Watch the paired tray experiment with an illustrated Franka gripper and cube." width="1280" height="720"></a>
      <div><div class="fg-label">One fixed start · H100 simulation</div>
        <p><strong>201.3 mm</strong> of lift at 5.85 s. The cube moved <strong>199.8 mm</strong> toward the tray by 8.15 s. With open fingers it stayed on the table.</p>
        <a href="tabletop.html">Compare both recordings ↗</a></div>
    </div>
    <h3>1. Open the project</h3>
    <p><strong>Source access is required.</strong> Use a matching ${sourceLink} checkout containing <code>examples/franka_tabletop/transfer.py</code> and its README. The browser replay and CPU example kit supply neither the simulator nor the prepared robot files.</p>
    <p>Start at the checkout root on Linux with Python 3.10+ and a compatible NVIDIA GPU. Keep one shell open. Choose one CuPy build in a clean environment. For CUDA 13, replace <code>cuda12</code> with <code>cuda13</code>.</p>` +
    sample('Shell · CUDA 12',install) +
    `<h3>2. Check the inputs on CPU</h3>
    <p>Use the support arm from an authorized ${dojoLink}. Ask the data provider for the corresponding Franka specification and baked collision files. A URDF alone leaves these inputs missing. Review <code>THIRD_PARTY.md</code> before sharing any files or recordings.</p>
    <p>Set <code>DATA</code> to the local installation and adjust the two input paths before importing LeapSim. Use a writable cache. Choose <code>tray</code> explicitly to load the procedural receiver.</p>` +
    sample('Shell · inspect the scene',paths) +
    `<p>Check the link names, asset digests, receiver and eight action names. Stop on missing inputs or a different action order. The cube has a 40 mm edge, an assigned mass of 50 g and a friction coefficient of 0.8.</p>` +
    details('Which collision files do I need?',`<p>Under <code>$LEAPSIM_BAKED/Robots/franka/</code> each of eleven links needs both <code>.sdf.npz</code> and <code>.samples.npz</code>. Check <code>panda_link0</code> through <code>panda_link7</code>, <code>panda_hand</code>, <code>panda_leftfinger</code> and <code>panda_rightfinger</code>. Use the matching <code>franka_spec.json</code> and retain the export metadata. The cube mesh comes from <code>ls.example_assets()</code>.</p>`) +
    details('What changes with a bowl?',`<p>The script defaults to <code>bowl</code> if the option is omitted. That route needs separate licensed ${labLink} inputs for <code>BananaInBowlTask</code>. See <a href="#coverage/robolab">RoboLab inputs</a> and the project README. The World borrows the bowl collider only. It keeps the parallel-finger Franka and uses different scoring bounds. Reinspect, run and check that receiver separately in a fresh directory. The numbers here apply only to the tray.</p>`) +
    `<h3>3. Simulate both worlds and verify the comparison</h3>
    <p>The script plans four tool poses and interpolates absolute joint targets. Each action holds seven angles in radians and one shared opening fraction. Both worlds use <code>realism="ideal"</code>. The cube moves through simulated contact.</p>
    <div class="fg-timing">
      <div><b>0–54</b><span>Approach with both grippers fully open.</span></div>
      <div><b>55–154</b><span>Request 48% opening in the transfer world. Raise the arm, move 20 cm along +Y and lower it. Keep the control fully open.</span></div>
      <div><b>155 onward</b><span>Open both. Stop each world on success or at the 195-command limit.</span></div>
    </div>
    <p>Commands start at zero. Leave the output directory absent so the script can create it.</p>` +
    sample('Shell · run on the GPU',execute) +
    `<p>Keep <code>scene.json</code>, <code>metrics.json</code>, <code>episode.npz</code> and <code>control.npz</code> together. Record the software revision, input versions and device. Reopen the arrays with NumPy to check the file hashes and recompute the decisions without simulating again.</p>` +
    sample('Shell · verify the saved result','python "$SCRIPT" check --out "$OUT"') +
    `<p>Look for <code>passed</code> in <code>metrics.json</code>. Exit 0 requires both the expected outcomes and the motion checks. Exit 2 preserves a failed comparison. An exception calls for inspecting the files, inputs or runtime before retrying in a new directory.</p>
    <div class="fg-timing fg-decisions">
      <div><b>Transfer</b><span>163 actions · 164 poses · 8.15 s<br><code>[true, true, true]</code></span></div>
      <div><b>Open control</b><span>195 actions · 196 poses · 9.75 s<br><code>[false, false, true]</code></span></div>
    </div>
    <p>The flags in <code>region_support_open</code> mean fit, support and opening, in that order. The paired replay ends at the transfer’s final pose. Later retreat and long-term stability remain untested.</p>` +
    details('How do the flags and motion checks work?',`<p>For five consecutive controls the full cube must fit the receiver-local region with 1 mm clearance, the receiver must provide at least 0.1 N of support within 45° of upward at the final substep, and finger joint 1 must lie within 1 mm of 39.9 mm. The tray’s scoring box extends above its low walls.</p>
      <p>During the closure request, check <code>transfer.lift_run</code> for at least five consecutive samples with the cube 80 mm or more above its reset height. Check <code>carry_run</code> for at least five consecutive samples meeting that height and a +Y displacement of at least 120 mm. At least one elevated sample needs positive normal impulse from both fingers. Both fingers must finish within the opening tolerance. Sampled loads alone cannot establish a continuous grip.</p>`) +
    `<h3>4. Align a demonstration for a learner</h3>
    <p>Use the accepted transfer as one candidate demonstration. Keep the open control as a negative example. For action <em>k</em>, use the observation at <em>k</em>. Its result belongs to the observation at <em>k + 1</em>.</p>` +
    sample('Shell · read the accepted transfer',read) +
    `<p>For this run expect <code>(163, 18) (163, 8)</code> and <code>[True, True, True]</code>. The inputs contain nine joint positions and nine velocities. The labels are submitted targets. Finger positions are measured in metres, while the opening command is a fraction.</p>` +
    details('Where are the other channels?',`<p><code>state</code> continues with two 13-value blocks for cube then receiver. Each stores world position, a wxyz quaternion, centre-of-mass velocity and angular velocity. <code>object_pose</code>, <code>tcp</code> and <code>time_s</code> include reset. <code>finger_impulse_Ns</code>, <code>terms</code>, <code>reward</code>, <code>terminated</code> and <code>truncated</code> have one entry per transition. Keep these outcomes out of the input at the start of that transition.</p>`) +
    `<p>One script at one start cannot estimate generalization. Collect distinct episodes with varied starts, group repeated starts together and split before fitting scales or making windows. A repeated pose may require a different command later, so consider causal history or an observable phase. Report command error and closed-loop placement on unseen starts separately. To test new tasks, reserve whole task IDs and their aliases before training.</p>
    <div class="action-links"><a href="#coverage">Browse task layouts ↗</a><a href="#cloning">Train on a separate slide task ↗</a><a href="#gpu">GPU batches ↗</a><a href="#setup">Installation ↗</a></div>`;
}

const families = [
  {slug:'libero', name:'LIBERO', prefix:'franka_kitchen', robot:'franka', ids:105, count:130,
    inputs:`<p>Start from an authorized <a href="https://github.com/Lifelong-Robot-Learning/LIBERO">LIBERO checkout</a> with assets, BDDL files and official initial states. Follow <code>leapsim/adapters/franka_kitchen/README.md</code> to export in a separate reference environment. Put the compiled scenes in a writable <code>LEAPSIM_FRANKA_KITCHEN_CACHE</code>. Each suite and index needs <code>task.json</code>, <code>model.npz</code> and <code>init.npz</code>.</p><p>These scenes use Panda OSC_POSE commands. For example, <code>franka_kitchen/spatial/0</code> maps to <code>kitchen/put_middle_bowl_on_plate</code>. Official starts and demonstration replay are separate inputs. This index gives no LIBERO policy scores.</p>`},
  {slug:'robodojo', name:'RoboDojo', prefix:'dual_x5', robot:'dual_x5', ids:42, count:42,
    inputs:`<p>Follow the ${dojoLink} instructions and review its benchmark terms. Use matching local layouts, traces, demonstrations and collision files. Before importing LeapSim set <code>LEAPSIM_X5_TASKS_ROOT</code>, <code>LEAPSIM_BAKED</code>, <code>LEAPSIM_TASKS42_DATA</code>, <code>LEAPSIM_FRANKA_SPEC</code>, <code>LEAPSIM_X5_TRACES</code> and <code>LEAPSIM_X5_DEMOS</code>. Set <code>LEAPSIM_X5_URDF</code> if needed.</p><p>The default X5 configuration requires the pitch-drive package. The motion comparison selects the original controllers with <code>realism="ideal"</code>. See <code>docs/quickstart.md</code> for the profile choices. The checker may use a different program layout from the scene. Inspect <code>scene["program_layout"]</code> when present.</p>`},
  {slug:'robolab', name:'RoboLab', prefix:'franka_robotiq', robot:'franka_robotiq', ids:114, count:120,
    inputs:`<p>Obtain the licensed ${labLink} export. Set <code>LEAPSIM_FRANKA_ROBOTIQ_ROOT</code> to the directory with <code>traces/</code>, <code>data/</code> and <code>baked/franka_robotiq/</code>. Set <code>LEAPSIM_FRANKA_ROBOTIQ_DATA</code> to the folder with <code>droid_spec.json</code> and <code>LEAPSIM_DROID_BAKED</code> to the DROID link bakes.</p><p>The adapter loads Franka with Robotiq from trace frame zero. Check reset notes for static approximations of missing container colliders. The catalog also lists Kinova Gen3, which has no runnable layout here. Asset terms vary. The <a href="#tabletop">tray experiment</a> uses a different gripper and task.</p>`}
];
const familyOf = row => families.find(f=>row.alias.startsWith(f.prefix+'/'));
const chosen = sub => families.find(f=>f.slug===sub);
const screenLabel = {Pass:'Meets threshold', Below:'Below threshold', Withheld:'Withheld',
                     Earlier:'Earlier only', Catalog:'Catalog only'};
const status = row => row.screen?.status || 'Catalog';

const limitations = {
  'desk/tidy_desk':'The second seed can reach at most 51. The 1 mm count is pending. Both sets used external support for the figurine.',
  'kitchen/stack_bowls':'Neither 1 mm set is complete. Separate finger checks found additional wall crossings.',
  'table/sweep_blocks_into_dustpan':'The broom pressed into the table. Extra face samples removed 28 passes per seed.',
  'workshop/put_tools_in_toolbox':'A separate finer check later found overlap between samples.'
};

const screenNote = `<p>The controller had access to simulator state on layout 0. Each of two seeds used 64 distinct nearby starts. At least 52 starts on <em>each</em> seed had to pass the solver and a sampled geometry check. The standard check samples vertices and edge midpoints every 4 ms. The 1 mm check adds face points. Only that second check decides the paired result.</p>
  <p>At 1 mm, 18 tasks met the threshold, two fell below it and one was withheld. The other 21 entries show earlier evidence only. A dash means missing and an asterisk means diagnostic. Earlier commands can differ from those installed today.</p>
  <p>A finer 0.5 mm check covered all starts on six of the 36 qualifying seed sets and eight starts on each of the other 30. For peg placement the two counts fell from 59 and 57 to 53 and 52. Overlap can still occur between points or steps. No result here certifies clearance, a learned policy or performance on new scenes.</p>`;

export function coverage(header,sub) {
  const active=chosen(sub);
  const links=[{name:'All three',slug:'',count:292,ids:257},...families].map(f=>
    `<a href="#coverage${f.slug?'/'+f.slug:''}"${(active?.slug||'')===f.slug?' aria-current="page"':''}><b>${f.name}</b><span>${f.count} layouts</span><small>${f.ids} task IDs</small></a>`).join('');
  const inputs = active ? [active] : families;
  return header('Task coverage','Three families · Preview','Find the right task layout',
    'A task ID can point to more than one scene or robot. Search 292 source layouts across 257 distinct task IDs. Four IDs appear in two families. Every entry has preview status and needs separate local data.') +
    `<nav class="fg-families" aria-label="Choose a task family">${links}</nav>
      ${inputs.map(f=>details(f.name+' inputs · '+f.robot,f.inputs)).join('')}
      ${!active||active.slug==='robodojo'?details('How 18 of 42 RoboDojo motions met the threshold',screenNote):''}
      <div class="fg-directory" id="fg-directory"><p role="status">Loading task layouts…</p></div>
      <h3>Use the public ID in Python</h3>
      <p>The smaller line in each row is the source alias. Use the public ID with <code>ls.describe</code> to see the catalog metadata without loading a scene. For a shared ID, selecting a robot retains the original zero-based layout index.</p>` +
      sample('Python · catalog metadata',`import leapsim as ls

task = "table/stack_blocks"
row = ls.describe(task)
print(row["status"], row["layouts"])  # preview 2`,'py') +
      `<p>For this ID, layout 0 loads RoboDojo and layout 1 loads RoboLab. An X5 motion result covers only layout 0. After preparing local data, open a row for its exact manifest call. For a single catalog layout the call omits <code>layout=</code> because the argument then selects a scene variant.</p>
      <p><code>ls.hub.pull</code> reads local inputs and writes to the hub cache. Inspect the action names, units, control interval, checker and licence before making an environment. Preview status records an adapter mapping. Training and held-out evaluation require separate evidence.</p>
      <p>See <code>leapsim/hub/tasks.json</code>, <code>leapsim/hub/_sources.json</code> and the two-seed comparison in <code>docs/task_outcomes.md</code> in the matching checkout. Check inherited asset and data terms in <code>THIRD_PARTY.md</code>.</p>
      <div class="action-links"><a href="static/docs/task-coverage.json" download>Download this index ↓</a><a href="#tabletop">Scripted transfer ↗</a><a href="#cloning">Behavior cloning ↗</a><a href="#rl">Policy training ↗</a></div>`;
}

function outcomes(row) {
  const s=row.screen;
  if(!s)return '<p>This source layout has no matching RoboDojo motion score. Its outcome is unknown here.</p>';
  const early=s.status==='Earlier';
  const seeds=s.seeds.split('/');
  const values=(raw,i)=>esc(raw==='Pending'?'pending':(raw.split('/')[i]??'—'));
  const lines=seeds.map((seed,i)=>`<div><b>Seed ${esc(seed)}</b><span>Solver <b>${values(s.solver,i)}</b></span><span>Standard <b>${values(s.standard,i)}</b></span><span>1 mm <b>${values(s.dense,i)}</b></span></div>`).join('');
  return `<div class="fg-seeds">${lines}</div>
      <p>${early?'Earlier records are excluded from the paired count. A dash marks missing evidence and * marks a diagnostic. '+esc(s.limit):'Each seed has 64 starts. The target is at least 52 passes on both 1 mm checks.'}
      ${esc(limitations[row.id]||'')}</p>`;
}

function item(row) {
  const f=familyOf(row), key=status(row);
  const layout=row.layouts>1?', layout='+row.layout:'';
  const snippet=`import leapsim as ls
task = ls.hub.pull(
    "${row.id}",
    robot="${f.robot}"${layout}
)
print(task.action_spec)
print(task.success_check, task.licence)`;
  const badge=key==='Pass'?' fg-pass':'';
  return `<details class="fg-row">
    <summary><span class="fg-name"><b>${esc(row.id)}</b><code>${esc(row.alias)}</code></span>
    <span class="fg-which">${f.name} · layout ${row.layout}</span><span class="fg-result${badge}">${screenLabel[key]}</span></summary>
    <div class="fg-body">
      ${outcomes(row)}
      <p>Preview · <code>${f.robot}</code> · Local ${f.name} inputs required</p>
      <pre tabindex="0"><code>${esc(snippet)}</code></pre>
    </div>
  </details>`;
}

export async function wireCoverage(sub) {
  const box=document.getElementById('fg-directory'), active=chosen(sub);
  if(!box)return;
  try {
    const payload=await load('task-coverage.json');
    if(!box.isConnected)return;
    const rows=payload.rows;
    if(payload.version!==1||payload.status!=='preview'||payload.tasks!==257||rows.length!==292||
       rows.some(r=>!familyOf(r)||!screenLabel[status(r)]))throw new Error('Index mismatch');
    const source=active?rows.filter(r=>familyOf(r)===active):rows;
    const choices=Object.entries(screenLabel).filter(([key])=>source.some(r=>status(r)===key));
    const opts=choices.map(([key,label])=>`<option value="${key}">${label} (${source.filter(r=>status(r)===key).length})</option>`).join('');
    box.innerHTML=`<div class="fg-find">
      <label>Search layout or task<input type="search" autocomplete="off" placeholder="Task ID, alias or robot" id="fg-query"></label>
      ${choices.length>1?`<label>Motion record<select id="fg-status"><option value="">All records</option>${opts}</select></label>`:''}
      <button type="button" id="fg-clear">Reset</button></div>
      <div class="fg-nav"><span id="fg-count" role="status"></span>
        <button type="button" id="fg-previous">Previous</button><button type="button" id="fg-next">Next</button>
      </div>
      <div id="fg-rows"></div>`;
    const get=id=>box.querySelector('#fg-'+id);
    const q=get('query'), kind=get('status'), prev=get('previous'), next=get('next');
    const size=10;
    let page=0;
    function show(index) {
      const keywords=q.value.trim().toLowerCase().split(/\s+/);
      const result=source.filter(r=>{
        if(kind?.value&&status(r)!==kind.value)return false;
        const f=familyOf(r);
        const text=[r.id,r.alias,f.name,f.robot,screenLabel[status(r)]].join(' ').toLowerCase();
        return keywords.every(word=>text.includes(word));
      });
      page=Math.max(0,Math.min(index,Math.ceil(result.length/size)-1));
      const start=page*size, end=Math.min(start+size,result.length);
      get('count').textContent=result.length?`${start+1}–${end} of ${result.length} layout${result.length===1?'':'s'}`:'No matching layouts';
      get('rows').innerHTML=result.slice(start,end).map(item).join('')||'<p>Try a shorter phrase or reset the filters.</p>';
      prev.disabled=page===0;
      next.disabled=end===result.length;
    }
    q.oninput=()=>show(0);
    if(kind)kind.onchange=()=>show(0);
    prev.onclick=()=>{show(page-1);if(prev.disabled)next.focus()};
    next.onclick=()=>{show(page+1);if(next.disabled)prev.focus()};
    get('clear').onclick=()=>{q.value='';if(kind)kind.value='';show(0);q.focus()};
    show(0);
  } catch {
    if(box.isConnected)box.innerHTML='<p role="status">The layout index could not be loaded. Use the catalog example below or reopen this page with the matching documentation files.</p>';
  }
}
