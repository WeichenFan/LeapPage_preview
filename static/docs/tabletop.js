import {esc,load,sample,details} from './shared.js';

const dojoLink = '<a href="https://robodojo-benchmark.com/doc/usage/install-and-download/">RoboDojo installation</a>';
const labLink = '<a href="https://github.com/NVlabs/RoboLab">RoboLab</a>';

const setupSlide = `python3 -m venv .venv-slide
. .venv-slide/bin/activate
python -m pip install -e .
python -m leapsim.examples.custom_task create tile_push
python -m leapsim.examples.custom_task inspect tile_push`;

const runSlide = `python -m pip install -e '.[cuda12]'
python -m leapsim.examples.custom_task run tile_push`;

const robotPaths = `DATA="$HOME/leapsim-data"
export LEAPSIM_FRANKA_SPEC="$DATA/tasks42/franka_spec.json"
export LEAPSIM_BAKED="$DATA/baked"
export LEAPSIM_HUB_CACHE="$HOME/.cache/leapsim/hub/v1"`;

const pairedLift = "import numpy as np\nimport leapsim as ls\n\nworld = ls.World(horizon=98).add_robot(\"franka\", tcp=[0, 0, .1])\nworld.add_object(\"cube\", mesh=ls.example_assets()[\"mesh\"],\n                 xy=[.4, 0], mass=.05, friction=.8)\nworld.set_goal(ls.Goal.lifted(\"cube\", by=.08, hold_steps=5))\n\nwith ls.make(world, 2, device=\"cuda\", realism=\"ideal\") as env:\n    env.reset()\n    up = env.solve_ik([.4, 0, .22], [0, 1, 0, 0])\n    down = env.solve_ik([.4, 0, .018], [0, 1, 0, 0])\n    targets = np.vstack([np.linspace(env.zero_action(), up, 25),\n                         np.linspace(up, down, 25),\n                         np.repeat(down[None], 18, 0),\n                         np.linspace(down, up, 30)])\n    targets[55:, 1, 7] = .48\n    result = env.rollout(targets, views=(\"joint\", \"joint_velocity\"))\n    print(targets.shape, result.lengths, result.success.tolist())";

export function tabletop(header) {
  return header('Worked project', 'Tabletop · 20 Hz', 'Push a tile and lift a cube',
    'What moves when the robot does nothing? Start with an idle slide. Then compare two simulated arms that differ in one gripper command.') +
    `<p>Start with the <a href="#setup">pinned checkout</a> on Linux. Use its root for all commands and keep one shell open. The slide needs no separate robot files.</p>
    <h3>1. Inspect a tabletop on CPU</h3>
    <p>Use a fresh <code>tile_push</code> folder. The example generates a robot description, a mesh and a scene. The second command reloads the saved scene.</p>` +
    sample('Shell · inspect the slide', setupSlide) +
    `<p>Check the joint <code>x</code> in <code>slide.urdf</code>. It travels from 0 to 0.30 m. The tile in <code>tile.obj</code> measures 40 × 60 × 40 mm. Edit the mass or friction in <code>task.json</code> and repeat the inspection after trying the original settings.</p>
    <h3>2. Compare a hold with a push</h3>
    <p>Use a compatible NVIDIA GPU. For CUDA 13, select <code>cuda13</code> in place of <code>cuda12</code>.</p>` +
    sample('Shell · run both trials', runSlide) +
    `<p>The slide holds at zero for the first trial. After reset, its absolute target advances 5 mm per control up to 150 mm. The tile must stay within 15 mm of (80, 0, 20) mm for three consecutive controls. Each trial has at most 48 controls, or 2.4 s.</p>
    <p>Check for a timeout on hold, success on push and <code>reset verified</code>. A positive final margin alone cannot establish the full hold. <a href="https://github.com/WeichenFan/LeanSim/blob/3311b014409e4c0ddbf5ee186bfa2b2195ced884/docs/custom_task.md">See the scene and step loop ↗</a></p>
    <h3>3. Compare two gripper commands</h3>
    <p>This optional test needs an authorized Panda specification and collision files. A URDF alone is insufficient. If you have only the checkout, you can <a href="#cloning">fit a slide policy</a> or <a href="#rl">train on a drawer</a> without external robot data.</p>` +
    details('Prepare the Panda and run the lift',
      `<p>Set <code>DATA</code> to your local installation. Set the two robot paths before importing <code>leapsim</code> and use a writable cache. See the <a href="https://github.com/WeichenFan/LeanSim/blob/3311b014409e4c0ddbf5ee186bfa2b2195ced884/docs/quickstart.md#lift-a-mesh-with-franka">Franka lift instructions ↗</a>.</p>` +
      sample('Shell · local robot inputs', robotPaths) +
      `<p>Under <code>Robots/franka/</code> in the bake directory, check for both <code>.sdf.npz</code> and <code>.samples.npz</code> for each of the eight links from <code>panda_link0</code> to <code>panda_link7</code>, the hand and both fingers.</p>
      <p>The cube has a 40 mm edge and mass of 50 g. The tool offset is 100 mm along the hand’s local z axis. Both arms receive the same approach, descent, pause and lift.</p>` +
      sample('Python · open fingers versus a closing command', pairedLift, 'py') +
      `<p>The array has 98 controls, two worlds and eight commands. Each row contains seven joint angles in radians followed by one opening fraction. World 0 stays open. Starting at index 55, world 1 requests 48% opening. The target changes in one step. The simulated fingers take time to move.</p>
      <p>The goal requires an 80 mm rise for five consecutive controls. Compare your two success flags with the reference pattern <code>[False, True]</code>. Inverse kinematics checks the tool endpoints. The simulation tests the intervening motion. This position controller does not model motor heating.</p>`) +
    `<p><a href="#own-task">Import a different object, check a trajectory or train an actor ↗</a></p>
    <h3>Recorded comparison · Transfer to a tray</h3>
    <p>The separate recording below tests a longer motion and a placement goal. The source revision used in this guide omits the original transfer script.</p>` +
    `<div class="fg-pair">
      <a href="tabletop.html" class="fg-image"><img src="static/tabletop/zoom.webp" alt="Watch the paired tray experiment with an illustrated Franka gripper and cube." width="1280" height="720"></a>
      <div><div class="fg-label">One fixed start · H100 simulation</div>
        <p><strong>201.3 mm</strong> of lift at 5.85 s. The cube moved <strong>199.8 mm</strong> toward the tray by 8.15 s. With open fingers it stayed on the table.</p>
        <a href="tabletop.html">Compare both recordings ↗</a></div>
    </div>
` +
    details('How the archived tray comparison was scored',
      `<p>The script plans four tool poses and interpolates absolute joint targets. Each action holds seven angles in radians and one shared opening fraction. Both worlds use <code>realism="ideal"</code>. The cube moves through simulated contact.</p>
    <div class="fg-timing">
      <div><b>0–54</b><span>Approach with both grippers fully open.</span></div>
      <div><b>55–154</b><span>Request 48% opening in the transfer world. Raise the arm, move 20 cm along +Y and lower it. Keep the control fully open.</span></div>
      <div><b>155 onward</b><span>Open both. Stop each world on success or at the 195-command limit.</span></div>
    </div>
    <div class="fg-timing fg-decisions">
      <div><b>Transfer</b><span>163 actions · 164 poses · 8.15 s<br><code>[true, true, true]</code></span></div>
      <div><b>Open control</b><span>195 actions · 196 poses · 9.75 s<br><code>[false, false, true]</code></span></div>
    </div>
    <p>The flags in <code>region_support_open</code> mean fit, support and opening, in that order. The paired replay ends at the transfer’s final pose. Later retreat and long-term stability remain untested.</p>` +
    details('How do the flags and motion checks work?',`<p>For five consecutive controls the full cube must fit the receiver-local region with 1 mm clearance, the receiver must provide at least 0.1 N of support within 45° of upward at the final substep, and finger joint 1 must lie within 1 mm of 39.9 mm. The tray’s scoring box extends above its low walls.</p>
      <p>During the closure request, check <code>transfer.lift_run</code> for at least five consecutive samples with the cube 80 mm or more above its reset height. Check <code>carry_run</code> for at least five consecutive samples meeting that height and a +Y displacement of at least 120 mm. At least one elevated sample needs positive normal impulse from both fingers. Both fingers must finish within the opening tolerance. Sampled loads alone cannot establish a continuous grip.</p>`) +
    `<p>There are 163 actions and 164 poses in the transfer. Pair pose <em>k</em> with action <em>k</em> when preparing a demonstration. Pose <em>k + 1</em> already contains the result. A single start cannot establish generalization.</p>`) +
    `<div class="action-links"><a href="#coverage">Browse task layouts ↗</a><a href="#cloning">Train on a separate slide task ↗</a><a href="#gpu">GPU batches ↗</a><a href="#setup">Installation ↗</a></div>`;
}

const families = [
  {slug:'libero', name:'LIBERO', prefix:'franka_kitchen', robot:'franka', ids:105, count:130,
    inputs:`<p>Start from an authorized <a href="https://github.com/Lifelong-Robot-Learning/LIBERO">LIBERO checkout</a> with assets, BDDL files and official initial states. Follow <code>leapsim/adapters/franka_kitchen/README.md</code> to export in a separate reference environment. Put the compiled scenes in a writable <code>LEAPSIM_FRANKA_KITCHEN_CACHE</code>. Each suite and index needs <code>task.json</code>, <code>model.npz</code> and <code>init.npz</code>.</p><p>These scenes use Panda OSC_POSE commands. For example, <code>franka_kitchen/spatial/0</code> maps to <code>kitchen/put_middle_bowl_on_plate</code>. Official starts and demonstration replay are separate inputs. This index gives no LIBERO policy scores.</p>`},
  {slug:'robodojo', name:'RoboDojo', prefix:'dual_x5', robot:'dual_x5', ids:42, count:42,
    inputs:`<p>Follow the ${dojoLink} instructions and review its benchmark terms. Use matching local layouts, traces, demonstrations and collision files. Before importing <code>leapsim</code>, set <code>LEAPSIM_X5_TASKS_ROOT</code>, <code>LEAPSIM_BAKED</code>, <code>LEAPSIM_TASKS42_DATA</code>, <code>LEAPSIM_FRANKA_SPEC</code>, <code>LEAPSIM_X5_TRACES</code> and <code>LEAPSIM_X5_DEMOS</code>. Set <code>LEAPSIM_X5_URDF</code> if needed.</p><p>The default X5 configuration requires the pitch-drive package. The motion comparison selects the original controllers with <code>realism="ideal"</code>. See <code>docs/quickstart.md</code> for the profile choices. The checker may use a different program layout from the scene. Inspect <code>scene["program_layout"]</code> when present.</p>`},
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
