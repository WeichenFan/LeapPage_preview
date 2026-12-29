import {sample, table, details} from './shared.js';

const install = `python3 -m venv .venv
. .venv/bin/activate
python -m pip install -e '.[cuda12,first-order]'
DATA="$PWD/robot-inputs"
export LEAPSIM_FRANKA_SPEC="$DATA/tasks42/franka_spec.json"
export LEAPSIM_BAKED="$DATA/baked"`;

const prepare = String.raw`python -m leapsim.examples.prepare_object --demo --out NEW --name cube \
  --scale-m .001 --mass .05 --friction .8 --xy .4 0 --expect-m .04 .04 .04`;

const proxy = String.raw`D="$(mktemp -d)"
printf '%s\n' 'v 0 0 0' 'v 40 0 0' 'v 40 30 0' 'v 0 30 0' 'f 1 2 3 4' > "$D/panel.obj"
python -m leapsim.examples.prepare_object "$D/panel.obj" --out BOX --name panel \
  --scale-m .001 --mass .012 --friction .5 --xy .4 0 \
  --box-m .04 .03 .005 --expect-m .04 .03 .005 \
  --provenance "Assumed 5 mm thickness for a planar example"`;

const inspect = `import json
from pathlib import Path
import leapsim as ls
from leapsim.examples.own_table import build_world

w = build_world("NEW/object.json", robot="panda", lift_m=.03, hold_steps=3)
scene = ls.validate(w)
body = scene["objects"][w.goal.object]
report = json.loads(Path("NEW/report.json").read_text(encoding="utf-8"))
if body["sha256"] != report.get("object_sha256"):
    raise ValueError("The loaded mesh differs from the prepared object")
print(scene["profile"], body["position"], body["mass_kg"])
print(scene["action_spec"]["names"], scene["action_spec"]["units"])
print(scene["goal_check"])
spec = scene["action_spec"]
print("Seconds per control", spec["control_dt_s"])
for values in zip(spec["names"], spec["units"], spec["limits"],
                  spec["suggested_max_delta"]):
    print(*values)`;

const train = String.raw`python -m leapsim.examples.own_table --object NEW/object.json --robot panda \
  --lift-m .03 --hold-steps 3 --num-envs 4 --horizon 16 --seed 7 \
  --updates 2 --learn-gripper --output learned.npz`;

const replay = String.raw`python -m leapsim.examples.own_table --object NEW/object.json --robot panda \
  --lift-m .03 --hold-steps 3 --num-envs 4 --horizon 16 --seed 9 \
  --actor learned.npz --output replay.npz`;

const read = `import json
import numpy as np

for path in ("learned.npz", "replay.npz"):
    with np.load(path, allow_pickle=False) as z:
        m = json.loads(z["metadata_json"].item())
        keep = z["valid"]
        t = np.arange(keep.shape[0])[:, None]
        np.testing.assert_array_equal(keep, t < z["lengths"])
        end = z["terminated"] | z["truncated"]
        np.testing.assert_array_equal(end, t + 1 == z["lengths"])
        np.testing.assert_array_equal(z["bootstrap"],
                                      keep & ~(z["terminated"] | z["task_failure"]))
        np.testing.assert_allclose(np.where(keep, z["reward"], 0).sum(axis=0), z["returns"])
        print(m["policy"], m["seed"], keep.sum(), z["returns"])
        print("Successes", z["terminated"].sum(), "Timeouts", z["time_limit"].sum())
        if m.get("robot") == "panda":
            slides = z["next_obs"][keep][:, 7:9]
            print("Finger travel in m", slides.min(axis=0), slides.max(axis=0))
        for j, sign in enumerate(m["close_sign"]):
            if sign:
                a = z["action"][keep][:, j]
                print(m["action_names"][j], m["action_units"][j], a.min(), a.max())`;

const custom = `import numpy as np
import leapsim as ls
from leapsim.examples import own_table, policy_batch

world = own_table.build_world("NEW/object.json", robot="panda")
world.set_goal(ls.Goal.lifted("cube", by=.04, hold_steps=4))

def reward(next_obs, action, info):
    margin = info["term_margins"][:, 0]
    partial = np.clip(1 + margin / .04, 0, 1)
    return info["success"].astype(float) + .1 * partial

def policy(obs, hold, active, rng):
    target = hold.copy()
    target[active, 0] += np.clip(.08 - obs[active, 0], -.005, .005)
    return target

batch = policy_batch.run(world, num_envs=4, horizon=16, seed=7,
                         reward=reward, policy=policy, output="custom.npz")
print(batch.lengths, batch.returns)`;

const native = String.raw`python -m leapsim.examples.policy_batch --task kitchen/put_middle_bowl_on_plate \
  --num-envs 4 --horizon 16 --seed 7 --reward dense --updates 2 --output kitchen.npz

python -m leapsim.examples.policy_batch --task table/put_banana_in_bowl \
  --num-envs 4 --horizon 16 --seed 7 --reward dense --updates 2 --output bowl.npz`;

const tests = String.raw`python -m unittest -v tests.sim.test_prepare_object \
  tests.sim.test_policy_batch tests.sim.test_own_table`;

function assets() {
  return details('Set up Panda, DROID or X5',
    `<p>For Panda, use the <a href="#tabletop">Franka specification and link bakes</a> from an authorized installation. Adjust <code>DATA</code> before importing <code>leapsim</code>. For CUDA 13 change <code>cuda12</code> to <code>cuda13</code>. Run commands from the checkout root in one shell.</p>` +
    sample('Shell · CUDA 12 and PyTorch', install) +
    `<p>Check the CUDA runtime, headers, NVRTC and cuBLAS before training. A fresh replay process can still need cuBLAS even when the actor runs on CPU. If Linux cannot locate <code>libcudart</code>, <code>libnvrtc</code> or <code>libcublas</code>, add the matching library directories to <code>LD_LIBRARY_PATH</code> before starting Python. A toolkit may use <code>$CUDA_HOME/lib64</code>. NVIDIA wheels may store each library separately.</p>` +
    table(['World robot','Local input','Absolute command'],[
      ['<code>panda</code>', 'Franka spec and <code>Robots/franka/</code> bakes', 'Seven angles in radians, then opening from 0 closed to 1 open'],
      ['<code>droid</code>', '<code>LEAPSIM_FRANKA_ROBOTIQ_DATA</code> containing <code>droid_spec.json</code> and <code>LEAPSIM_DROID_BAKED</code> for link bakes', 'Seven angles in radians, then closure from 0 open to 1 closed'],
      ['<code>x5</code>', '<code>LEAPSIM_X5_URDF</code> pointing to <code>X5A.urdf</code> with meshes and the default pitch drives installed', 'Six angles in radians, then two independent finger travels in metres']
    ]) +
    `<p class="small">Change the robot in the inspection, training and replay steps together. Each robot needs its own actor. Check placement and reach again when changing arms.</p>`);
}

function nativeTasks() {
  return `<h3>Use a task from the catalog</h3>
    <p>Already have a licensed task? Skip the object import. Follow the input link for your adapter and pass its task name to <code>policy_batch</code>. Its own success checker still decides the outcome.</p>` +
    table(['Inputs and example task','Action row','Closing command'],[
      ['<a href="#coverage/libero">LIBERO</a><br><code>kitchen/put_middle_bowl_on_plate</code>', 'Six normalized pose deltas and a gripper sign', '+1 closes, −1 opens, 0 holds'],
      ['<a href="#coverage/robolab">RoboLab</a><br><code>table/put_banana_in_bowl</code>', 'Seven joint angles in radians and a closure fraction', 'Increase toward 1'],
      ['<a href="#coverage/robodojo">RoboDojo</a><br><code>table/push_t_block_onto_target</code>', 'Left then right, each with six joint angles in radians and one opening fraction', 'Decrease toward 0']
    ]) +
    details('Run the two native examples',
      sample('Shell · separate licensed inputs', native) +
      `<p>For RoboDojo, replace the task name in either command with <code>table/push_t_block_onto_target</code> and choose a fresh output. These commands leave the gripper at hold. Add <code>--learn-gripper</code> to explore finger commands. The optional <code>dense</code> reward adds progress toward a small auxiliary target on one arm coordinate to native success. A positive return alone says little about object placement.</p>`);
}

export function ownTask(header) {
  return header('Worked project', 'Custom World · CUDA', 'Build your own lift task',
    'Put a mesh on a table, give the robot a height goal and train a small policy. Compare finger targets with measured slide positions, then check the lift separately.') +
    `<p class="small">Use a matching <a href="https://github.com/WeichenFan/LeanSim">LeanSim checkout</a> on Linux with Python 3.10+, a compatible NVIDIA GPU and licensed robot files. The importer and scene inspection run on CPU. Training uses CUDA physics and a CPU PyTorch learner. Without robot files, start with the <a href="#tabletop">included slide</a>.</p>` +
    assets() +
    `<h3>1. Give the object a scale</h3>
    <p>Start with a 40 mm cube at (0.40, 0) m. Assign a mass of 50 g and a friction coefficient of 0.8. Use a new directory for each import.</p>` +
    sample('Shell · generate the cube', prepare) +
    `<p>Check <code>NEW/report.json</code> for three 0.04 m spans. The editable <code>object.json</code> holds the arguments for <code>world.add_object(**spec)</code>. Its absolute mesh path points to <code>object.obj</code> in metres. Keep the report, spec and mesh together. Use a fresh filename for each archive.</p>` +
    details('Bring a mesh or choose a simple proxy',
      `<p>Replace <code>--demo</code> with your local OBJ, STL or numeric V/F NPZ path. Use right-handed Z-up coordinates. Give metres per source unit with <code>--scale-m</code>, once or in XYZ order. Check each final span with <code>--expect-m</code>. Enter your own mass, friction and XY position.</p>
      <p>The prepared OBJ keeps positions and triangles. Collision and inertia use a single convex hull, so cavities fill in. No texture or visual shell is imported. Disconnected, open or planar surfaces need repair or an explicit approximation.</p>` +
      sample('Shell · give a flat panel an assumed thickness', proxy) +
      `<p>Check <code>BOX/report.json</code> for the source issue and assumption. <code>--box-m</code> replaces the shape with a centred box using full XYZ lengths. Source offsets are discarded. The original file is untouched. Continue below with the cube.</p>`) +
    `<h3>2. Inspect the robot and goal</h3>` +
    sample('Python · check the scene on CPU', inspect, 'py') +
    `<p>For the cube, expect an initial origin near (0.40, 0, 0.0202) m and mass 0.05 kg. For Panda check seven angles and one opening fraction. A consistent scene can still put the object out of reach.</p>
    <p>The goal requires the origin to rise 30 mm for three consecutive controls. A dip resets the count. The reward pays the rise divided by 30 mm, clipped to [−1, 1], plus one on success. A 15 mm rise earns 0.5. Tilting or bouncing can raise the origin without a secure grasp.</p>` +
details('Check a Panda trajectory before training',
      `<p>After the cube inspection, save this code as <code>path_demo.py</code> in a writable directory beside <code>NEW</code> and run <code>python path_demo.py</code>. The first run writes <code>panda-targets.npz</code> if absent. Further runs read the file. Use a different file name to try your own targets.</p>
      <p>Supply <code>action</code> as a numeric array with one row per 0.05 s and eight columns. Include the matching <code>names</code> and <code>units</code> as string arrays, plus <code>dt_s</code> as a scalar. Give seven absolute angles in radians and one opening fraction. The first row is the first command after reset.</p>` +
      sample('Python · read and check joint commands', "\"\"\"Run this file after preparing NEW/object.json and the Panda inputs.\"\"\"\nfrom pathlib import Path\nimport numpy as np\nimport leapsim as ls\nfrom leapsim.examples.own_table import build_world\n\n\ndef read_targets(path, spec, start):\n    with np.load(path, allow_pickle=False) as z:\n        rows = z[\"action\"]\n        if (z[\"names\"].tolist() != spec[\"names\"] or z[\"units\"].tolist() != spec[\"units\"]\n                or z[\"dt_s\"].item() != spec[\"control_dt_s\"]):\n            raise ValueError(\"Check command names, units and time step\")\n    if (rows.ndim != 2 or rows.shape[1] != 8 or len(rows) < 3\n            or rows.dtype.kind not in \"iuf\" or not np.isfinite(rows).all()):\n        raise ValueError(\"Supply at least three finite rows of eight absolute commands\")\n    lo, hi = np.asarray(spec[\"limits\"]).T\n    if np.any((rows < lo) | (rows > hi)):\n        raise ValueError(\"Command outside joint range\")\n    steps = np.diff(np.vstack([start, rows]), axis=0)\n    if np.any(np.abs(steps) > np.asarray(spec[\"suggested_max_delta\"]) + 1e-12):\n        raise ValueError(\"Reduce command increments or add intermediate samples\")\n    return rows\n\n\ndef run(path):\n    world = build_world(\"NEW/object.json\", robot=\"panda\")\n    scene = ls.validate(world)\n    spec = scene[\"action_spec\"]\n    start = np.r_[scene[\"q0\"][:7], 1.0]  # This Panda resets fully open.\n    if not path.exists():\n        rows = np.tile(start, (64, 1))\n        rows[:, 7] = np.linspace(1.0, .48, len(rows))\n        with path.open(\"xb\") as out:\n            np.savez(out, action=rows, names=spec[\"names\"],\n                     units=spec[\"units\"], dt_s=spec[\"control_dt_s\"])\n    rows = read_targets(path, spec, start)\n    world = build_world(\"NEW/object.json\", robot=\"panda\", horizon=len(rows))\n    with ls.make(world, num_envs=1, device=\"cuda\", auto_reset=False) as env:\n        env.reset(seed=7)\n        for k, row in enumerate(rows):\n            sent = env.limit_action(row[None, :])\n            np.testing.assert_allclose(sent[0], row, rtol=0, atol=1e-9)\n            obs, reward, success, timeout, info = env.step(sent)\n            if success[0] or timeout[0]:\n                break\n        print(k + 1, success[0], timeout[0], sent[0, 7], obs[0, 7:9])\n\n\nif __name__ == \"__main__\":\n    run(Path(\"panda-targets.npz\"))", 'py') +
      `<p>The file fixes the horizon. The example takes up to 64 controls, or 3.2 s, to go from fully open to 48% open at the initial arm pose. It tests the command path only. The final line gives the number of controls, success, timeout, last requested opening and both measured finger slides in metres.</p>
      <p>The reader checks the reset-to-first step and every later change against <code>suggested_max_delta</code>. These increments are exploration settings. They give no guarantee of collision clearance or actual joint speed. Recheck with the intended scene and compare against the <a href="#tabletop">paired lift</a> for a moving arm.</p>`) +
    details('Write your own goal, reward and policy',
      `<p>Here the goal changes to 40 mm for four controls. The reward reads the signed height margin after each action. The policy receives the flat pre-action state, current hold targets, active rows and a seeded generator. This probe nudges joint one and leaves the fingers at hold.</p>` +
      sample('Python · custom callbacks', custom, 'py') +
      `<p>Return one finite reward per world and one absolute action row per world. A supplied policy collects transitions with zero updates. To learn with this reward, replace <code>policy=policy</code> with <code>updates=2, learn_gripper=True</code> and choose a new output. This trains the built-in actor. A custom callback has no trainable weights here.</p>`) +
    `<h3>3. Train and replay</h3>
    <p>Run four worlds for up to 16 controls each. At 20 Hz that is 0.8 seconds per rollout. The two batches at seeds 7 and 8 each make one TD(0) actor–critic update. The archive holds the weights and a fresh sampled batch at seed 9.</p>
    <p><b>How much can the fingers close?</b> In this Panda World the opening starts at 1. The learner changes the target by at most 0.01 per control. Even at this rate, 16 controls can only reach 0.84. Reaching the scripted lift’s 0.48 requires at least 52 closing commands. Allow extra time for approach, lift and hold. Increase <code>--horizon</code> in both commands and choose fresh outputs for longer trials.</p>` +
    sample('Shell · learn arm and finger commands', train) +
    `<p>Run the same scene at seed 9 using the saved actor’s mean output. Removing policy noise changes the commands, so the trajectories may differ.</p>` +
    sample('Shell · evaluate the saved actor', replay) +
    details('Choose a controller',
      `<p>With no updates, the sampler explores around hold. Add <code>--probe</code> alone to test a small joint command. The sampler and learner leave fingers at hold unless you opt in with <code>--learn-gripper</code>.</p>
      <p>A positive output from the learner requests closure before conversion to native units. Continuous commands limit target changes to at most five percentage points or 1 mm per step and obey tighter World limits. In the kitchen a residual magnitude of 0.02 or less requests hold. The adapter applies its own rate limiter. These are command bounds. Actual finger motion depends on the mechanism and contact.</p>
      <p>For Python replay, pass <code>policy=policy_batch.load_actor("learned.npz")</code> to <code>own_table.run</code> or <code>policy_batch.run</code>. The archive carries the gripper convention. The loader checks the live layout during collection. The actor archive supports inference. It omits the critic and optimizer needed to resume training. A World with the same names and dimensions can still use different geometry, mass or goals. Keep the inspected inputs and goal fixed for a matched comparison.</p>`) +
    `<h3>4. Read the result</h3>
    <p>After a zero exit, an agent can parse the last line of standard output as JSON. Open the numeric archive to check each world. For each transition array the first two axes are control step and world.</p>` +
    sample('Python · verify the masks and inspect finger targets', read, 'py') +
    `<p>Filter <code>obs</code>, <code>action</code>, <code>reward</code> and <code>next_obs</code> with <code>valid</code>. Each world’s final valid step includes its ending transition. Each file can contain up to 64 valid transitions here. In the Panda World the opening request is a fraction. Columns 7 and 8 of <code>next_obs</code> give the two simulated slide positions in metres, counting from zero. Count lifts using <code>terminated</code>.</p>` +
    details('Interpret episode endings',
      `<p>In this collector <code>terminated</code> marks success. <code>truncated</code> covers <code>time_limit</code>, <code>caller_cut</code> and a definitive <code>task_failure</code> on DualX5. The saved <code>bootstrap</code> mask allows value continuation at time limits and caller cuts. Success, task failure and padding exclude it.</p>`) +
    nativeTasks() +
    `<h3>Check a short run</h3>
    <p>With finger exploration enabled, each custom cube scene produced 64 valid transitions in the last training batch and another 64 in replay. Neither run completed a lift. Use this short test to check collection and replay before increasing the horizon.</p>
    <p>The same workflow ran on 130 LIBERO layouts and 120 RoboLab layouts. Three RoboLab layouts also reported success with the arm held still. Check the starting state and run a stationary baseline before attributing success to the policy.</p>` +
    details('Check a code change on CPU',
      sample('Shell · run focused tests with PyTorch', tests) +
      `<p>The nine importer tests check scale, bad meshes and file preservation. The sixteen batch and tabletop tests include controlled states to exercise episode endings. A one-step reward for closing verifies the learned direction. The replay tests reject changed layouts and incompatible actor arrays.</p>`) +
    details('Fix a missing input or a rejected archive',
      `<p><strong>Missing mesh.</strong> After moving the object directory, update the absolute mesh path in <code>object.json</code>. Check scale and local origin if the object falls outside the table.</p>
      <p><strong>Missing robot.</strong> Set the input paths before import. Check the baked link files and select one CuPy build that matches CUDA.</p>
      <p><strong>Rejected actor.</strong> Use a new training archive with explicit actor metadata. Compare robot, object order, task, profile, action units and observation layout. A file from exploration alone contains no trained weights. Choose a new output path for every run.</p>`) +
    `<div class="action-links"><a href="#tabletop">Compare a scripted lift ↗</a><a href="#coverage">Browse native tasks ↗</a><a href="#cloning">Learn from demonstrations ↗</a></div>`;
}
