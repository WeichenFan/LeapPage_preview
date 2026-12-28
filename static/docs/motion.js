import {sample, table, details} from './shared.js';

const wing = `from leapsim.examples import wing_wake

wake = wing_wake.trace(0., 65, 171, 59.)
print(wake.xyz.shape)
print(f"{wake.distance_m[-1]:.1f} m in {wake.age_s[-1]:.4f} s")
print("Port tip core in metres", wake.spine[0, 0])
print("First starboard filament", wake.xyz[1, 0, 0])`;

const run = 'python -m leapsim.examples.seat_pulse --hz 1200 --brake-m-s2 8.4 --out stop.npz';

const read = `import numpy as np

with np.load("stop.npz", allow_pickle=False) as a:
    t = a["t_s"]
    q, angle = a["torso_m"], a["pitch_rad"]
    y = a["head_y_m"]
    i = np.argmin(y)
    print(f"Head lag at {t[i]:.4f} s = {1000*y[i]:+.2f} mm")
    print(f"Stop at {t[-1]:.6f} s = {a['speed_m_s'][-1]:.2f} m/s")
    print(f"Final head offset = {1000*y[-1]:+.2f} mm")
    np.testing.assert_allclose(y, q + 0.220*np.sin(angle), atol=1e-12)
    np.testing.assert_allclose(t[-1], 1.2 + 20.4/8.4)
    assert a["speed_m_s"][-1] == 0.0
    assert 0 < t[-1] - t[-2] < 1/1200`;

export function motion(header) {
  return header('Worked project', 'CPU · NumPy', 'Replay air and inertia',
    'Trace the smoke behind a sailplane and measure how far a hinged mass moves when its base speeds up.') +
    `<p class="small">Use a <a href="#setup">source installation</a> with both examples. Run Python and shell commands from the same directory. No film files or GPU are required.</p>
    <h3>1. Find the age of the wake</h3>
    <p>At scene time zero, sample 65 filaments per tip at 171 stations along 59 m of flight. The turn extends back before the opening frame.</p>` +
    sample('Python · sample both tips', wing, 'py') +
    `<p>Expect shape <code>(2, 65, 171, 3)</code> and a maximum age of <strong>2.0337 s</strong>. Index 0 selects port and 1 selects starboard. Coordinates in metres point right, forward and up in the current aircraft frame. The 59 m is path length flown by the aircraft.</p>
    <p>Change the first argument to <code>0.1</code> and compare the same index. A station samples a fixed age on a continuous plume. Tracking that index over time would mix different releases. The <a href="motion.html#wake">wake diagram</a> shows how rotation changes with radius.</p>
    <h3>2. Drive a spring-mounted fixture</h3>
    <p>Use a fresh output name. The drive adds 1.2 m/s over 80 ms. At 1.2 s, braking begins at 8.4 m/s².</p>` +
    sample('Shell · write the complete trace', run) +
    `<h3>3. Find the largest lag and the stop</h3>
    <p>Read the stored clock. The solver shortens its last interval to end exactly at zero car speed. The head offset already includes the motion of the slide.</p>` +
    sample('Python · check the position and time', read, 'py') +
    table(['Event', 'Time', 'Head offset in the car'], [
      ['Greatest lag', '0.2608 s', '−47.46 mm'],
      ['Car stops', '3.628571 s', '+24.17 mm']
    ]) +
    `<p>Positive displacement points forwards. The car has stopped while the head is still displaced. The <a href="motion.html#seat">seat diagram</a> uses selected samples from this run and a separate film clock.</p>` +
    details('Compare a second run',
      sample('Shell · coast after the pulse', 'python -m leapsim.examples.seat_pulse --out coast.npz') +
      `<p>Inspect the summary. The unbraked record ends at 1.2 s with speed 20.4 m/s. Both runs prescribe vehicle motion. The wake uses an idealized circulation and the fixture uses illustrative masses and springs. These checks establish internal consistency under those assumptions.</p>`) +
    `<div class="action-links"><a href="api.html#leapsim.examples.wing_wake.trace">Wing model ↗</a><a href="api.html#leapsim.examples.seat_pulse.run">Seat model ↗</a><a href="https://github.com/WeichenFan/LeapSim/blob/a6d9db48ebe9d82e826f81f9cb5bf42b76f481eb/docs/wing_and_seat.md">Derivations and tests ↗</a></div>`;
}
