# LeanSim

[Explore the experiments](https://leansim.org/#subjects) · [Watch the films](https://leansim.org/films.html) · [LeanSim repository](https://github.com/WeichenFan/LeanSim)

Change a physical parameter in one of 36 interactive experiments, then inspect the equation, assumptions and numerical checks. The [law library](https://leansim.org/#archive) connects 50 simulated tasks and a Voyager flyby to their models and sources.

- [Prediction radii](https://leansim.org/guide.html#materials/radius) calibrate a tolerance on nine synthetic observations. Compare [held pushes on four surfaces](https://leansim.org/pushing.html).
- [Liquid argon](https://leansim.org/liquid.html) compares the shape of a neighbour distribution and the number of neighbours. Run the [MDAnalysis check](https://leansim.org/guide.html#materials/argon).
- [Rock waves](https://leansim.org/granite.html), [dielectric response](https://leansim.org/dielectric.html) and [sound absorption](https://leansim.org/acoustic.html) test how well an earlier measurement predicts a new condition.
- [Solar power](https://leansim.org/solar.html) compares resistance corrections on 400 held scans. [Reproduce the calculations](https://leansim.org/solar-example.zip).
- [G1 width](https://leansim.org/width.html) and [target-fitting rate](https://leansim.org/rate.html) distinguish a completed training run from a confirmed walking result.
- [Freeze a forecast](https://leansim.org/guide.html#materials/forecast) before scoring observations. Compare [dry soil](https://leansim.org/retention.html), [wooden blocks](https://leansim.org/rocking.html) and [brick wear](https://leansim.org/abrasion.html).
- [Hot steel](https://leansim.org/stiffness.html), [resonance](https://leansim.org/bendingmodes.html), [flow curves](https://leansim.org/rheology.html) and [ice growth](https://leansim.org/freezing.html) test where a model stops working.
- [G1 tracking](https://leansim.org/reliability.html) separates learning, transfer and forecast calibration. [Replay the analysis](https://leansim.org/guide.html#rl/tracking) and compare [reward weights](https://leansim.org/blend.html) and [changing commands](https://leansim.org/commands.html).
- [G1 walking](https://leansim.org/#learning) lets you replay five policies in MuJoCo and follow one NablaPO training run across 16 recorded evaluations.
- [Ink and graphite](https://leansim.org/writing.html) compares a rolling ballpoint and a sliding pencil at three loads. Inspect the volume balance and download the frame data.
- [Crystal vibrations](https://leansim.org/#crystal) compares two modes of a periodic chain against their analytical frequencies.
- [Plasma control](https://leansim.org/fusion.html) separates a dimensionless control experiment from retrospective comparisons with reconstructed plasma boundaries.
- [Theory](https://leansim.org/theory.html) traces 937 Lean statements to their sources and assumptions. The proofs address the stated mathematical models. Numerical accuracy and agreement with measurements need separate evidence.
- [Thermal expansion](https://leansim.org/monel.html) compares three predictions with five held measurements of one rod.
- [Learning experiments](https://leansim.org/g1.html) compare G1 learning across 288 runs. A [separate study](https://leansim.org/reward.html) tests when to switch a reachability reward.
- [Graphite films](https://leansim.org/fragments.html) compare a single flake with two fragments at the same wear volume.
- [G1 rewards](https://leansim.org/g1-reward.html) show how a tighter tracking reward changed the outcome in 24 matched groups.
- [Metal wires](https://leansim.org/wires.html), [optical glass](https://leansim.org/glass.html) and [liquid viscosity](https://leansim.org/viscosity.html) let you compare a prediction with a second specimen, a printed calculation and conflicting measurements.
- [Material evidence](https://leansim.org/realism.html) compares a fitted rod with an independent specimen and distinguishes printed calculations from measurements. Download one study and reproduce the errors with LeanSim.
- [Thermal properties](https://leansim.org/thermal.html), [pencil wear](https://leansim.org/graphite.html) and [spring dynamics](https://leansim.org/oscillator.html) show how material selection, wear assumptions and numerical resolution affect predictions.
- [Rubber relaxation](https://leansim.org/memory.html), [ceramic strength](https://leansim.org/ceramics.html) and [impact mechanics](https://leansim.org/impact.html) test a model at later times, at a new laboratory or at a higher speed.
- [G1 reward shape](https://leansim.org/matched.html) compares a correction probability with a smooth control. Explore [training windows](https://leansim.org/horizon.html) separately.
- [Audit a forecast](https://leansim.org/evidence.html) compares repeated steel indentations and impacts. [Pencil fracture](https://leansim.org/lead.html#motion) connects published break forces to the motion of a released lead.
- [Matched G1 runs](https://leansim.org/short.html) compare a joint correction score with a smooth reward at 48 control steps.

## Documentation

Follow the worked projects for [GPU batches](https://leansim.org/guide.html#gpu), [behavior cloning](https://leansim.org/guide.html#cloning), [PPO](https://leansim.org/guide.html#rl), [material accuracy](https://leansim.org/guide.html#materials) and [model extensions](https://leansim.org/guide.html#extend).

Use the [guide](https://leansim.org/guide.html) for installation, a CPU quickstart and 14 short tutorials, including a [robotics guide](https://leansim.org/guide.html#robotics). Search the [API reference](https://leansim.org/api.html) by name, argument or subject. The [agent guide](https://leansim.org/guide.html#agents) provides 57 tasks, structured documentation and a [downloadable kit](https://leansim.org/leansim-examples.zip) with 50 scripts and expected results. Running the scripts requires a LeanSim checkout.

## Run locally

Serve this directory over HTTP and open [the local preview](http://localhost:8000/). Use a browser with JavaScript and WebGL 2 for the interactive replays. No training or installation of the simulator is required.

```sh
python3 -m http.server 8000 --bind 127.0.0.1
```

## Credits

LeanSim Team created the Gate, Worlds, Grains and Dawn stills. The flight reconstruction uses [NASA/JPL Horizons](https://ssd.jpl.nasa.gov/horizons/). Spacecraft imagery is courtesy of NASA/JPL-Caltech. The G1 experiments use [NablaPO](https://github.com/sailab-ai/NablaPO) and a [Unitree model](https://github.com/google-deepmind/mujoco_menagerie/tree/f3b6013629c7b94f8ee93fd977b161fa8350f9bc/unitree_g1) under the [Unitree Robotics license](static/humanoid/LICENSE-G1.txt). The crystal analysis uses [MDAnalysis](https://www.mdanalysis.org/citations/).

The [plasma study](https://leansim.org/fusion.html) credits [UKAEA FAIR-MAST](https://ukaea.github.io/fair-mast/level2-data.html), [fusion-sim](https://github.com/d-burg/fusion-sim) and [TORAX](https://github.com/google-deepmind/torax) and describes the data adaptations. See each experiment for references, terms and limits. The bundled fonts retain their SIL Open Font License texts in `static/fonts`.

For research and education. All robot trials shown here are simulations.
