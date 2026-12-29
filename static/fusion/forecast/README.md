# One-frame boundary forecasts

Mean error was **8.023 mm for persistence** and **8.117 mm for the learned
update**, averaged equally across four available test shots. Two of six
specified records were unavailable. All 217 usable pairs count. The update
had lower error on changed targets alone, a subset known only in hindsight.

Use [the measured summaries](results.json), [each paired prediction error](paired.csv),
[the frozen procedure](protocol.md) and [the input provenance](provenance.json).
These are distances to reconstructed contours at the next supplied time step.
They do not measure physical prediction accuracy.

UK Atomic Energy Authority, [FAIR-MAST Level 2](https://ukaea.github.io/fair-mast/level2-data.html).
See the [data paper](https://doi.org/10.1016/j.softx.2024.101869).
Reconstructed contours were selected, resampled, fitted and compared by
LeanSim. Derived data are available under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
