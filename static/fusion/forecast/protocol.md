# Frozen one-frame boundary forecast

## Scope and selection

Compare one learned shape update against persistence at the next **supplied**
5 ms frame. This is a forecast of reconstructed contours, with no causal or
physical interpretation. Use five development shots 30421–30425. The entire
fresh set is 30426, 30427, 30428, 30429, 30430 and 30431, in that order.
No test metadata, availability checks or values have been inspected at freeze.
Use UKAEA FAIR-MAST Level 2 `equilibrium/{time,lcfs_r,lcfs_z,area}` only.
Report inaccessible or incomplete shots explicitly, without replacement.

Select timestamps from 0.10 through 0.40 s inclusive, allowing 1 ns at each
endpoint. Require finite, strictly increasing times. Strip paired trailing NaNs
only. Reject a missing interior point, fewer than 24 vertices plus closure,
non-positive radius, non-simple or non-closed polygon, non-positive or missing
area, or consecutive gap above the smaller of 0.15 m and four times the median
edge length. Use the native LeapSim closure and intersection checks. Report
every rejected index. Keep each original adjacent valid pair separated by
5 ms ± 5 µs. Do not bridge gaps. The target must itself be valid for scoring.

## Development and model

The five development records were used for both model selection and fitting.
Leave-one-shot-out exploration tested memory lengths 1, 3, 6 and harmonics
0, 2, 6. The largest equal-shot development mean gain occurred at length 3
and six harmonics. One further comparison at that setting tried unbounded
updates, a hard 10 mm vertex RMS limit, and smooth attenuation at 10 mm.
The hard limit gave the largest mean gain. These choices are exploratory.
Use only the following fixed model on every test shot.

1. Sample each past polygon at 512 uniform periodic arc positions starting
   from its first stored vertex, preserving the original traversal order.
2. Use the three most recent consecutive shape changes, newest first.
   Each is a two-coordinate difference between consecutive sampled shapes,
   filtered to its constant and first six real Fourier harmonics. Fit one
   scalar coefficient per lag, shared across coordinates and arc positions.
   Time, shot identity, repeat flags, future geometry and probe data are absent
   from the model inputs.
3. For fitting, project each filtered change and the actual next change onto
   the present polygon's unit normals, calculated from centered differences.
   A training row is a complete three-lag history with a target. Let `X` and
   `y` denote the resulting 512-by-3 and 512-by-1 arrays per row. Give each
   development shot equal total weight and each row within a shot equal weight.
   Starting at zero coefficients, perform 40 iteratively reweighted ridge
   solves. Each row weight is its original weight divided by
   `sqrt(mean((X beta - y)^2) + (0.001 m)^2)`. The constant ridge multiplier is
   0.10 times the original-weight average of `sqrt(mean(y^2) + (0.001 m)^2)`.
   The row normal equations use means across the 512 samples.
4. Fit on 57, 52, 57, 57 and 57 complete histories, respectively. The frozen
   coefficients are `[0.11569767273045059, 0.04310135256067881, 0.21492585888120844]`.
   Evaluate the predicted Cartesian displacement at the **original** last
   polygon's vertex arc positions. Scale the entire field down uniformly
   if its RMS magnitude over vertices exceeds 10 mm. Add it to the full
   original polygon, retaining unresolved detail.
5. Predict the unmodified previous contour on insufficient history or an
   invalid candidate. Count these fallbacks and every zero update with zero
   gain. Record the unbounded magnitude, scale, status and separate errors.
   No tuning, retraining, retries on difficult targets, selective omissions
   or choice of alternate learner after access to test files.

## Metric and decision

The score for a single contour pair is the square root of the pooled mean
of squared nearest-**segment** distances from 256 equally spaced arc samples
in each direction, anchored at each first vertex. All 512 distances enter
equally. Use millimetres. It is a finite quadrature, with no worst-case bound.
Persistence and the update always use the identical target and denominator.

Define paired gain as persistence error minus forecast error. The primary
endpoint is the unweighted mean, across available test shots with at least
one pair, of each shot's mean paired gain, **including ties and repetitions**.
Positive values indicate lower mean sampled error. A zero or negative gain
is no improvement. Missing shots make the comparison incomplete. Report
every shot's means, medians, 95th percentiles and maxima, paired median
and win/loss counts, including ties within 1e-9 mm. Pooled results are
secondary. A difference of marginal medians is distinct from paired median gain.

Sensitivity subsets use exact array equality after validation. Report
changed targets, identical targets and the narrower set with full history
and all four transitions changed. Never join across removed frames.
These subsets condition on the observed outcome and cannot be used to
select a prediction online. No confidence intervals, claims across populations
or physical-performance claims are supported by the selected shots.

## Source and licence

UK Atomic Energy Authority, [FAIR-MAST Level 2](https://ukaea.github.io/fair-mast/level2-data.html).
See the [dataset paper](https://doi.org/10.1016/j.softx.2024.101869).
The generated data and comparisons are shared under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
Changes consist of selecting reconstructed contours, computing harmonic
updates, calculating errors and summarizing consecutive-frame comparisons.
