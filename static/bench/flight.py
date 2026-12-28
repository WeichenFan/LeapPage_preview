"""Check the two Gate 13 figures offline. Python 3.9+, no data files.

Run python flight.py for the analytical and quadrature checks. Add --samples
to repeat the fixed 4,096-draw check with NumPy. All inputs are stipulated.
This checks two projected offsets and a prescribed reversible contact pulse.
It does not reconstruct the camera, weather, flight dynamics or a vehicle test.
"""

import argparse
import json
import math


def check(x, expected, tol, name):
    if not math.isfinite(x) or abs(x-expected) > tol:
        raise ValueError(f"{name} gave {x}, expected {expected} within {tol}")


def wind(samples=False):
    # One independent Gaussian pair of velocity components per path. Subtracting
    # the nominal centre removes the deterministic trajectory at every horizon.
    if samples:
        import numpy as np
        z = np.random.default_rng(63).normal(size=(4096, 2))
    results = []
    for p, x, z_up, count in ((.5, 8.83057516886606, 4.768510591187672, 2061),
                              (.9, 16.094745197170106, 8.691162406471857, 3663)):
        r = math.sqrt(-2*math.log1p(-p))
        axes = [3*s*r for s in (2.50, 1.35)]
        for a, ref in zip(axes, (x, z_up)):
            check(a, ref, 1e-12, "3 s semiaxis")
        dr = r/10000
        # Independent polar integration of the standard bivariate density.
        def radial(i):
            u = i*dr
            return u*math.exp(-u*u/2)
        mass = dr*(math.fsum(radial(i) for i in range(1,10000)) + radial(10000)/2)
        check(mass, p, 1e-8, "integrated probability")
        row = dict(probability=p, semiaxes_m_at_3s=axes, integrated=mass)
        if samples:
            original = (z*z).sum(axis=1) <= r*r
            for h in (.125, .625, 1., 2., 3.):
                offset = h*z*np.array([2.50, 1.35])
                inside = ((offset/(np.array(axes)*h/3))**2).sum(axis=1) <= 1.
                if not np.array_equal(inside, original):
                    raise ValueError("Membership changed with horizon")
            check(int(original.sum()), count, 0, "fixed sample count")
            row.update(seed=63, draws=len(z), inside=int(original.sum()))
        results.append(row)
    return results


def contact():
    # Positive direction is forward. The faster cart pushes the vehicle.
    M, m, V, W, T, F = 1500., 300., 19.2, 22.8, .080, 45000.
    n = 8000
    dt = T/n
    omega = 2*math.pi/T
    momentum, energy = M*V+m*W, .5*(M*V*V+m*W*W)
    J = stroke = stored = prev_force = max_stroke = max_stored = residual = 0.
    v, w = V, W
    for i in range(1,n+1):
        t = i*dt
        force = F*math.sin(math.pi*t/T)**2
        # Direct trapezoidal integration, compared to the formulas in the figure.
        rel = w-v
        J += .5*(prev_force+force)*dt
        v, w = V+J/M, W-J/m
        stroke += .5*(rel+w-v)*dt
        stored += .5*(prev_force*rel+force*(w-v))*dt
        prev_force = force
        exact_J = F/2*(t-math.sin(omega*t)/omega)
        exact_stroke = (W-V)*t-(1/M+1/m)*F/2*(t*t/2+(math.cos(omega*t)-1)/omega**2)
        check(v, V+exact_J/M, 3e-7, "vehicle velocity")
        check(w, W-exact_J/m, 3e-7, "cart velocity")
        check(stroke, exact_stroke, 3e-9+2e-7*abs(exact_stroke), "stroke")
        check(M*v+m*w, momentum, 1e-8, "total momentum")
        if stored < -1e-7:
            raise ValueError("Negative stored work")
        residual = max(residual, abs(.5*(M*v*v+m*w*w)+stored-energy))
        max_stroke, max_stored = max(max_stroke, stroke), max(max_stored, stored)
        if i == n//2:
            check(force, 45000., 1e-8, "peak force")
            check(v-w, 0., 1e-9, "relative speed at peak compression")
    check(J, 1800., 1e-6, "vehicle impulse")
    check(max_stroke*1000, 101.18050088900699, 3e-5, "peak compression in mm")
    check(stroke, 0., 1e-9, "release")
    check(max_stored, 1620., 2e-4, "peak stored energy")
    check(residual, 0., 2e-4, "energy balance")
    check(v, 20.4, 1e-9, "vehicle at release")
    check(w, 16.8, 1e-9, "cart at release")
    return dict(intervals=n, impulse_Ns=[J,-J], release_m_s=[v,w],
                max_stroke_mm=1000*max_stroke, peak_stored_J=max_stored,
                max_energy_error_J=residual, momentum_kg_m_s=momentum)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", action="store_true", help="Also check the NumPy seed-63 draws")
    print(json.dumps({"wind":wind(parser.parse_args().samples), "contact":contact()},
                     indent=2, allow_nan=False))
