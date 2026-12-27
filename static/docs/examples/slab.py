"""A point-only LeapCore extension for a steady slab with constant conductivity."""
import numpy as np
from leapcore.compiler import ir
from leapcore.plugins import PhysicsFamily, register
from leapcore.sets.core.engine import CoreOperators

NAME = "example_slab_power"


def family(*, k):
    if not np.isfinite(k) or k <= 0:
        raise ValueError("k must be positive in W/(m K)")
    ir.reset()
    hot, cold, area, thickness = map(ir.inp, range(4))
    watts = float(k) * area * (hot - cold) / thickness
    model = ir.Program(NAME, 1, [watts], n_inp=4, state_names=["power_W"])

    def point(rows):
        u = np.asarray(rows, dtype=np.float64)
        if u.ndim != 2 or u.shape[1] != 4 or not len(u):
            raise ValueError("Expected rows [T1_K, T2_K, area_m2, thickness_m]")
        if not np.isfinite(u).all() or (u <= 0).any():
            raise ValueError("All four inputs must be finite and positive")
        y = ir.eval_np(model, np.zeros((len(u), 1)), inp_v=u)
        if not np.isfinite(y).all():
            raise ArithmeticError("Nonfinite power")
        return y[:, 0]

    def audit(rows, expected):
        np.testing.assert_allclose(point(rows), expected, rtol=1e-12, atol=1e-12)
        return {"checked_rows": len(rows), "certified": False}

    return PhysicsFamily(NAME, tuple(model.nodes), point, None, (), audit,
                         ("steady one-dimensional conduction",),
                         ("variable conductivity", "contact resistance", "set bounds"))


def main():
    register(NAME, family)
    op = CoreOperators().attach(NAME, k=2.0)
    rows = [[310, 300, 0.02, 0.01], [300, 310, 0.02, 0.01],
            [300, 300, 0.02, 0.01], [310, 300, 0.02, 0.02]]
    result = op.execute(NAME, "point", rows)
    np.testing.assert_allclose(result["value"], [40, -40, 0, 20])
    print("Watts", result["value"].tolist())
    print("Certified", result["certified"])
    for check, error in [
        (lambda: op.execute(NAME, "point", [[310, 300, 0.02, 0]]), ValueError),
        (lambda: op.execute(NAME, "point", rows, certify=True), ValueError),
        (lambda: CoreOperators(set_mode=True).attach(NAME, k=2.0), NotImplementedError),
    ]:
        try:
            check()
        except error:
            continue
        raise AssertionError("An unsupported request was accepted")
    print("Rejected invalid thickness, certification and set mode")


if __name__ == "__main__":
    main()
