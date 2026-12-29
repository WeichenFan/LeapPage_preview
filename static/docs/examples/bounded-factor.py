import numpy as np
from leancore.sets.poly_pz import PolyZonotope

region = PolyZonotope(center=np.array([1.]), generators=np.array([[2.]]),
    exponents=np.array([[2]]), remainder=np.array([.25]),
    factors=(("z", "bounded"),))
lo, hi = region.hull()
print(f"{lo[0]:.2f} to {hi[0]:.2f}")