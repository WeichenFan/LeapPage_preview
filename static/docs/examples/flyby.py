import numpy as np
from leancore.orbit import flyby

v = np.array([1., 0., 0.])
out = flyby(v, [0, 0, 0], [0, 0, 1], periapsis=1, mu=1)
angle = np.degrees(np.arccos(out[0] / np.linalg.norm(out)))
print(f"{angle:.1f} degrees")
print(f"{np.linalg.norm(out):.3f} m/s")