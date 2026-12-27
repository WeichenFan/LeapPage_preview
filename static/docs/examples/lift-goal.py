import numpy as np
from leapsim import Goal

goal = Goal.lifted("cube", by=.05)
xyz = np.array([[0, 0, .13], [0, 0, .17]])
margins = goal.margin(xyz, initial=[0, 0, .1])
print(np.round(margins, 2).tolist())
print((margins >= 0).tolist())