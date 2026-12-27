import numpy as np
from leapcore.compiler import ir

ir.reset()
x, v = ir.var(0), ir.var(1)
next_v = v - 0.1 * x
step = ir.Program("spring", 2, [x + 0.1 * next_v, next_v])
states = np.array([[1., 0.], [-1., 0.]])
print(ir.eval_np(step, states).round(3).tolist())