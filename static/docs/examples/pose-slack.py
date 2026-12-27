import numpy as np
from lap.differentiable import graph, laws, laws_goal

problem = graph.Problem()
shift = problem.variable("shift", np.zeros(3))
rotation = graph.rotation_rows(problem.variable("turn", np.zeros(3)))
points = graph.transform(rotation, [[2, 0, 0], [4, 0, 0]], target=shift)
region = laws.Rows([[1, 0, 0]], [5])
slack = laws_goal.inside(laws.Cloud(points, eps=0), region)
for dx in (0., 2.):
    pose = np.array([dx, 0, 0, 0, 0, 0])
    value, jac = slack.at((pose, {}))
    print(f"{value[0]:.1f}, slope {jac[0, 0]:.1f}")