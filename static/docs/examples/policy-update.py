import torch
from leansim.rl.first_order import action_window, regress_actions

actor = torch.nn.Linear(1, 1, bias=False)
torch.nn.init.zeros_(actor.weight)
opt = torch.optim.SGD(actor.parameters(), lr=0.5)
x = torch.ones(1, 1)
def step(s, a, t):
    return s, -(a[:, 0] - 1).square()
w = action_window(actor, x, 1, lambda s, t: s, step)
print(f"Initial action: {w.actions.item():.2f}")
regress_actions(actor, opt, w, w.targets(rms=0.25), passes=1)
print(f"Updated action: {actor(x).item():.2f}")