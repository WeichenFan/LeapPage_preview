import torch
from leapcore.compiler import ir
from leapcore.compiler.torch_step import TorchStep
ir.reset()
x, u = ir.var(0), ir.act(0)
apply = TorchStep(ir.Program("gain", 1, [0.5*x + 2*u], n_act=1))
state = torch.tensor([[2.]])
control = torch.tensor([[1.]], requires_grad=True)
for _ in range(3):
    state = apply(state, actions=control)
state.sum().backward()
print(f"Final state {state.item():.2f}")
print(f"Derivative {control.grad.item():.2f}")