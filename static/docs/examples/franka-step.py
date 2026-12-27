import leapsim as ls
arm = ls.make("franka", num_envs=2, device="cpu", T=100)
try:
    start, _ = ls.reset(arm, seed=0)
    targets = start[:, :7].copy()
    targets[1, 1] += 0.10
    for _ in range(100):
        state, *_ = arm.step(targets)
    delta = state[1, :7] - state[0, :7]
    print(f"Hold drift q1 {state[0, 1] - start[0, 1]:+.5f} rad")
    print(f"Extra motion q1 {delta[1]:+.5f} rad")
    print(f"Extra motion q3 {delta[3]:+.5f} rad")
finally:
    arm.close()