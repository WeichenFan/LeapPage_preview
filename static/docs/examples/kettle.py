from leapcore.appliance import make

panel = make("kettle", instance="rapid").scene("control")
state = panel.reset[None]
for depth, water in [(0, 1), (.009, 1), (.009, 1), (.009, 0)]:
    sample = panel.sample(travel_m=depth, water=water)
    state = panel.step(state, sample)
    print(f"{state[0, panel.slot('heat_W')]:.1f} W")