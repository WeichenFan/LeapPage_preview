from leapcore.thermal import Body, Link, Network

cells = [Body(10), Body(10)]
pair = Network(cells, [Link(0, 1, conductance=1)])
hot, cold = pair.step([[330, 290]], dt=1)[0]
print(f"{hot:.1f} K, {cold:.1f} K")
print(f"Heat transferred: {10 * (330 - hot):.1f} J")