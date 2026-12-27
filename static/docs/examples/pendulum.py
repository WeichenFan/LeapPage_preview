from leapsim.research.subjects import observe

small = observe("mechanics", 0)
large = observe("mechanics", 90)
print(f"{small:.4f} s -> {large:.4f} s")
print(f"{100 * (large / small - 1):.1f}% longer")