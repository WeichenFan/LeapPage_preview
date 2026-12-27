from leapsim.agentic.crystal import simulate

record = simulate()
print(record["n"], "sites,", record["frames"], "frames")
for wave in record["modes"]:
    print(wave["m"], f'{wave["fit_THz"]:.3f} THz')