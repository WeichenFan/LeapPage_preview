import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 0, 1, [
    .state 0,
    .state 1,
    .act 0,
    .lit 0x3fbaaaaaaaaaaaab (10416666666666667) 100000000000000000,
    .lit 0x3fd4000000000000 (5) 16,
    .bin .mul 2 3,
    .bin .add 1 5,
    .bin .mul 4 6,
    .bin .add 0 7,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [8, 6], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 10⟩]⟩
def stepGraph : Graph := ⟨2, 1, [
    .lit 0x3fbaaaaaaaaaaaab (10416666666666667) 100000000000000000,
    .lit 0x3fd4000000000000 (5) 16,
    .bin .mul 2 3,
    .bin .add 1 5,
    .bin .mul 4 6,
    .bin .add 0 7,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [8, 6], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 10⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
