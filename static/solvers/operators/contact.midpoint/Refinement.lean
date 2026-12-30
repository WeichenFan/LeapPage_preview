import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 1, 0, [
    .state 0,
    .inp 0,
    .bin .add 0 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 2 3,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [4], [⟨.ge, 0, 5⟩, ⟨.le, 0, 6⟩, ⟨.ge, 1, 5⟩, ⟨.le, 1, 6⟩]⟩
def stepGraph : Graph := ⟨1, 1, [
    .bin .add 0 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 2 3,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [4], [⟨.ge, 0, 5⟩, ⟨.le, 0, 6⟩, ⟨.ge, 1, 5⟩, ⟨.le, 1, 6⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
