import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨3, 1, 1, [
    .act 0,
    .inp 0,
    .state 0,
    .bin .mul 1 2,
    .bin .mul 0 2,
    .state 1,
    .bin .add 4 5,
    .state 2,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [3, 6, 7], [⟨.ge, 2, 8⟩, ⟨.le, 2, 9⟩, ⟨.ge, 5, 8⟩, ⟨.le, 5, 9⟩, ⟨.ge, 7, 10⟩, ⟨.le, 7, 11⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 9⟩, ⟨.ge, 0, 12⟩, ⟨.le, 0, 9⟩]⟩
def stepGraph : Graph := ⟨3, 2, [
    .bin .mul 0 3,
    .bin .mul 0 4,
    .bin .add 1 6,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [5, 7, 2], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 11⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 9⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 9⟩]⟩
def stepIds : List Nat := [4, 3, 0, 5, 6, 1, 7, 2, 8, 9, 10, 11, 12]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
