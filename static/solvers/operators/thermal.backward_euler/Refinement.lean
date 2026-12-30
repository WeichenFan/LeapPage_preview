import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨3, 1, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 3 4,
    .bin .mul 1 5,
    .bin .add 0 2,
    .bin .mul 3 7,
    .bin .add 6 8,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 3 10,
    .bin .add 4 11,
    .una .rcp 12,
    .bin .mul 9 13,
    .bin .mul 3 14,
    .bin .add 0 15,
    .una .rcp 5,
    .bin .mul 16 17,
    .bin .add 2 15,
    .bin .mul 17 19,
    .lit 0x3f50000000000000 (1) 1024],
  [18, 14, 20], [⟨.ge, 0, 4⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 4⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 21⟩, ⟨.le, 3, 4⟩]⟩
def stepGraph : Graph := ⟨3, 1, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 3 4,
    .bin .mul 1 5,
    .bin .add 0 2,
    .bin .mul 3 7,
    .bin .add 6 8,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 3 10,
    .bin .add 4 11,
    .una .rcp 12,
    .bin .mul 9 13,
    .bin .mul 3 14,
    .bin .add 0 15,
    .una .rcp 5,
    .bin .mul 16 17,
    .bin .add 2 15,
    .bin .mul 17 19,
    .lit 0x3f50000000000000 (1) 1024],
  [18, 14, 20], [⟨.ge, 0, 4⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 4⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 21⟩, ⟨.le, 3, 4⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
