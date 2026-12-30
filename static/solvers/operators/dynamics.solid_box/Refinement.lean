import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨8, 0, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .bin .mul 0 1,
    .bin .mul 2 4,
    .bin .mul 3 5,
    .bin .mul 2 2,
    .bin .mul 3 3,
    .bin .add 7 8,
    .bin .mul 6 9,
    .lit 0x3fb5555555555555 (1) 12,
    .bin .mul 10 11,
    .bin .mul 1 1,
    .bin .add 8 13,
    .bin .mul 6 14,
    .bin .mul 11 15,
    .bin .add 7 13,
    .bin .mul 6 17,
    .bin .mul 11 18,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4020000000000000 (8) 1],
  [0, 1, 2, 3, 6, 12, 16, 19], [⟨.ge, 0, 20⟩, ⟨.le, 0, 21⟩, ⟨.ge, 1, 22⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩]⟩
def stepGraph : Graph := ⟨8, 0, [
    .bin .mul 0 1,
    .bin .mul 2 8,
    .bin .mul 3 9,
    .bin .mul 2 2,
    .bin .mul 3 3,
    .bin .add 11 12,
    .bin .mul 10 13,
    .lit 0x3fb5555555555555 (1) 12,
    .bin .mul 14 15,
    .bin .mul 1 1,
    .bin .add 12 17,
    .bin .mul 10 18,
    .bin .mul 15 19,
    .bin .add 11 17,
    .bin .mul 10 21,
    .bin .mul 15 22,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4020000000000000 (8) 1],
  [0, 1, 2, 3, 10, 16, 20, 23], [⟨.ge, 0, 24⟩, ⟨.le, 0, 25⟩, ⟨.ge, 1, 26⟩, ⟨.le, 1, 27⟩, ⟨.ge, 2, 26⟩, ⟨.le, 2, 27⟩, ⟨.ge, 3, 26⟩, ⟨.le, 3, 27⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
