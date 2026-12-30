import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 3, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .mul 1 3,
    .bin .add 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 5 8,
    .ite .gt 7 8 6 9,
    .bin .mul 1 10,
    .bin .add 0 11,
    .bin .sub 10 2,
    .bin .mul 13 13,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 14 15,
    .una .rcp 3,
    .bin .mul 16 17,
    .bin .sub 12 18,
    .lit 0x4024000000000000 (10) 1,
    .lit 0x4000000000000000 (2) 1],
  [19], [⟨.ge, 0, 8⟩, ⟨.le, 0, 20⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 8⟩, ⟨.le, 2, 6⟩, ⟨.ge, 3, 6⟩, ⟨.le, 3, 21⟩]⟩
def stepGraph : Graph := ⟨1, 3, [
    .bin .mul 1 3,
    .bin .add 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 5 8,
    .ite .gt 7 8 6 9,
    .bin .mul 1 10,
    .bin .add 0 11,
    .bin .sub 10 2,
    .bin .mul 13 13,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 14 15,
    .una .rcp 3,
    .bin .mul 16 17,
    .bin .sub 12 18,
    .lit 0x4024000000000000 (10) 1,
    .lit 0x4000000000000000 (2) 1],
  [19], [⟨.ge, 0, 8⟩, ⟨.le, 0, 20⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 8⟩, ⟨.le, 2, 6⟩, ⟨.ge, 3, 6⟩, ⟨.le, 3, 21⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
