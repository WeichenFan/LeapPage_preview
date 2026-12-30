import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 2, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .bin .sub 0 2,
    .una .rcp 3,
    .bin .mul 1 4,
    .bin .add 0 5,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩]⟩
def stepGraph : Graph := ⟨1, 2, [
    .bin .sub 0 2,
    .una .rcp 3,
    .bin .mul 1 4,
    .bin .add 0 5,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
