import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 3, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .state 0,
    .bin .mul 0 1,
    .una .rcp 2,
    .bin .mul 4 5,
    .bin .add 3 6,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4020000000000000 (8) 1],
  [7], [⟨.ge, 3, 8⟩, ⟨.le, 3, 9⟩, ⟨.ge, 0, 8⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 14⟩]⟩
def stepGraph : Graph := ⟨1, 3, [
    .bin .mul 1 2,
    .una .rcp 3,
    .bin .mul 4 5,
    .bin .add 0 6,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4020000000000000 (8) 1],
  [7], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 13⟩, ⟨.le, 3, 14⟩]⟩
def stepIds : List Nat := [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
