import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 2, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .bin .sub 2 0,
    .una .rcp 3,
    .bin .mul 4 5,
    .bin .add 1 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 7 8,
    .bin .sub 9 1,
    .bin .mul 3 10,
    .bin .add 0 11,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [12, 9], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 14⟩]⟩
def stepGraph : Graph := ⟨2, 2, [
    .bin .sub 2 0,
    .una .rcp 3,
    .bin .mul 4 5,
    .bin .add 1 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 7 8,
    .bin .sub 9 1,
    .bin .mul 3 10,
    .bin .add 0 11,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [12, 9], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 14⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
