import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 4, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .bin .mul 0 3,
    .bin .add 1 5,
    .bin .sub 6 2,
    .una .rcp 4,
    .bin .mul 7 8,
    .bin .sub 0 9,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 10 11,
    .bin .sub 4 3,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [12], [⟨.ge, 0, 11⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 17⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 16⟩, ⟨.ge, 13, 18⟩]⟩
def stepGraph : Graph := ⟨1, 4, [
    .bin .mul 0 3,
    .bin .add 1 5,
    .bin .sub 6 2,
    .una .rcp 4,
    .bin .mul 7 8,
    .bin .sub 0 9,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 10 11,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 4 3,
    .lit 0x3fe0000000000000 (1) 2],
  [12], [⟨.ge, 0, 11⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 14⟩, ⟨.le, 1, 15⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 15⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 16⟩, ⟨.le, 4, 15⟩, ⟨.ge, 17, 18⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
