import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 5, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 2 4,
    .bin .add 3 6,
    .bin .mul 1 7,
    .bin .sub 0 8,
    .una .neg 5,
    .bin .sub 9 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .bin .add 10 13,
    .bin .sub 14 5,
    .bin .max 15 12,
    .bin .sub 14 16,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [17], [⟨.ge, 0, 18⟩, ⟨.le, 0, 19⟩, ⟨.ge, 1, 20⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 21⟩]⟩
def stepGraph : Graph := ⟨1, 5, [
    .bin .mul 2 4,
    .bin .add 3 6,
    .bin .mul 1 7,
    .bin .sub 0 8,
    .una .neg 5,
    .bin .sub 9 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .bin .add 10 13,
    .bin .sub 14 5,
    .bin .max 15 12,
    .bin .sub 14 16,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [17], [⟨.ge, 0, 18⟩, ⟨.le, 0, 19⟩, ⟨.ge, 1, 20⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 21⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
