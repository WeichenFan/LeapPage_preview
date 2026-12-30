import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨6, 2, 0, [
    .inp 0,
    .inp 1,
    .state 0,
    .state 1,
    .state 2,
    .bin .mul 0 2,
    .bin .mul 1 4,
    .bin .sub 5 6,
    .bin .mul 1 2,
    .bin .mul 0 4,
    .bin .add 8 9,
    .state 3,
    .state 4,
    .state 5,
    .bin .mul 0 11,
    .bin .mul 1 13,
    .bin .sub 14 15,
    .bin .mul 1 11,
    .bin .mul 0 13,
    .bin .add 17 18,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [7, 3, 10, 16, 12, 19], [⟨.ge, 2, 20⟩, ⟨.le, 2, 21⟩, ⟨.ge, 3, 20⟩, ⟨.le, 3, 21⟩, ⟨.ge, 4, 20⟩, ⟨.le, 4, 21⟩, ⟨.ge, 11, 22⟩, ⟨.le, 11, 23⟩, ⟨.ge, 12, 22⟩, ⟨.le, 12, 23⟩, ⟨.ge, 13, 22⟩, ⟨.le, 13, 23⟩, ⟨.ge, 0, 24⟩, ⟨.le, 0, 25⟩, ⟨.ge, 1, 24⟩, ⟨.le, 1, 25⟩]⟩
def stepGraph : Graph := ⟨6, 2, [
    .bin .mul 0 6,
    .bin .mul 2 7,
    .bin .sub 8 9,
    .bin .mul 0 7,
    .bin .mul 2 6,
    .bin .add 11 12,
    .bin .mul 3 6,
    .bin .mul 5 7,
    .bin .sub 14 15,
    .bin .mul 3 7,
    .bin .mul 5 6,
    .bin .add 17 18,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [10, 1, 13, 16, 4, 19], [⟨.ge, 0, 20⟩, ⟨.le, 0, 21⟩, ⟨.ge, 1, 20⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 20⟩, ⟨.le, 2, 21⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 22⟩, ⟨.le, 4, 23⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩, ⟨.ge, 6, 24⟩, ⟨.le, 6, 25⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩]⟩
def stepIds : List Nat := [6, 7, 0, 1, 2, 8, 9, 10, 11, 12, 13, 3, 4, 5, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
