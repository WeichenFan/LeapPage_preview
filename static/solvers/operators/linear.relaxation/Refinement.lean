import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨3, 8, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .bin .mul 1 6,
    .bin .sub 8 11,
    .una .rcp 3,
    .bin .mul 12 13,
    .bin .mul 6 14,
    .bin .sub 9 15,
    .bin .mul 2 7,
    .bin .sub 16 17,
    .una .rcp 4,
    .bin .mul 18 19,
    .bin .mul 7 20,
    .bin .sub 10 21,
    .una .rcp 5,
    .bin .mul 22 23,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4],
  [14, 20, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 25⟩, ⟨.le, 1, 26⟩, ⟨.ge, 2, 25⟩, ⟨.le, 2, 26⟩, ⟨.ge, 3, 27⟩, ⟨.le, 3, 26⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 26⟩, ⟨.ge, 5, 27⟩, ⟨.le, 5, 26⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 29⟩, ⟨.ge, 7, 28⟩, ⟨.le, 7, 29⟩, ⟨.ge, 8, 25⟩, ⟨.le, 8, 26⟩, ⟨.ge, 9, 25⟩, ⟨.le, 9, 26⟩, ⟨.ge, 10, 25⟩, ⟨.le, 10, 26⟩]⟩
def stepGraph : Graph := ⟨3, 8, [
    .bin .mul 1 6,
    .bin .sub 8 11,
    .una .rcp 3,
    .bin .mul 12 13,
    .bin .mul 6 14,
    .bin .sub 9 15,
    .bin .mul 2 7,
    .bin .sub 16 17,
    .una .rcp 4,
    .bin .mul 18 19,
    .bin .mul 7 20,
    .bin .sub 10 21,
    .una .rcp 5,
    .bin .mul 22 23,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4],
  [14, 20, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 25⟩, ⟨.le, 1, 26⟩, ⟨.ge, 2, 25⟩, ⟨.le, 2, 26⟩, ⟨.ge, 3, 27⟩, ⟨.le, 3, 26⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 26⟩, ⟨.ge, 5, 27⟩, ⟨.le, 5, 26⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 29⟩, ⟨.ge, 7, 28⟩, ⟨.le, 7, 29⟩, ⟨.ge, 8, 25⟩, ⟨.le, 8, 26⟩, ⟨.ge, 9, 25⟩, ⟨.le, 9, 26⟩, ⟨.ge, 10, 25⟩, ⟨.le, 10, 26⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
