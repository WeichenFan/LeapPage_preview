import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨4, 10, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .inp 8,
    .inp 9,
    .bin .mul 1 4,
    .bin .mul 2 5,
    .bin .add 10 11,
    .bin .mul 3 6,
    .bin .add 12 13,
    .bin .sub 0 7,
    .bin .mul 8 15,
    .bin .mul 9 14,
    .bin .add 16 17,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 18 19,
    .una .neg 1,
    .bin .mul 20 21,
    .una .neg 2,
    .bin .mul 20 23,
    .una .neg 3,
    .bin .mul 20 25,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [22, 24, 26, 20], [⟨.ge, 0, 19⟩, ⟨.le, 0, 27⟩, ⟨.ge, 1, 28⟩, ⟨.le, 1, 29⟩, ⟨.ge, 2, 28⟩, ⟨.le, 2, 29⟩, ⟨.ge, 3, 28⟩, ⟨.le, 3, 29⟩, ⟨.ge, 4, 28⟩, ⟨.le, 4, 29⟩, ⟨.ge, 5, 28⟩, ⟨.le, 5, 29⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 29⟩, ⟨.ge, 7, 19⟩, ⟨.le, 7, 27⟩, ⟨.ge, 8, 19⟩, ⟨.le, 8, 27⟩, ⟨.ge, 9, 19⟩, ⟨.le, 9, 29⟩]⟩
def stepGraph : Graph := ⟨4, 10, [
    .bin .mul 5 8,
    .bin .mul 6 9,
    .bin .add 14 15,
    .bin .mul 7 10,
    .bin .add 16 17,
    .bin .sub 4 11,
    .bin .mul 12 19,
    .bin .mul 13 18,
    .bin .add 20 21,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 22 23,
    .una .neg 5,
    .bin .mul 24 25,
    .una .neg 6,
    .bin .mul 24 27,
    .una .neg 7,
    .bin .mul 24 29,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [26, 28, 30, 24], [⟨.ge, 4, 23⟩, ⟨.le, 4, 31⟩, ⟨.ge, 5, 32⟩, ⟨.le, 5, 33⟩, ⟨.ge, 6, 32⟩, ⟨.le, 6, 33⟩, ⟨.ge, 7, 32⟩, ⟨.le, 7, 33⟩, ⟨.ge, 8, 32⟩, ⟨.le, 8, 33⟩, ⟨.ge, 9, 32⟩, ⟨.le, 9, 33⟩, ⟨.ge, 10, 32⟩, ⟨.le, 10, 33⟩, ⟨.ge, 11, 23⟩, ⟨.le, 11, 31⟩, ⟨.ge, 12, 23⟩, ⟨.le, 12, 31⟩, ⟨.ge, 13, 23⟩, ⟨.le, 13, 33⟩]⟩
def stepIds : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
