import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨3, 0, 8, [
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .act 4,
    .act 5,
    .act 6,
    .act 7,
    .bin .add 2 4,
    .bin .mul 0 8,
    .bin .add 3 5,
    .bin .mul 1 10,
    .bin .add 9 11,
    .lit 0xbfe0000000000000 (-1) 2,
    .bin .mul 12 13,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 14 15,
    .bin .add 6 7,
    .una .rcp 17,
    .bin .mul 6 18,
    .bin .mul 16 19,
    .bin .sub 16 20,
    .una .neg 14,
    .bin .max 22 15,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4040000000000000 (32) 1],
  [20, 21, 23], [⟨.ge, 0, 24⟩, ⟨.le, 0, 25⟩, ⟨.ge, 1, 24⟩, ⟨.le, 1, 25⟩, ⟨.ge, 2, 24⟩, ⟨.le, 2, 25⟩, ⟨.ge, 3, 24⟩, ⟨.le, 3, 25⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 24⟩, ⟨.le, 5, 25⟩, ⟨.ge, 6, 26⟩, ⟨.le, 6, 25⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 25⟩, ⟨.ge, 17, 27⟩, ⟨.le, 17, 28⟩]⟩
def stepGraph : Graph := ⟨3, 8, [
    .bin .add 5 7,
    .bin .mul 3 11,
    .bin .add 6 8,
    .bin .mul 4 13,
    .bin .add 12 14,
    .lit 0xbfe0000000000000 (-1) 2,
    .bin .mul 15 16,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 17 18,
    .bin .add 9 10,
    .una .rcp 20,
    .bin .mul 9 21,
    .bin .mul 19 22,
    .bin .sub 19 23,
    .una .neg 17,
    .bin .max 25 18,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4040000000000000 (32) 1],
  [23, 24, 26], [⟨.ge, 3, 27⟩, ⟨.le, 3, 28⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 28⟩, ⟨.ge, 5, 27⟩, ⟨.le, 5, 28⟩, ⟨.ge, 6, 27⟩, ⟨.le, 6, 28⟩, ⟨.ge, 7, 27⟩, ⟨.le, 7, 28⟩, ⟨.ge, 8, 27⟩, ⟨.le, 8, 28⟩, ⟨.ge, 9, 29⟩, ⟨.le, 9, 28⟩, ⟨.ge, 10, 29⟩, ⟨.le, 10, 28⟩, ⟨.ge, 20, 30⟩, ⟨.le, 20, 31⟩]⟩
def stepIds : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
