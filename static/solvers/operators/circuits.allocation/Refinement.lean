import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 5, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .add 0 1,
    .bin .add 2 3,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 5 7,
    .bin .mul 8 8,
    .bin .mul 4 6,
    .bin .add 9 10,
    .una .sqrt 11,
    .bin .add 8 12,
    .una .rcp 13,
    .bin .mul 4 14,
    .state 0,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1],
  [15], [⟨.ge, 16, 17⟩, ⟨.le, 16, 18⟩, ⟨.ge, 0, 18⟩, ⟨.le, 0, 19⟩, ⟨.ge, 1, 18⟩, ⟨.le, 1, 19⟩, ⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 18⟩, ⟨.le, 4, 19⟩]⟩
def stepGraph : Graph := ⟨1, 5, [
    .bin .add 1 2,
    .bin .add 3 4,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 6 8,
    .bin .mul 9 9,
    .bin .mul 5 7,
    .bin .add 10 11,
    .una .sqrt 12,
    .bin .add 9 13,
    .una .rcp 14,
    .bin .mul 5 15,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1],
  [16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 18⟩, ⟨.le, 1, 19⟩, ⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 18⟩, ⟨.le, 4, 19⟩, ⟨.ge, 5, 18⟩, ⟨.le, 5, 19⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 17, 18, 19]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
