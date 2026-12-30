import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨3, 3, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .inp 2,
    .una .abs 1,
    .una .abs 4,
    .bin .mul 0 3,
    .bin .mul 1 3,
    .bin .mul 0 4,
    .bin .add 9 10,
    .bin .add 2 6,
    .bin .add 5 7,
    .bin .mul 12 13,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1],
  [8, 11, 14], [⟨.ge, 0, 15⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 19⟩, ⟨.le, 2, 18⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 18⟩]⟩
def stepGraph : Graph := ⟨3, 3, [
    .bin .mul 0 3,
    .bin .mul 1 3,
    .bin .mul 0 4,
    .bin .add 7 8,
    .una .abs 1,
    .una .abs 4,
    .bin .add 2 10,
    .bin .add 5 11,
    .bin .mul 12 13,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1],
  [6, 9, 14], [⟨.ge, 0, 15⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 19⟩, ⟨.le, 2, 18⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 18⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 10, 11, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
