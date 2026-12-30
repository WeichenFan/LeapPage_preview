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
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 2 6 7 6,
    .una .neg 3,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 3 10,
    .bin .mul 8 11,
    .bin .add 9 12,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3f70000000000000 (1) 256],
  [13], [⟨.ge, 0, 14⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 10⟩, ⟨.ge, 4, 6⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 15⟩]⟩
def stepGraph : Graph := ⟨1, 5, [
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 2 6 7 6,
    .una .neg 3,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 3 10,
    .bin .mul 8 11,
    .bin .add 9 12,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3f70000000000000 (1) 256],
  [13], [⟨.ge, 0, 14⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 10⟩, ⟨.ge, 4, 6⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 15⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
