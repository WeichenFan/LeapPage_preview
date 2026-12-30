import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 1, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .bin .sub 0 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 3 4 5 4,
    .bin .sub 2 1,
    .ite .gt 7 4 5 4,
    .bin .mul 0 6,
    .bin .sub 5 6,
    .bin .mul 2 10,
    .bin .add 9 11,
    .bin .mul 1 8,
    .bin .sub 5 8,
    .bin .mul 2 14,
    .bin .add 13 15,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12, 16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 18⟩]⟩
def stepGraph : Graph := ⟨2, 1, [
    .bin .sub 0 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 3 4 5 4,
    .bin .mul 0 6,
    .bin .sub 5 6,
    .bin .mul 2 8,
    .bin .add 7 9,
    .bin .sub 2 1,
    .ite .gt 11 4 5 4,
    .bin .mul 1 12,
    .bin .sub 5 12,
    .bin .mul 2 14,
    .bin .add 13 15,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [10, 16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 18⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 11, 12, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
