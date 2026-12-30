import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨7, 0, 6, [
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .act 4,
    .act 5,
    .bin .add 0 1,
    .bin .add 2 6,
    .bin .add 3 7,
    .bin .add 4 8,
    .bin .add 5 9,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 10 11 12 11,
    .bin .sub 12 13,
    .bin .add 12 14,
    .bin .mul 0 1,
    .bin .mul 1 2,
    .bin .mul 2 3,
    .bin .mul 3 4,
    .bin .mul 4 5],
  [15, 14, 16, 17, 18, 19, 20], [⟨.ge, 0, 11⟩, ⟨.le, 0, 11⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 12⟩, ⟨.ge, 5, 11⟩, ⟨.le, 5, 12⟩]⟩
def stepGraph : Graph := ⟨7, 6, [
    .bin .add 7 8,
    .bin .add 9 13,
    .bin .add 10 14,
    .bin .add 11 15,
    .bin .add 12 16,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 17 18 19 18,
    .bin .sub 19 20,
    .bin .add 19 21,
    .bin .mul 7 8,
    .bin .mul 8 9,
    .bin .mul 9 10,
    .bin .mul 10 11,
    .bin .mul 11 12],
  [22, 21, 23, 24, 25, 26, 27], [⟨.ge, 7, 18⟩, ⟨.le, 7, 18⟩, ⟨.ge, 8, 18⟩, ⟨.le, 8, 19⟩, ⟨.ge, 9, 18⟩, ⟨.le, 9, 19⟩, ⟨.ge, 10, 18⟩, ⟨.le, 10, 19⟩, ⟨.ge, 11, 18⟩, ⟨.le, 11, 19⟩, ⟨.ge, 12, 18⟩, ⟨.le, 12, 19⟩]⟩
def stepIds : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
