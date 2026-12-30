import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 4, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 4 2,
    .bin .sub 0 3,
    .bin .sub 1 3,
    .bin .mul 5 6,
    .bin .mul 2 7,
    .bin .add 8 9,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 4⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩]⟩
def stepGraph : Graph := ⟨1, 4, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 3,
    .bin .sub 1 4,
    .bin .sub 2 4,
    .bin .mul 6 7,
    .bin .mul 3 8,
    .bin .add 9 10,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [11], [⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 5⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 13⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
