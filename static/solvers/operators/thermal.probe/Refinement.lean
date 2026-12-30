import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 3, 0, [
    .state 0,
    .inp 1,
    .inp 0,
    .bin .sub 2 0,
    .bin .mul 1 3,
    .bin .add 0 4,
    .inp 2,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 6 7 5 0,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [8], [⟨.ge, 0, 7⟩, ⟨.le, 0, 9⟩, ⟨.ge, 2, 7⟩, ⟨.le, 2, 9⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 10⟩, ⟨.ge, 6, 7⟩, ⟨.le, 6, 10⟩]⟩
def stepGraph : Graph := ⟨1, 3, [
    .bin .sub 1 0,
    .bin .mul 2 4,
    .bin .add 0 5,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 3 7 6 0,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [8], [⟨.ge, 0, 7⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 7⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 7⟩, ⟨.le, 3, 10⟩]⟩
def stepIds : List Nat := [0, 2, 1, 4, 5, 6, 3, 7, 8, 9, 10]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
