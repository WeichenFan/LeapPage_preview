import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨4, 3, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .sub 1 0,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 4 5,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 3 7 6 4,
    .bin .sub 0 2,
    .bin .sub 8 9,
    .lit 0x4071100000000000 (273) 1,
    .lit 0x4072c00000000000 (300) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [0, 10, 8, 7], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 7⟩, ⟨.le, 3, 13⟩]⟩
def stepGraph : Graph := ⟨4, 3, [
    .bin .sub 4 0,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 7 8,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 6 10 9 7,
    .bin .sub 0 5,
    .bin .sub 11 12,
    .lit 0x4071100000000000 (273) 1,
    .lit 0x4072c00000000000 (300) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [0, 13, 11, 10], [⟨.ge, 0, 14⟩, ⟨.le, 0, 15⟩, ⟨.ge, 4, 14⟩, ⟨.le, 4, 15⟩, ⟨.ge, 5, 14⟩, ⟨.le, 5, 15⟩, ⟨.ge, 6, 10⟩, ⟨.le, 6, 16⟩]⟩
def stepIds : List Nat := [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
