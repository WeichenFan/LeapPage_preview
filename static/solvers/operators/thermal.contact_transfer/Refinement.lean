import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨4, 0, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 0 4 5 4,
    .bin .mul 3 6,
    .bin .sub 1 2,
    .ite .gt 8 4 5 4,
    .bin .sub 5 9,
    .bin .mul 7 10,
    .bin .sub 5 3,
    .bin .mul 3 12,
    .bin .mul 0 12,
    .bin .mul 1 12,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc090000000000000 (-1024) 1],
  [0, 1, 2, 11], [⟨.ge, 0, 4⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 4⟩, ⟨.le, 3, 5⟩, ⟨.ge, 13, 4⟩, ⟨.le, 13, 4⟩, ⟨.ge, 14, 4⟩, ⟨.le, 14, 4⟩, ⟨.ge, 15, 4⟩, ⟨.le, 15, 4⟩]⟩
def stepGraph : Graph := ⟨4, 0, [
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 0 4 5 4,
    .bin .mul 3 6,
    .bin .sub 1 2,
    .ite .gt 8 4 5 4,
    .bin .sub 5 9,
    .bin .mul 7 10,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc090000000000000 (-1024) 1,
    .bin .sub 5 3,
    .bin .mul 3 14,
    .bin .mul 0 14,
    .bin .mul 1 14],
  [0, 1, 2, 11], [⟨.ge, 0, 4⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 4⟩, ⟨.le, 3, 5⟩, ⟨.ge, 15, 4⟩, ⟨.le, 15, 4⟩, ⟨.ge, 16, 4⟩, ⟨.le, 16, 4⟩, ⟨.ge, 17, 4⟩, ⟨.le, 17, 4⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 12, 13]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
