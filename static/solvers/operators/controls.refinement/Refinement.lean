import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 2, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .bin .mul 2 3,
    .bin .mul 1 4,
    .bin .sub 0 5,
    .bin .mul 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 8 7,
    .bin .mul 1 9,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0xbff0000000000000 (-1) 1],
  [6, 10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 8⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 12⟩]⟩
def stepGraph : Graph := ⟨2, 2, [
    .bin .mul 2 3,
    .bin .mul 1 4,
    .bin .sub 0 5,
    .bin .mul 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 8 7,
    .bin .mul 1 9,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0xbff0000000000000 (-1) 1],
  [6, 10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 8⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 12⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
