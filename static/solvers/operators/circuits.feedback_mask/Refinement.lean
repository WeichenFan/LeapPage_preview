import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 2, 1, [
    .state 0,
    .inp 0,
    .inp 1,
    .act 0,
    .bin .mul 1 3,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 3,
    .bin .mul 0 6,
    .bin .add 4 7,
    .bin .mul 2 3,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1,
    .lit 0x0000000000000000 (0) 1],
  [8, 9], [⟨.ge, 0, 10⟩, ⟨.le, 0, 11⟩, ⟨.ge, 1, 10⟩, ⟨.le, 1, 11⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 11⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 5⟩]⟩
def stepGraph : Graph := ⟨2, 3, [
    .bin .mul 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 6 4,
    .bin .mul 0 7,
    .bin .add 5 8,
    .bin .mul 3 4,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1,
    .lit 0x0000000000000000 (0) 1],
  [9, 10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩, ⟨.ge, 4, 13⟩, ⟨.le, 4, 6⟩]⟩
def stepIds : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
