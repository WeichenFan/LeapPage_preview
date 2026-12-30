import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨3, 3, 0, [
    .state 0,
    .inp 0,
    .bin .add 0 1,
    .state 1,
    .inp 1,
    .bin .add 3 4,
    .state 2,
    .inp 2,
    .bin .add 6 7,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [2, 5, 8], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 3, 9⟩, ⟨.le, 3, 10⟩, ⟨.ge, 6, 9⟩, ⟨.le, 6, 10⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 12⟩, ⟨.ge, 7, 11⟩, ⟨.le, 7, 12⟩]⟩
def stepGraph : Graph := ⟨3, 3, [
    .bin .add 0 3,
    .bin .add 1 4,
    .bin .add 2 5,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [6, 7, 8], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 12⟩, ⟨.ge, 5, 11⟩, ⟨.le, 5, 12⟩]⟩
def stepIds : List Nat := [0, 3, 6, 1, 4, 7, 2, 5, 8, 9, 10, 11, 12]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
