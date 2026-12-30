import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 0, 0, [
    .state 0,
    .state 1,
    .bin .sub 0 1,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 2 3,
    .bin .sub 0 4,
    .bin .add 1 4,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1],
  [5, 6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 8⟩]⟩
def stepGraph : Graph := ⟨2, 0, [
    .bin .sub 0 1,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 2 3,
    .bin .sub 0 4,
    .bin .add 1 4,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1],
  [5, 6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 8⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
