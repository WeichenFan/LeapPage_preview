import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 2, 0, [
    .inp 0,
    .inp 1,
    .lit 0x4010c152382d7365 (4716158501352293) 1125899906842624,
    .bin .mul 0 2,
    .bin .mul 1 3,
    .bin .mul 1 4,
    .bin .mul 1 5,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3eb0000000000000 (1) 1048576],
  [6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 7⟩]⟩
def stepGraph : Graph := ⟨1, 2, [
    .lit 0x4010c152382d7365 (4716158501352293) 1125899906842624,
    .bin .mul 1 3,
    .bin .mul 2 4,
    .bin .mul 2 5,
    .bin .mul 2 6,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3eb0000000000000 (1) 1048576],
  [7], [⟨.ge, 1, 8⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 8⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
