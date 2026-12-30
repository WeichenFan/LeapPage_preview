import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 1, 0, [
    .inp 0,
    .una .rcp 0,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1],
  [1], [⟨.ge, 0, 2⟩, ⟨.le, 0, 3⟩]⟩
def stepGraph : Graph := ⟨1, 1, [
    .una .rcp 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1],
  [2], [⟨.ge, 1, 3⟩, ⟨.le, 1, 4⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
