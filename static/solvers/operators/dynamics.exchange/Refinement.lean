import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨8, 3, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .inp 0,
    .inp 1,
    .inp 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [8, 1, 9, 10, 4, 11, 6, 11], [⟨.ge, 0, 12⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 13⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 13⟩, ⟨.ge, 5, 12⟩, ⟨.le, 5, 13⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 13⟩, ⟨.ge, 7, 12⟩, ⟨.le, 7, 13⟩, ⟨.ge, 8, 12⟩, ⟨.le, 8, 13⟩, ⟨.ge, 9, 12⟩, ⟨.le, 9, 13⟩, ⟨.ge, 10, 12⟩, ⟨.le, 10, 13⟩]⟩
def stepGraph : Graph := ⟨8, 3, [
    .lit 0x0000000000000000 (0) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [8, 1, 9, 10, 4, 11, 6, 11], [⟨.ge, 0, 12⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 13⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 13⟩, ⟨.ge, 5, 12⟩, ⟨.le, 5, 13⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 13⟩, ⟨.ge, 7, 12⟩, ⟨.le, 7, 13⟩, ⟨.ge, 8, 12⟩, ⟨.le, 8, 13⟩, ⟨.ge, 9, 12⟩, ⟨.le, 9, 13⟩, ⟨.ge, 10, 12⟩, ⟨.le, 10, 13⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
