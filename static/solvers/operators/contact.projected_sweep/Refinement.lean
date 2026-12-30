import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 2, 0, [
    .state 1,
    .inp 0,
    .inp 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 0 3,
    .bin .add 1 4,
    .una .neg 5,
    .bin .mul 3 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 7 8,
    .bin .mul 3 9,
    .bin .add 2 10,
    .una .neg 11,
    .bin .mul 3 12,
    .bin .max 13 8,
    .state 0,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1],
  [9, 14], [⟨.ge, 15, 8⟩, ⟨.le, 15, 16⟩, ⟨.ge, 0, 8⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩]⟩
def stepGraph : Graph := ⟨2, 2, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 1 4,
    .bin .add 2 5,
    .una .neg 6,
    .bin .mul 4 7,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 8 9,
    .bin .mul 4 10,
    .bin .add 3 11,
    .una .neg 12,
    .bin .mul 4 13,
    .bin .max 14 9,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1],
  [10, 15], [⟨.ge, 0, 9⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 17⟩, ⟨.le, 3, 16⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 16, 17]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
