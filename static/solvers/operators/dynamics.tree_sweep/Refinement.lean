import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 4, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .bin .add 3 4,
    .bin .mul 0 3,
    .bin .add 1 6,
    .bin .sub 7 2,
    .una .rcp 5,
    .bin .mul 8 9,
    .bin .sub 0 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4014000000000000 (5) 1],
  [13], [⟨.ge, 0, 12⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 16⟩, ⟨.le, 4, 14⟩, ⟨.ge, 5, 16⟩, ⟨.le, 5, 17⟩]⟩
def stepGraph : Graph := ⟨1, 4, [
    .bin .add 3 4,
    .bin .mul 0 3,
    .bin .add 1 6,
    .bin .sub 7 2,
    .una .rcp 5,
    .bin .mul 8 9,
    .bin .sub 0 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4014000000000000 (5) 1],
  [13], [⟨.ge, 0, 12⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 16⟩, ⟨.le, 4, 14⟩, ⟨.ge, 5, 16⟩, ⟨.le, 5, 17⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
