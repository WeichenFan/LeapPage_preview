import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 6, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .una .rcp 2,
    .bin .mul 1 6,
    .una .rcp 4,
    .bin .mul 3 8,
    .bin .add 7 9,
    .una .rcp 10,
    .bin .mul 0 11,
    .una .rcp 5,
    .bin .add 10 13,
    .una .rcp 14,
    .bin .mul 0 15,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4070000000000000 (256) 1],
  [12, 16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 19⟩, ⟨.le, 1, 20⟩, ⟨.ge, 2, 21⟩, ⟨.le, 2, 22⟩, ⟨.ge, 3, 19⟩, ⟨.le, 3, 20⟩, ⟨.ge, 4, 21⟩, ⟨.le, 4, 22⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩]⟩
def stepGraph : Graph := ⟨2, 6, [
    .una .rcp 4,
    .bin .mul 3 8,
    .una .rcp 6,
    .bin .mul 5 10,
    .bin .add 9 11,
    .una .rcp 12,
    .bin .mul 2 13,
    .una .rcp 7,
    .bin .add 12 15,
    .una .rcp 16,
    .bin .mul 2 17,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4070000000000000 (256) 1],
  [14, 18], [⟨.ge, 2, 19⟩, ⟨.le, 2, 20⟩, ⟨.ge, 3, 21⟩, ⟨.le, 3, 22⟩, ⟨.ge, 4, 23⟩, ⟨.le, 4, 24⟩, ⟨.ge, 5, 21⟩, ⟨.le, 5, 22⟩, ⟨.ge, 6, 23⟩, ⟨.le, 6, 24⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩]⟩
def stepIds : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
