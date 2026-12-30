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
    .bin .sub 1 2,
    .una .rcp 3,
    .bin .mul 5 6,
    .bin .add 0 7,
    .bin .sub 5 4,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3f90000000000000 (1) 64],
  [8], [⟨.ge, 0, 10⟩, ⟨.le, 0, 11⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 10⟩, ⟨.le, 4, 17⟩, ⟨.ge, 9, 17⟩, ⟨.le, 9, 13⟩]⟩
def stepGraph : Graph := ⟨1, 4, [
    .bin .sub 1 2,
    .una .rcp 3,
    .bin .mul 5 6,
    .bin .add 0 7,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3f90000000000000 (1) 64,
    .bin .sub 5 4],
  [8], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 15⟩, ⟨.ge, 4, 9⟩, ⟨.le, 4, 16⟩, ⟨.ge, 17, 16⟩, ⟨.le, 17, 12⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 9, 10, 11, 12, 13, 14, 15, 16]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
