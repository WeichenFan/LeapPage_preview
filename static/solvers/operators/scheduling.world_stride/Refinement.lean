import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 2, 0, [
    .inp 0,
    .inp 1,
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 1 2,
    .lit 0x4048000000000000 (48) 1,
    .bin .mul 0 4,
    .bin .add 3 5,
    .lit 0x4092000000000000 (1152) 1,
    .bin .add 6 7,
    .lit 0x4075000000000000 (336) 1,
    .bin .add 8 9,
    .lit 0x4010000000000000 (4) 1,
    .bin .add 10 11,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩]⟩
def stepGraph : Graph := ⟨1, 2, [
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 2 3,
    .lit 0x4048000000000000 (48) 1,
    .bin .mul 1 5,
    .bin .add 4 6,
    .lit 0x4092000000000000 (1152) 1,
    .bin .add 7 8,
    .lit 0x4075000000000000 (336) 1,
    .bin .add 9 10,
    .lit 0x4010000000000000 (4) 1,
    .bin .add 11 12,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [13], [⟨.ge, 1, 14⟩, ⟨.le, 1, 15⟩, ⟨.ge, 2, 14⟩, ⟨.le, 2, 15⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
