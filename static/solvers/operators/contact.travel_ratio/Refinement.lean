import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 4, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 1 4,
    .bin .mul 0 2,
    .bin .sub 3 5,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 7 8 9 8,
    .una .rcp 5,
    .bin .mul 10 11,
    .bin .sub 9 10,
    .una .rcp 3,
    .bin .mul 13 14,
    .bin .add 12 15,
    .bin .mul 6 16,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f60000000000000 (1) 512,
    .lit 0x3fc0000000000000 (1) 8],
  [17], [⟨.ge, 0, 4⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 19⟩, ⟨.le, 1, 20⟩, ⟨.ge, 2, 21⟩, ⟨.le, 2, 22⟩, ⟨.ge, 3, 23⟩, ⟨.le, 3, 24⟩]⟩
def stepGraph : Graph := ⟨1, 4, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 2 5,
    .bin .mul 1 3,
    .bin .sub 4 6,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 8 9 10 9,
    .una .rcp 6,
    .bin .mul 11 12,
    .bin .sub 10 11,
    .una .rcp 4,
    .bin .mul 14 15,
    .bin .add 13 16,
    .bin .mul 7 17,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f60000000000000 (1) 512,
    .lit 0x3fc0000000000000 (1) 8],
  [18], [⟨.ge, 1, 5⟩, ⟨.le, 1, 19⟩, ⟨.ge, 2, 20⟩, ⟨.le, 2, 21⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
