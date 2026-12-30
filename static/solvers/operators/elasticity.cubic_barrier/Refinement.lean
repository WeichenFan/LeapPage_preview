import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨3, 3, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .sub 1 0,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 3 4,
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 1,
    .bin .mul 6 7,
    .bin .mul 2 8,
    .bin .mul 5 5,
    .bin .mul 9 10,
    .bin .mul 5 11,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 12 13,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 7 15,
    .bin .mul 2 16,
    .bin .mul 5 17,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [14, 11, 18], [⟨.ge, 0, 19⟩, ⟨.le, 0, 20⟩, ⟨.ge, 1, 21⟩, ⟨.le, 1, 22⟩, ⟨.ge, 2, 23⟩, ⟨.le, 2, 24⟩]⟩
def stepGraph : Graph := ⟨3, 3, [
    .bin .sub 4 3,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 6 7,
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 4,
    .bin .mul 9 10,
    .bin .mul 5 11,
    .bin .mul 8 8,
    .bin .mul 12 13,
    .bin .mul 8 14,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 15 16,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 10 18,
    .bin .mul 5 19,
    .bin .mul 8 20,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [17, 14, 21], [⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 27⟩]⟩
def stepIds : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
