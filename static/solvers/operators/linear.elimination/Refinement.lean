import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 3, 2, [
    .inp 0,
    .inp 1,
    .inp 2,
    .act 0,
    .act 1,
    .una .rcp 0,
    .bin .mul 3 5,
    .bin .mul 2 5,
    .bin .mul 2 7,
    .bin .sub 1 8,
    .bin .mul 2 6,
    .bin .sub 4 10,
    .una .rcp 9,
    .bin .mul 11 12,
    .bin .mul 7 13,
    .bin .sub 6 14,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfe0000000000000 (-1) 2],
  [15, 13], [⟨.ge, 0, 16⟩, ⟨.le, 0, 17⟩, ⟨.ge, 1, 16⟩, ⟨.le, 1, 17⟩, ⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 20⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 20⟩, ⟨.le, 4, 19⟩]⟩
def stepGraph : Graph := ⟨2, 5, [
    .una .rcp 2,
    .bin .mul 5 7,
    .bin .mul 4 7,
    .bin .mul 4 9,
    .bin .sub 3 10,
    .bin .mul 4 8,
    .bin .sub 6 12,
    .una .rcp 11,
    .bin .mul 13 14,
    .bin .mul 9 15,
    .bin .sub 8 16,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfe0000000000000 (-1) 2],
  [17, 15], [⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 20⟩, ⟨.le, 4, 21⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 21⟩, ⟨.ge, 6, 22⟩, ⟨.le, 6, 21⟩]⟩
def stepIds : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
