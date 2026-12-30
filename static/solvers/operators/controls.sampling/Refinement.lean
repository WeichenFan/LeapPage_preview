import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 5, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 1 2,
    .bin .add 0 5,
    .bin .sub 4 6,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 7 8 6 4,
    .bin .sub 9 3,
    .ite .gt 10 8 9 3,
    .bin .sub 4 3,
    .bin .sub 0 3,
    .bin .sub 4 0,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [0, 11], [⟨.ge, 0, 15⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 15⟩, ⟨.le, 4, 16⟩, ⟨.ge, 12, 8⟩, ⟨.ge, 13, 8⟩, ⟨.ge, 14, 8⟩]⟩
def stepGraph : Graph := ⟨2, 5, [
    .bin .mul 3 4,
    .bin .add 2 7,
    .bin .sub 6 8,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 9 10 8 6,
    .bin .sub 11 5,
    .ite .gt 12 10 11 5,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 6 5,
    .bin .sub 2 5,
    .bin .sub 6 2],
  [2, 13], [⟨.ge, 2, 14⟩, ⟨.le, 2, 15⟩, ⟨.ge, 3, 10⟩, ⟨.le, 3, 15⟩, ⟨.ge, 4, 14⟩, ⟨.le, 4, 15⟩, ⟨.ge, 5, 14⟩, ⟨.le, 5, 15⟩, ⟨.ge, 6, 14⟩, ⟨.le, 6, 15⟩, ⟨.ge, 16, 10⟩, ⟨.ge, 17, 10⟩, ⟨.ge, 18, 10⟩]⟩
def stepIds : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 14, 15]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
