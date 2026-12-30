import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨1, 0, 3, [
    .act 0,
    .act 1,
    .act 2,
    .bin .add 0 1,
    .bin .sub 0 1,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 4 5,
    .bin .add 1 6,
    .ite .gt 2 5 3 7,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 8 9,
    .state 0,
    .bin .add 10 11,
    .lit 0x41f0000000000000 (4294967296) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12], [⟨.ge, 11, 5⟩, ⟨.le, 11, 13⟩, ⟨.ge, 0, 5⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 5⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 5⟩, ⟨.le, 2, 9⟩]⟩
def stepGraph : Graph := ⟨1, 3, [
    .bin .add 1 2,
    .bin .sub 1 2,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 5 6,
    .bin .add 2 7,
    .ite .gt 3 6 4 8,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 9 10,
    .bin .add 0 11,
    .lit 0x41f0000000000000 (4294967296) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12], [⟨.ge, 0, 6⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 6⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 6⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 6⟩, ⟨.le, 3, 10⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
