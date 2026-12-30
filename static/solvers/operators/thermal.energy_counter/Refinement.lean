import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 1, 1, [
    .state 0,
    .state 1,
    .inp 0,
    .act 0,
    .bin .mul 2 3,
    .bin .add 0 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 1 6,
    .lit 0xc270000000000000 (-1099511627776) 1,
    .lit 0x4270000000000000 (1099511627776) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x41e0000000000000 (2147483648) 1,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc130000000000000 (-1048576) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [5, 7], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 10⟩, ⟨.le, 1, 11⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 15⟩]⟩
def stepGraph : Graph := ⟨2, 2, [
    .bin .mul 2 3,
    .bin .add 0 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 1 6,
    .lit 0xc270000000000000 (-1099511627776) 1,
    .lit 0x4270000000000000 (1099511627776) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x41e0000000000000 (2147483648) 1,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc130000000000000 (-1048576) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [5, 7], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 10⟩, ⟨.le, 1, 11⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 15⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
