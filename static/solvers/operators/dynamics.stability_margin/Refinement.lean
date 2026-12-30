import LeapLib.Compiler.KernelIRRefinement
open LeapLib.Law LeapLib.Law.KernelIR
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def stepSource : Source := ⟨2, 9, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .inp 8,
    .bin .mul 2 8,
    .bin .add 0 11,
    .bin .mul 3 7,
    .bin .add 1 13,
    .bin .mul 7 7,
    .bin .mul 4 15,
    .bin .add 14 16,
    .bin .mul 5 9,
    .bin .add 17 18,
    .bin .mul 6 10,
    .bin .add 19 20,
    .lit 0xc410000000000000 (-73786976294838206464) 1,
    .lit 0x4410000000000000 (73786976294838206464) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2],
  [12, 21], [⟨.ge, 0, 22⟩, ⟨.le, 0, 23⟩, ⟨.ge, 1, 22⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 22⟩, ⟨.le, 4, 23⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩, ⟨.ge, 6, 22⟩, ⟨.le, 6, 23⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩, ⟨.ge, 8, 26⟩, ⟨.le, 8, 27⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 27⟩, ⟨.ge, 10, 26⟩, ⟨.le, 10, 27⟩]⟩
def stepGraph : Graph := ⟨2, 9, [
    .bin .mul 2 8,
    .bin .add 0 11,
    .bin .mul 3 7,
    .bin .add 1 13,
    .bin .mul 7 7,
    .bin .mul 4 15,
    .bin .add 14 16,
    .bin .mul 5 9,
    .bin .add 17 18,
    .bin .mul 6 10,
    .bin .add 19 20,
    .lit 0xc410000000000000 (-73786976294838206464) 1,
    .lit 0x4410000000000000 (73786976294838206464) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2],
  [12, 21], [⟨.ge, 0, 22⟩, ⟨.le, 0, 23⟩, ⟨.ge, 1, 22⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 22⟩, ⟨.le, 4, 23⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩, ⟨.ge, 6, 22⟩, ⟨.le, 6, 23⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩, ⟨.ge, 8, 26⟩, ⟨.le, 8, 27⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 27⟩, ⟨.ge, 10, 26⟩, ⟨.le, 10, 27⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource stepGraph :=
  sound stepSource stepGraph stepIds (by decide +kernel)
#print axioms refines
