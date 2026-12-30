import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract fluid_acoustic_response, SHA-256 84435ac58ccee66ce8a7459b46c89aeab6722035f68cdd381048ccd734830126. `s j` are the states, `u k` the inputs:
(s 0) speed
(s 1) pressure_change
(s 2) invalid
(u 0) bulk
(u 1) density
(u 2) volume_strain
-/

/-- next.speed -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (Real.sqrt ((u 0) / (u 1)))
/-- next.pressure_change -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((-(u 0)) * (u 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((500000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2500000000:ℝ)) ∧ ((800:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1250:ℝ)) ∧ ((-1/100000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/100000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 3, [
    .una .rcp 4,
    .bin .mul 3 6,
    .una .sqrt 7,
    .lit 0x41bdcd6500000000 (500000000) 1,
    .bin .sub 9 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 10 11 12 11,
    .bin .sub 12 13,
    .lit 0x41e2a05f20000000 (2500000000) 1,
    .bin .sub 3 15,
    .ite .gt 16 11 11 14,
    .lit 0x4089000000000000 (800) 1,
    .bin .sub 18 4,
    .ite .gt 19 11 11 17,
    .lit 0x4093880000000000 (1250) 1,
    .bin .sub 4 21,
    .ite .gt 22 11 11 20,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .lit 0xbee4f8b588e368f1 (-1) 100000,
    .bin .sub 25 5,
    .ite .gt 26 11 11 23,
    .bin .sub 5 24,
    .ite .gt 28 11 11 27,
    .una .abs 2,
    .una .abs 3,
    .bin .add 30 31,
    .una .abs 4,
    .bin .add 32 33,
    .una .abs 5,
    .bin .add 34 35,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 37 36,
    .ite .gt 38 11 12 11,
    .una .neg 2,
    .ite .gt 40 11 11 39,
    .ite .gt 2 11 11 41,
    .ite .gt 42 11 29 11,
    .ite .gt 43 11 8 0,
    .una .neg 3,
    .bin .mul 5 45,
    .ite .gt 43 11 46 1,
    .ite .gt 43 11 11 12,
    .lit 0xbee4f8b588e368f1 (-5902958103587057) 590295810358705651712,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [44, 47, 48], [⟨.ge, 2, 11⟩, ⟨.le, 2, 11⟩, ⟨.ge, 3, 9⟩, ⟨.le, 3, 15⟩, ⟨.ge, 4, 18⟩, ⟨.le, 4, 21⟩, ⟨.ge, 5, 49⟩, ⟨.le, 5, 50⟩]⟩

def B0 : List Node := [.una .rcp 4, .bin .mul 3 6, .una .sqrt 7, .lit 0x41bdcd6500000000 (500000000) 1, .bin .sub 9 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 10 11 12 11, .bin .sub 12 13, .lit 0x41e2a05f20000000 (2500000000) 1, .bin .sub 3 15, .ite .gt 16 11 11 14, .lit 0x4089000000000000 (800) 1, .bin .sub 18 4, .ite .gt 19 11 11 17, .lit 0x4093880000000000 (1250) 1, .bin .sub 4 21, .ite .gt 22 11 11 20, .lit 0x3ee4f8b588e368f1 (1) 100000, .lit 0xbee4f8b588e368f1 (-1) 100000, .bin .sub 25 5, .ite .gt 26 11 11 23, .bin .sub 5 24, .ite .gt 28 11 11 27, .una .abs 2]
def B1 : List Node := [.una .abs 3, .bin .add 30 31, .una .abs 4, .bin .add 32 33, .una .abs 5, .bin .add 34 35, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 37 36, .ite .gt 38 11 12 11, .una .neg 2, .ite .gt 40 11 11 39, .ite .gt 2 11 11 41, .ite .gt 42 11 29 11, .ite .gt 43 11 8 0, .una .neg 3, .bin .mul 5 45, .ite .gt 43 11 46 1, .ite .gt 43 11 11 12, .lit 0xbee4f8b588e368f1 (-5902958103587057) 590295810358705651712, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 3, f k = s k
  input : ∀ k < 3, f (3 + k) = u k
  rows : Rows f T0 6
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 6 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 6 ∧ Rows f T1 31 := rows_append B0 T1 6 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 31 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 6 = (f 4)⁻¹ ∧ f 7 = f 3 * f 6 ∧ f 8 = √(f 7) ∧ f 9 = (((500000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 10 = f 9 - f 3 ∧ f 11 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = sel (f 11 < f 10) (f 12) (f 11) ∧ f 14 = f 12 - f 13 ∧ f 15 = (((2500000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 16 = f 3 - f 15 ∧ f 17 = sel (f 11 < f 16) (f 11) (f 14) ∧ f 18 = (((800) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 19 = f 18 - f 4 ∧ f 20 = sel (f 11 < f 19) (f 11) (f 17) ∧ f 21 = (((1250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 22 = f 4 - f 21 ∧ f 23 = sel (f 11 < f 22) (f 11) (f 20) ∧ f 24 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 25 = (((-1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 26 = f 25 - f 5 ∧ f 27 = sel (f 11 < f 26) (f 11) (f 23) ∧ f 28 = f 5 - f 24 ∧ f 29 = sel (f 11 < f 28) (f 11) (f 27) ∧ f 30 = |f 2| ∧ True := (k0 E).1
theorem r6 (E : Eqs s u f) : f 6 = (f 4)⁻¹ := (S0 E).1
theorem r7 (E : Eqs s u f) : f 7 = f 3 * f 6 := (S0 E).2.1
theorem r8 (E : Eqs s u f) : f 8 = √(f 7) := (S0 E).2.2.1
theorem r9 (E : Eqs s u f) : f 9 = (((500000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = f 9 - f 3 := (S0 E).2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = sel (f 11 < f 10) (f 12) (f 11) := (S0 E).2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = f 12 - f 13 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = (((2500000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 3 - f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = sel (f 11 < f 16) (f 11) (f 14) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = (((800) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 18 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = sel (f 11 < f 19) (f 11) (f 17) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (((1250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 4 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = sel (f 11 < f 22) (f 11) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((-1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 11 < f 26) (f 11) (f 23) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 5 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = sel (f 11 < f 28) (f 11) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = |f 2| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 31 = |f 3| ∧ f 32 = f 30 + f 31 ∧ f 33 = |f 4| ∧ f 34 = f 32 + f 33 ∧ f 35 = |f 5| ∧ f 36 = f 34 + f 35 ∧ f 37 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = f 37 - f 36 ∧ f 39 = sel (f 11 < f 38) (f 12) (f 11) ∧ f 40 = -f 2 ∧ f 41 = sel (f 11 < f 40) (f 11) (f 39) ∧ f 42 = sel (f 11 < f 2) (f 11) (f 41) ∧ f 43 = sel (f 11 < f 42) (f 29) (f 11) ∧ f 44 = sel (f 11 < f 43) (f 8) (f 0) ∧ f 45 = -f 3 ∧ f 46 = f 5 * f 45 ∧ f 47 = sel (f 11 < f 43) (f 46) (f 1) ∧ f 48 = sel (f 11 < f 43) (f 11) (f 12) ∧ f 49 = (((-5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 50 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a1 E
theorem r31 (E : Eqs s u f) : f 31 = |f 3| := (S1 E).1
theorem r32 (E : Eqs s u f) : f 32 = f 30 + f 31 := (S1 E).2.1
theorem r33 (E : Eqs s u f) : f 33 = |f 4| := (S1 E).2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 32 + f 33 := (S1 E).2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = |f 5| := (S1 E).2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 34 + f 35 := (S1 E).2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 37 - f 36 := (S1 E).2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 11 < f 38) (f 12) (f 11) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 11 < f 40) (f 11) (f 39) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 11 < f 2) (f 11) (f 41) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 11 < f 42) (f 29) (f 11) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 11 < f 43) (f 8) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = -f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 5 * f 45 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 11 < f 43) (f 46) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 11 < f 43) (f 11) (f 12) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((-5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem n9 (E : Eqs s u f) : f 9 = (500000000:ℝ) := lit_of (r9 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (0:ℝ) := lit_of (r11 E) (by norm_num)
theorem n12 (E : Eqs s u f) : f 12 = (1:ℝ) := lit_of (r12 E) (by norm_num)
theorem n15 (E : Eqs s u f) : f 15 = (2500000000:ℝ) := lit_of (r15 E) (by norm_num)
theorem n18 (E : Eqs s u f) : f 18 = (800:ℝ) := lit_of (r18 E) (by norm_num)
theorem n21 (E : Eqs s u f) : f 21 = (1250:ℝ) := lit_of (r21 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (1/100000:ℝ) := lit_of (r24 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (-1/100000:ℝ) := lit_of (r25 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r37 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (-5902958103587057/590295810358705651712:ℝ) := lit_of (r49 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r50 E) (by norm_num)
def P13 (f : ℕ → ℝ) : Prop := (f 11 < f 10)
theorem b13 (E : Eqs s u f) : Says (f 13) (P13 f) := says_if (r13 E) (n12 E) (n11 E) Iff.rfl
def P14 (f : ℕ → ℝ) : Prop := ¬P13 f
theorem b14 (E : Eqs s u f) : Says (f 14) (P14 f) := says_not (r14 E) (n12 E) (b13 E)
def P17 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 16) ∧ P14 f
theorem b17 (E : Eqs s u f) : Says (f 17) (P17 f) := says_and_not (r17 E) Iff.rfl (n11 E) (b14 E)
def P20 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 19) ∧ P17 f
theorem b20 (E : Eqs s u f) : Says (f 20) (P20 f) := says_and_not (r20 E) Iff.rfl (n11 E) (b17 E)
def P23 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 22) ∧ P20 f
theorem b23 (E : Eqs s u f) : Says (f 23) (P23 f) := says_and_not (r23 E) Iff.rfl (n11 E) (b20 E)
def P27 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 26) ∧ P23 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_and_not (r27 E) Iff.rfl (n11 E) (b23 E)
def P29 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 28) ∧ P27 f
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_and_not (r29 E) Iff.rfl (n11 E) (b27 E)
def P39 (f : ℕ → ℝ) : Prop := (f 11 < f 38)
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_if (r39 E) (n12 E) (n11 E) Iff.rfl
def P41 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 40) ∧ P39 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n11 E) (b39 E)
def P42 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 2) ∧ P41 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n11 E) (b41 E)
def P43 (f : ℕ → ℝ) : Prop := P42 f ∧ P29 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and (r43 E) ((gt_zero (n11 E) rfl).trans (says_pos (b42 E))) (b29 E) (n11 E)
def P48 (f : ℕ → ℝ) : Prop := ¬P43 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_unless (r48 E) (n11 E) (n12 E) ((gt_zero (n11 E) rfl).trans (says_pos (b43 E)))
theorem g0 (E : Eqs s u f) : ¬(f 11 < f 10) ↔ ((500000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r10 E) (n9 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 11 < f 16) ↔ ((u 0) ≤ (2500000000:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r16 E) (l3 E) (n15 E))))
theorem g2 (E : Eqs s u f) : ¬(f 11 < f 19) ↔ ((800:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r19 E) (n18 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 11 < f 22) ↔ ((u 1) ≤ (1250:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r22 E) (l4 E) (n21 E))))
theorem g4 (E : Eqs s u f) : ¬(f 11 < f 26) ↔ ((-1/100000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r26 E) (n25 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 11 < f 28) ↔ ((u 2) ≤ (1/100000:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r28 E) (l5 E) (n24 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 11 < f 40) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff ((neg_of (r40 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 11 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m30 (E : Eqs s u f) (h : Valid s u) : f 30 ≤ (0:ℝ) := abs_le_of (r30 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (2500000000:ℝ) := abs_le_of (r31 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (2500000000:ℝ) := add_bound (r32 E) (m30 E h) (m31 E h) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (1250:ℝ) := abs_le_of (r33 E) (l4 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (2500001250:ℝ) := add_bound (r34 E) (m32 E h) (m33 E h) (by norm_num)
theorem m35 (E : Eqs s u f) (h : Valid s u) : f 35 ≤ (1/100000:ℝ) := abs_le_of (r35 E) (l5 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m36 (E : Eqs s u f) (h : Valid s u) : f 36 ≤ (250000125000001/100000:ℝ) := add_bound (r36 E) (m34 E h) (m35 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P43 f) : Valid s u := by
  have q0 := q.1
  have q1 := q.2
  have q2 := q0.1
  have q3 := q0.2
  have q4 := q3.1
  have q5 := q3.2
  have q6 := q1.1
  have q7 := q1.2
  have q8 := q7.1
  have q9 := q7.2
  have q10 := q9.1
  have q11 := q9.2
  have q12 := q11.1
  have q13 := q11.2
  have q14 := q13.1
  have q15 := q13.2
  exact (And.intro (And.intro ((g0 E).1 q15) (And.intro ((g1 E).1 q14) (And.intro ((g2 E).1 q12) (And.intro ((g3 E).1 q10) (And.intro ((g4 E).1 q8) ((g5 E).1 q6)))))) (And.intro ((g6 E).1 q4) ((g7 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P43 f := by
  have v17 : P17 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v20 : P20 f := And.intro ((g2 E).2 h.1.2.2.1) v17
  have v23 : P23 f := And.intro ((g3 E).2 h.1.2.2.2.1) v20
  have v27 : P27 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v23
  have v29 : P29 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v27
  have v41 : P41 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n11 E) rfl).2 (fits (r38 E) (n37 E) (m36 E h) (by norm_num)))
  have v42 : P42 f := And.intro ((g7 E).2 h.2.2) v41
  have v43 : P43 f := And.intro v42 v29
  exact v43
theorem valid (E : Eqs s u f) : f 11 < f 43 ↔ Valid s u :=
  ((gt_zero (n11 E) rfl).trans (says_pos (b43 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t8 (E : Eqs s u f) : f 8 = (c0 s u) := (sqrt_of (r8 E) ((mul_of (r7 E) (l3 E) (rcp_of (r6 E) (l4 E))).trans (e2 (u 0) (u 1))))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 44 = (c0 s u) := (pick_yes (r44 E) (valid E) h).trans (t8 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 44 = (s 0) := (pick_no (r44 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 : ℝ) : (x0 * (-x1)) = ((-x1) * x0) := by field_identity
theorem t46 (E : Eqs s u f) : f 46 = (c1 s u) := ((mul_of (r46 E) (l5 E) (neg_of (r45 E) (l3 E))).trans (e3 (u 2) (u 0)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 47 = (c1 s u) := (pick_yes (r47 E) (valid E) h).trans (t46 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 47 = (s 1) := (pick_no (r47 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 48 = (0:ℝ) := (pick_yes (r48 E) (valid E) h).trans (n11 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 48 = (1:ℝ) := (pick_no (r48 E) (valid E) h).trans (n12 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 2234207627640320 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 448 k = true → prog.defR s u k := closed_sound (C := 448) (K := []) (N := [4]) (R := [7]) wf (by decide +kernel) trivial (And.intro (ne_of (l4 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (800:ℝ)) h.1.2.2.1))) trivial) (And.intro (nn_of (mul_of (r7 (eqs s u)) (l3 (eqs s u)) (rcp_of (r6 (eqs s u)) (l4 (eqs s u)))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) h.1.1) (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (800:ℝ)) h.1.2.2.1))))) trivial)
theorem V0 (h : Valid s u) : prog.defR s u 8 := dV h 8 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 38) (c := .gt) (a := 43) (b := 11) (x := 8) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 43 (by decide +kernel) (by decide +kernel)) (dU s u 11 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 47 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 48 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 3 3 2 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 3) (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 2 then 1 else s j) (n := 3) (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 3) (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 3 3 2 Valid next := judged

#print axioms verdict
