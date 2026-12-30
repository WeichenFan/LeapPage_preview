import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract capacitor_energy, SHA-256 a8415c7407476d6a4093fe2084e15f87f9503b7172d4111cc0040deeedb1411d. `s j` are the states, `u k` the inputs:
(s 0) voltage
(s 1) energy
(s 2) invalid
(u 0) capacitance
(u 1) charge
-/

/-- next.voltage -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) / (u 0))
/-- next.energy -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 1) ^ 2) / ((2:ℝ) * (u 0)))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/1000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/100:ℝ)) ∧ ((-1/50:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/50:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 2, [
    .una .rcp 3,
    .bin .mul 4 5,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 7 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 8 9 10 9,
    .bin .sub 10 11,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 3 13,
    .ite .gt 14 9 9 12,
    .lit 0x3f947ae147ae147b (1) 50,
    .lit 0xbf947ae147ae147b (-1) 50,
    .bin .sub 17 4,
    .ite .gt 18 9 9 15,
    .bin .sub 4 16,
    .ite .gt 20 9 9 19,
    .una .abs 2,
    .una .abs 3,
    .bin .add 22 23,
    .una .abs 4,
    .bin .add 24 25,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 27 26,
    .ite .gt 28 9 10 9,
    .una .neg 2,
    .ite .gt 30 9 9 29,
    .ite .gt 2 9 9 31,
    .ite .gt 32 9 21 9,
    .ite .gt 33 9 6 0,
    .bin .mul 4 4,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 3 36,
    .una .rcp 37,
    .bin .mul 35 38,
    .ite .gt 33 9 39 1,
    .ite .gt 33 9 9 10,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0xbf947ae147ae147b (-5764607523034235) 288230376151711744,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744],
  [34, 40, 41], [⟨.ge, 2, 9⟩, ⟨.le, 2, 9⟩, ⟨.ge, 3, 42⟩, ⟨.le, 3, 43⟩, ⟨.ge, 4, 44⟩, ⟨.le, 4, 45⟩]⟩

def B0 : List Node := [.una .rcp 3, .bin .mul 4 5, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 7 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 8 9 10 9, .bin .sub 10 11, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 3 13, .ite .gt 14 9 9 12, .lit 0x3f947ae147ae147b (1) 50, .lit 0xbf947ae147ae147b (-1) 50, .bin .sub 17 4, .ite .gt 18 9 9 15, .bin .sub 4 16, .ite .gt 20 9 9 19, .una .abs 2, .una .abs 3, .bin .add 22 23, .una .abs 4, .bin .add 24 25, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 27 26, .ite .gt 28 9 10 9]
def B1 : List Node := [.una .neg 2, .ite .gt 30 9 9 29, .ite .gt 2 9 9 31, .ite .gt 32 9 21 9, .ite .gt 33 9 6 0, .bin .mul 4 4, .lit 0x4000000000000000 (2) 1, .bin .mul 3 36, .una .rcp 37, .bin .mul 35 38, .ite .gt 33 9 39 1, .ite .gt 33 9 9 10, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0xbf947ae147ae147b (-5764607523034235) 288230376151711744, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 3, f k = s k
  input : ∀ k < 2, f (3 + k) = u k
  rows : Rows f T0 5
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 5 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 5 ∧ Rows f T1 30 := rows_append B0 T1 5 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 30 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 5 = (f 3)⁻¹ ∧ f 6 = f 4 * f 5 ∧ f 7 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 8 = f 7 - f 3 ∧ f 9 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 10 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 11 = sel (f 9 < f 8) (f 10) (f 9) ∧ f 12 = f 10 - f 11 ∧ f 13 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 14 = f 3 - f 13 ∧ f 15 = sel (f 9 < f 14) (f 9) (f 12) ∧ f 16 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 17 = (((-1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 18 = f 17 - f 4 ∧ f 19 = sel (f 9 < f 18) (f 9) (f 15) ∧ f 20 = f 4 - f 16 ∧ f 21 = sel (f 9 < f 20) (f 9) (f 19) ∧ f 22 = |f 2| ∧ f 23 = |f 3| ∧ f 24 = f 22 + f 23 ∧ f 25 = |f 4| ∧ f 26 = f 24 + f 25 ∧ f 27 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 28 = f 27 - f 26 ∧ f 29 = sel (f 9 < f 28) (f 10) (f 9) ∧ True := (k0 E).1
theorem r5 (E : Eqs s u f) : f 5 = (f 3)⁻¹ := (S0 E).1
theorem r6 (E : Eqs s u f) : f 6 = f 4 * f 5 := (S0 E).2.1
theorem r7 (E : Eqs s u f) : f 7 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r8 (E : Eqs s u f) : f 8 = f 7 - f 3 := (S0 E).2.2.2.1
theorem r9 (E : Eqs s u f) : f 9 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = sel (f 9 < f 8) (f 10) (f 9) := (S0 E).2.2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 10 - f 11 := (S0 E).2.2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = f 3 - f 13 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = sel (f 9 < f 14) (f 9) (f 12) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (((-1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 17 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = sel (f 9 < f 18) (f 9) (f 15) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 4 - f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 9 < f 20) (f 9) (f 19) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = |f 2| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = |f 3| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 22 + f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = |f 4| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 24 + f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 27 - f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = sel (f 9 < f 28) (f 10) (f 9) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 30 = -f 2 ∧ f 31 = sel (f 9 < f 30) (f 9) (f 29) ∧ f 32 = sel (f 9 < f 2) (f 9) (f 31) ∧ f 33 = sel (f 9 < f 32) (f 21) (f 9) ∧ f 34 = sel (f 9 < f 33) (f 6) (f 0) ∧ f 35 = f 4 * f 4 ∧ f 36 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 37 = f 3 * f 36 ∧ f 38 = (f 37)⁻¹ ∧ f 39 = f 35 * f 38 ∧ f 40 = sel (f 9 < f 33) (f 39) (f 1) ∧ f 41 = sel (f 9 < f 33) (f 9) (f 10) ∧ f 42 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 43 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 44 = (((-5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 45 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := a1 E
theorem r30 (E : Eqs s u f) : f 30 = -f 2 := (S1 E).1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 9 < f 30) (f 9) (f 29) := (S1 E).2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 9 < f 2) (f 9) (f 31) := (S1 E).2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 9 < f 32) (f 21) (f 9) := (S1 E).2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = sel (f 9 < f 33) (f 6) (f 0) := (S1 E).2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 4 * f 4 := (S1 E).2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 3 * f 36 := (S1 E).2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = (f 37)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 35 * f 38 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 9 < f 33) (f 39) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 9 < f 33) (f 9) (f 10) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = (((-5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem n7 (E : Eqs s u f) : f 7 = (1/1000000:ℝ) := lit_of (r7 E) (by norm_num)
theorem n9 (E : Eqs s u f) : f 9 = (0:ℝ) := lit_of (r9 E) (by norm_num)
theorem n10 (E : Eqs s u f) : f 10 = (1:ℝ) := lit_of (r10 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (1/100:ℝ) := lit_of (r13 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (1/50:ℝ) := lit_of (r16 E) (by norm_num)
theorem n17 (E : Eqs s u f) : f 17 = (-1/50:ℝ) := lit_of (r17 E) (by norm_num)
theorem n27 (E : Eqs s u f) : f 27 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r27 E) (by norm_num)
theorem n36 (E : Eqs s u f) : f 36 = (2:ℝ) := lit_of (r36 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r42 E) (by norm_num)
theorem n43 (E : Eqs s u f) : f 43 = (5764607523034235/576460752303423488:ℝ) := lit_of (r43 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (-5764607523034235/288230376151711744:ℝ) := lit_of (r44 E) (by norm_num)
theorem n45 (E : Eqs s u f) : f 45 = (5764607523034235/288230376151711744:ℝ) := lit_of (r45 E) (by norm_num)
def P11 (f : ℕ → ℝ) : Prop := (f 9 < f 8)
theorem b11 (E : Eqs s u f) : Says (f 11) (P11 f) := says_if (r11 E) (n10 E) (n9 E) Iff.rfl
def P12 (f : ℕ → ℝ) : Prop := ¬P11 f
theorem b12 (E : Eqs s u f) : Says (f 12) (P12 f) := says_not (r12 E) (n10 E) (b11 E)
def P15 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 14) ∧ P12 f
theorem b15 (E : Eqs s u f) : Says (f 15) (P15 f) := says_and_not (r15 E) Iff.rfl (n9 E) (b12 E)
def P19 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 18) ∧ P15 f
theorem b19 (E : Eqs s u f) : Says (f 19) (P19 f) := says_and_not (r19 E) Iff.rfl (n9 E) (b15 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 20) ∧ P19 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n9 E) (b19 E)
def P29 (f : ℕ → ℝ) : Prop := (f 9 < f 28)
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_if (r29 E) (n10 E) (n9 E) Iff.rfl
def P31 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 30) ∧ P29 f
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_and_not (r31 E) Iff.rfl (n9 E) (b29 E)
def P32 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 2) ∧ P31 f
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_and_not (r32 E) Iff.rfl (n9 E) (b31 E)
def P33 (f : ℕ → ℝ) : Prop := P32 f ∧ P21 f
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_and (r33 E) ((gt_zero (n9 E) rfl).trans (says_pos (b32 E))) (b21 E) (n9 E)
def P41 (f : ℕ → ℝ) : Prop := ¬P33 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_unless (r41 E) (n9 E) (n10 E) ((gt_zero (n9 E) rfl).trans (says_pos (b33 E)))
theorem g0 (E : Eqs s u f) : ¬(f 9 < f 8) ↔ ((1/1000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff (sub_of (r8 E) (n7 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 9 < f 14) ↔ ((u 0) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff (sub_of (r14 E) (l3 E) (n13 E))))
theorem g2 (E : Eqs s u f) : ¬(f 9 < f 18) ↔ ((-1/50:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff (sub_of (r18 E) (n17 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 9 < f 20) ↔ ((u 1) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff (sub_of (r20 E) (l4 E) (n16 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 9 < f 30) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff ((neg_of (r30 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g5 (E : Eqs s u f) : ¬(f 9 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m22 (E : Eqs s u f) (h : Valid s u) : f 22 ≤ (0:ℝ) := abs_le_of (r22 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m23 (E : Eqs s u f) (h : Valid s u) : f 23 ≤ (1/100:ℝ) := abs_le_of (r23 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m24 (E : Eqs s u f) (h : Valid s u) : f 24 ≤ (1/100:ℝ) := add_bound (r24 E) (m22 E h) (m23 E h) (by norm_num)
theorem m25 (E : Eqs s u f) (h : Valid s u) : f 25 ≤ (1/50:ℝ) := abs_le_of (r25 E) (l4 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m26 (E : Eqs s u f) (h : Valid s u) : f 26 ≤ (3/100:ℝ) := add_bound (r26 E) (m24 E h) (m25 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P33 f) : Valid s u := by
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
  exact (And.intro (And.intro ((g0 E).1 q11) (And.intro ((g1 E).1 q10) (And.intro ((g2 E).1 q8) ((g3 E).1 q6)))) (And.intro ((g4 E).1 q4) ((g5 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P33 f := by
  have v15 : P15 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v19 : P19 f := And.intro ((g2 E).2 h.1.2.2.1) v15
  have v21 : P21 f := And.intro ((g3 E).2 h.1.2.2.2) v19
  have v31 : P31 f := And.intro ((g4 E).2 h.2.1) ((gt_zero (n9 E) rfl).2 (fits (r28 E) (n27 E) (m26 E h) (by norm_num)))
  have v32 : P32 f := And.intro ((g5 E).2 h.2.2) v31
  have v33 : P33 f := And.intro v32 v21
  exact v33
theorem valid (E : Eqs s u f) : f 9 < f 33 ↔ Valid s u :=
  ((gt_zero (n9 E) rfl).trans (says_pos (b33 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t6 (E : Eqs s u f) : f 6 = (c0 s u) := ((mul_of (r6 E) (l4 E) (rcp_of (r5 E) (l3 E))).trans (e2 (u 1) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 34 = (c0 s u) := (pick_yes (r34 E) (valid E) h).trans (t6 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 34 = (s 0) := (pick_no (r34 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 : ℝ) : ((x0 * x0) * ((x1 * (2:ℝ))⁻¹)) = ((x0 ^ 2) / ((2:ℝ) * x1)) := by field_identity
theorem t39 (E : Eqs s u f) : f 39 = (c1 s u) := ((mul_of (r39 E) (mul_of (r35 E) (l4 E) (l4 E)) (rcp_of (r38 E) (mul_of (r37 E) (l3 E) (n36 E)))).trans (e3 (u 1) (u 0)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 40 = (c1 s u) := (pick_yes (r40 E) (valid E) h).trans (t39 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 40 = (s 1) := (pick_no (r40 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 41 = (0:ℝ) := (pick_yes (r41 E) (valid E) h).trans (n9 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 41 = (1:ℝ) := (pick_no (r41 E) (valid E) h).trans (n10 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 68427418959744 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1065151889504 k = true → prog.defR s u k := closed_sound (C := 1065151889504) (K := []) (N := [3, 37]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l3 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.1))) (And.intro (ne_of (mul_of (r37 (eqs s u)) (l3 (eqs s u)) (n36 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.1) (by norm_num : (0:ℝ) < (2:ℝ))))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 6 := dV h 6 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 29) (c := .gt) (a := 33) (b := 9) (x := 6) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 33 (by decide +kernel) (by decide +kernel)) (dU s u 9 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 39 := dV h 39 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 35) (c := .gt) (a := 33) (b := 9) (x := 39) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 33 (by decide +kernel) (by decide +kernel)) (dU s u 9 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 41 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 3 2 2 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 3) (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 2 then 1 else s j) (n := 3) (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 3) (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 3 2 2 Valid next := judged

#print axioms verdict
