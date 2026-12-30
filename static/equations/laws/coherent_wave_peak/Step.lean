import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract coherent_wave_peak, SHA-256 6b7051d64941a42d812946ca52bf7a96ada6a1f670f077b1485c31fcc51f8666. `s j` are the states, `u k` the inputs:
(s 0) peak
(s 1) invalid
(u 0) amplitude
(u 1) phase
-/

/-- next.peak -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((2:ℝ) * (u 0)) * (abs (Real.cos ((u 1) / (2:ℝ)))))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/100:ℝ)) ∧ ((-8:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (8:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨2, 2, [
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 2 4,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 3 6,
    .una .cos 7,
    .una .abs 8,
    .bin .mul 5 9,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 2,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 12 11 13 11,
    .bin .sub 13 14,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 2 16,
    .ite .gt 17 11 11 15,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1,
    .bin .sub 20 3,
    .ite .gt 21 11 11 18,
    .bin .sub 3 19,
    .ite .gt 23 11 11 22,
    .una .abs 1,
    .una .abs 2,
    .bin .add 25 26,
    .una .abs 3,
    .bin .add 27 28,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 30 29,
    .ite .gt 31 11 13 11,
    .una .neg 1,
    .ite .gt 33 11 11 32,
    .ite .gt 1 11 11 34,
    .ite .gt 35 11 24 11,
    .ite .gt 36 11 10 0,
    .ite .gt 36 11 11 13,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488],
  [37, 38], [⟨.ge, 1, 11⟩, ⟨.le, 1, 11⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 39⟩, ⟨.ge, 3, 20⟩, ⟨.le, 3, 19⟩]⟩

def B0 : List Node := [.lit 0x4000000000000000 (2) 1, .bin .mul 2 4, .lit 0x3fe0000000000000 (1) 2, .bin .mul 3 6, .una .cos 7, .una .abs 8, .bin .mul 5 9, .lit 0x0000000000000000 (0) 1, .una .neg 2, .lit 0x3ff0000000000000 (1) 1, .ite .gt 12 11 13 11, .bin .sub 13 14, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 2 16, .ite .gt 17 11 11 15, .lit 0x4020000000000000 (8) 1, .lit 0xc020000000000000 (-8) 1, .bin .sub 20 3, .ite .gt 21 11 11 18, .bin .sub 3 19, .ite .gt 23 11 11 22, .una .abs 1, .una .abs 2, .bin .add 25 26, .una .abs 3]
def B1 : List Node := [.bin .add 27 28, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 30 29, .ite .gt 31 11 13 11, .una .neg 1, .ite .gt 33 11 11 32, .ite .gt 1 11 11 34, .ite .gt 35 11 24 11, .ite .gt 36 11 10 0, .ite .gt 36 11 11 13, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 2, f k = s k
  input : ∀ k < 2, f (2 + k) = u k
  rows : Rows f T0 4
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 4 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 4 ∧ Rows f T1 29 := rows_append B0 T1 4 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 29 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 4 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 5 = f 2 * f 4 ∧ f 6 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 7 = f 3 * f 6 ∧ f 8 = Real.cos (f 7) ∧ f 9 = |f 8| ∧ f 10 = f 5 * f 9 ∧ f 11 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = -f 2 ∧ f 13 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 14 = sel (f 11 < f 12) (f 13) (f 11) ∧ f 15 = f 13 - f 14 ∧ f 16 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 17 = f 2 - f 16 ∧ f 18 = sel (f 11 < f 17) (f 11) (f 15) ∧ f 19 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = (((-8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 21 = f 20 - f 3 ∧ f 22 = sel (f 11 < f 21) (f 11) (f 18) ∧ f 23 = f 3 - f 19 ∧ f 24 = sel (f 11 < f 23) (f 11) (f 22) ∧ f 25 = |f 1| ∧ f 26 = |f 2| ∧ f 27 = f 25 + f 26 ∧ f 28 = |f 3| ∧ True := (k0 E).1
theorem r4 (E : Eqs s u f) : f 4 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r5 (E : Eqs s u f) : f 5 = f 2 * f 4 := (S0 E).2.1
theorem r6 (E : Eqs s u f) : f 6 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r7 (E : Eqs s u f) : f 7 = f 3 * f 6 := (S0 E).2.2.2.1
theorem r8 (E : Eqs s u f) : f 8 = Real.cos (f 7) := (S0 E).2.2.2.2.1
theorem r9 (E : Eqs s u f) : f 9 = |f 8| := (S0 E).2.2.2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = f 5 * f 9 := (S0 E).2.2.2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = -f 2 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = sel (f 11 < f 12) (f 13) (f 11) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 13 - f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 2 - f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = sel (f 11 < f 17) (f 11) (f 15) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (((-8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 20 - f 3 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 11 < f 21) (f 11) (f 18) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 3 - f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 11 < f 23) (f 11) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = |f 1| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = |f 2| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 25 + f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = |f 3| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 29 = f 27 + f 28 ∧ f 30 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 31 = f 30 - f 29 ∧ f 32 = sel (f 11 < f 31) (f 13) (f 11) ∧ f 33 = -f 1 ∧ f 34 = sel (f 11 < f 33) (f 11) (f 32) ∧ f 35 = sel (f 11 < f 1) (f 11) (f 34) ∧ f 36 = sel (f 11 < f 35) (f 24) (f 11) ∧ f 37 = sel (f 11 < f 36) (f 10) (f 0) ∧ f 38 = sel (f 11 < f 36) (f 11) (f 13) ∧ f 39 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ True := a1 E
theorem r29 (E : Eqs s u f) : f 29 = f 27 + f 28 := (S1 E).1
theorem r30 (E : Eqs s u f) : f 30 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r31 (E : Eqs s u f) : f 31 = f 30 - f 29 := (S1 E).2.2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 11 < f 31) (f 13) (f 11) := (S1 E).2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = -f 1 := (S1 E).2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = sel (f 11 < f 33) (f 11) (f 32) := (S1 E).2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 11 < f 1) (f 11) (f 34) := (S1 E).2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 11 < f 35) (f 24) (f 11) := (S1 E).2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 11 < f 36) (f 10) (f 0) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 11 < f 36) (f 11) (f 13) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (u 0) := E.input 0 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 1) := E.input 1 (by decide)
theorem n4 (E : Eqs s u f) : f 4 = (2:ℝ) := lit_of (r4 E) (by norm_num)
theorem n6 (E : Eqs s u f) : f 6 = (1/2:ℝ) := lit_of (r6 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (0:ℝ) := lit_of (r11 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (1:ℝ) := lit_of (r13 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (1/100:ℝ) := lit_of (r16 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (8:ℝ) := lit_of (r19 E) (by norm_num)
theorem n20 (E : Eqs s u f) : f 20 = (-8:ℝ) := lit_of (r20 E) (by norm_num)
theorem n30 (E : Eqs s u f) : f 30 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r30 E) (by norm_num)
theorem n39 (E : Eqs s u f) : f 39 = (5764607523034235/576460752303423488:ℝ) := lit_of (r39 E) (by norm_num)
def P14 (f : ℕ → ℝ) : Prop := (f 11 < f 12)
theorem b14 (E : Eqs s u f) : Says (f 14) (P14 f) := says_if (r14 E) (n13 E) (n11 E) Iff.rfl
def P15 (f : ℕ → ℝ) : Prop := ¬P14 f
theorem b15 (E : Eqs s u f) : Says (f 15) (P15 f) := says_not (r15 E) (n13 E) (b14 E)
def P18 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 17) ∧ P15 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_and_not (r18 E) Iff.rfl (n11 E) (b15 E)
def P22 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 21) ∧ P18 f
theorem b22 (E : Eqs s u f) : Says (f 22) (P22 f) := says_and_not (r22 E) Iff.rfl (n11 E) (b18 E)
def P24 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 23) ∧ P22 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_and_not (r24 E) Iff.rfl (n11 E) (b22 E)
def P32 (f : ℕ → ℝ) : Prop := (f 11 < f 31)
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_if (r32 E) (n13 E) (n11 E) Iff.rfl
def P34 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 33) ∧ P32 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_and_not (r34 E) Iff.rfl (n11 E) (b32 E)
def P35 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 1) ∧ P34 f
theorem b35 (E : Eqs s u f) : Says (f 35) (P35 f) := says_and_not (r35 E) Iff.rfl (n11 E) (b34 E)
def P36 (f : ℕ → ℝ) : Prop := P35 f ∧ P24 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and (r36 E) ((gt_zero (n11 E) rfl).trans (says_pos (b35 E))) (b24 E) (n11 E)
def P38 (f : ℕ → ℝ) : Prop := ¬P36 f
theorem b38 (E : Eqs s u f) : Says (f 38) (P38 f) := says_unless (r38 E) (n11 E) (n13 E) ((gt_zero (n11 E) rfl).trans (says_pos (b36 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 11 < f 12) ↔ ((0:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff ((neg_of (r12 E) (l2 E)).trans (e0 (u 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 11 < f 17) ↔ ((u 0) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r17 E) (l2 E) (n16 E))))
theorem g2 (E : Eqs s u f) : ¬(f 11 < f 21) ↔ ((-8:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r21 E) (n20 E) (l3 E))))
theorem g3 (E : Eqs s u f) : ¬(f 11 < f 23) ↔ ((u 1) ≤ (8:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r23 E) (l3 E) (n19 E))))
theorem g4 (E : Eqs s u f) : ¬(f 11 < f 33) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff ((neg_of (r33 E) (l1 E)).trans (e0 (s 1)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g5 (E : Eqs s u f) : ¬(f 11 < f 1) ↔ ((s 1) ≤ (0:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff ((l1 E).trans (e1 (s 1)))))
theorem m25 (E : Eqs s u f) (h : Valid s u) : f 25 ≤ (0:ℝ) := abs_le_of (r25 E) (l1 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m26 (E : Eqs s u f) (h : Valid s u) : f 26 ≤ (1/100:ℝ) := abs_le_of (r26 E) (l2 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m27 (E : Eqs s u f) (h : Valid s u) : f 27 ≤ (1/100:ℝ) := add_bound (r27 E) (m25 E h) (m26 E h) (by norm_num)
theorem m28 (E : Eqs s u f) (h : Valid s u) : f 28 ≤ (8:ℝ) := abs_le_of (r28 E) (l3 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m29 (E : Eqs s u f) (h : Valid s u) : f 29 ≤ (801/100:ℝ) := add_bound (r29 E) (m27 E h) (m28 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P36 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P36 f := by
  have v18 : P18 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v22 : P22 f := And.intro ((g2 E).2 h.1.2.2.1) v18
  have v24 : P24 f := And.intro ((g3 E).2 h.1.2.2.2) v22
  have v34 : P34 f := And.intro ((g4 E).2 h.2.1) ((gt_zero (n11 E) rfl).2 (fits (r31 E) (n30 E) (m29 E h) (by norm_num)))
  have v35 : P35 f := And.intro ((g5 E).2 h.2.2) v34
  have v36 : P36 f := And.intro v35 v24
  exact v36
theorem valid (E : Eqs s u f) : f 11 < f 36 ↔ Valid s u :=
  ((gt_zero (n11 E) rfl).trans (says_pos (b36 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 : ℝ) : (x0 * (1/2:ℝ)) = (x0 / (2:ℝ)) := by field_identity
theorem t8 (E : Eqs s u f) : f 8 = (Real.cos ((u 1) / (2:ℝ))) := (cos_of (r8 E) ((mul_of (r7 E) (l3 E) (n6 E)).trans (e2 (u 1))))
theorem t9 (E : Eqs s u f) : f 9 = (abs (Real.cos ((u 1) / (2:ℝ)))) := (abs_of (r9 E) (t8 E))
theorem e3 (x0 x1 : ℝ) : ((x0 * (2:ℝ)) * x1) = (((2:ℝ) * x0) * x1) := by field_identity
theorem t10 (E : Eqs s u f) : f 10 = (c0 s u) := ((mul_of (r10 E) (mul_of (r5 E) (l2 E) (n4 E)) (t9 E)).trans (e3 (u 0) (abs (Real.cos ((u 1) / (2:ℝ))))))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 37 = (c0 s u) := (pick_yes (r37 E) (valid E) h).trans (t10 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 37 = (s 0) := (pick_no (r37 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 1 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 38 = (0:ℝ) := (pick_yes (r38 E) (valid E) h).trans (n11 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 38 = (1:ℝ) := (pick_no (r38 E) (valid E) h).trans (n13 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 1 then 1 else s 1 := (w1 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1099511627760 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := (dU s u 37 (by decide +kernel) (by decide +kernel))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 38 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 2 2 1 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 2) (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 1 then 1 else s j) (n := 2) (And.intro (And.intro trivial (W0 s u h)) (W1 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 2) (And.intro (And.intro trivial (D0 s u)) (D1 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 2 2 1 Valid next := judged

#print axioms verdict
