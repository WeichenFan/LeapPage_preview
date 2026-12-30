import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract wave_local_acceleration, SHA-256 eace985ed466573cd7cdc2e4ea771c3a6d765af46c62300cf7e2e591c3f1b6ce. `s j` are the states, `u k` the inputs:
(s 0) acceleration
(s 1) invalid
(u 0) speed
(u 1) second_x
-/

/-- next.acceleration -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 0) ^ 2) * (u 1))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (16:ℝ)) ∧ ((-1:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨2, 2, [
    .bin .mul 2 2,
    .bin .mul 3 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 6 2,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 7 8 6 8,
    .bin .sub 6 9,
    .lit 0x4030000000000000 (16) 1,
    .bin .sub 2 11,
    .ite .gt 12 8 8 10,
    .lit 0xbff0000000000000 (-1) 1,
    .bin .sub 14 3,
    .ite .gt 15 8 8 13,
    .bin .sub 3 6,
    .ite .gt 17 8 8 16,
    .una .abs 1,
    .una .abs 2,
    .bin .add 19 20,
    .una .abs 3,
    .bin .add 21 22,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 24 23,
    .ite .gt 25 8 6 8,
    .una .neg 1,
    .ite .gt 27 8 8 26,
    .ite .gt 1 8 8 28,
    .ite .gt 29 8 18 8,
    .ite .gt 30 8 5 0,
    .ite .gt 30 8 8 6],
  [31, 32], [⟨.ge, 1, 8⟩, ⟨.le, 1, 8⟩, ⟨.ge, 2, 6⟩, ⟨.le, 2, 11⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 6⟩]⟩

def B0 : List Node := [.bin .mul 2 2, .bin .mul 3 4, .lit 0x3ff0000000000000 (1) 1, .bin .sub 6 2, .lit 0x0000000000000000 (0) 1, .ite .gt 7 8 6 8, .bin .sub 6 9, .lit 0x4030000000000000 (16) 1, .bin .sub 2 11, .ite .gt 12 8 8 10, .lit 0xbff0000000000000 (-1) 1, .bin .sub 14 3, .ite .gt 15 8 8 13, .bin .sub 3 6, .ite .gt 17 8 8 16, .una .abs 1, .una .abs 2, .bin .add 19 20, .una .abs 3, .bin .add 21 22, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 24 23, .ite .gt 25 8 6 8, .una .neg 1, .ite .gt 27 8 8 26]
def B1 : List Node := [.ite .gt 1 8 8 28, .ite .gt 29 8 18 8, .ite .gt 30 8 5 0, .ite .gt 30 8 8 6]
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
theorem S0 (E : Eqs s u f) : f 4 = f 2 * f 2 ∧ f 5 = f 3 * f 4 ∧ f 6 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 7 = f 6 - f 2 ∧ f 8 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 9 = sel (f 8 < f 7) (f 6) (f 8) ∧ f 10 = f 6 - f 9 ∧ f 11 = (((16) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = f 2 - f 11 ∧ f 13 = sel (f 8 < f 12) (f 8) (f 10) ∧ f 14 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = f 14 - f 3 ∧ f 16 = sel (f 8 < f 15) (f 8) (f 13) ∧ f 17 = f 3 - f 6 ∧ f 18 = sel (f 8 < f 17) (f 8) (f 16) ∧ f 19 = |f 1| ∧ f 20 = |f 2| ∧ f 21 = f 19 + f 20 ∧ f 22 = |f 3| ∧ f 23 = f 21 + f 22 ∧ f 24 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 25 = f 24 - f 23 ∧ f 26 = sel (f 8 < f 25) (f 6) (f 8) ∧ f 27 = -f 1 ∧ f 28 = sel (f 8 < f 27) (f 8) (f 26) ∧ True := (k0 E).1
theorem r4 (E : Eqs s u f) : f 4 = f 2 * f 2 := (S0 E).1
theorem r5 (E : Eqs s u f) : f 5 = f 3 * f 4 := (S0 E).2.1
theorem r6 (E : Eqs s u f) : f 6 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r7 (E : Eqs s u f) : f 7 = f 6 - f 2 := (S0 E).2.2.2.1
theorem r8 (E : Eqs s u f) : f 8 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r9 (E : Eqs s u f) : f 9 = sel (f 8 < f 7) (f 6) (f 8) := (S0 E).2.2.2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = f 6 - f 9 := (S0 E).2.2.2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((16) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 2 - f 11 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = sel (f 8 < f 12) (f 8) (f 10) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 14 - f 3 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = sel (f 8 < f 15) (f 8) (f 13) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 3 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = sel (f 8 < f 17) (f 8) (f 16) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = |f 1| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = |f 2| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 19 + f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = |f 3| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 21 + f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 24 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = sel (f 8 < f 25) (f 6) (f 8) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = -f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 8 < f 27) (f 8) (f 26) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 29 = sel (f 8 < f 1) (f 8) (f 28) ∧ f 30 = sel (f 8 < f 29) (f 18) (f 8) ∧ f 31 = sel (f 8 < f 30) (f 5) (f 0) ∧ f 32 = sel (f 8 < f 30) (f 8) (f 6) ∧ True := a1 E
theorem r29 (E : Eqs s u f) : f 29 = sel (f 8 < f 1) (f 8) (f 28) := (S1 E).1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 8 < f 29) (f 18) (f 8) := (S1 E).2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 8 < f 30) (f 5) (f 0) := (S1 E).2.2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 8 < f 30) (f 8) (f 6) := (S1 E).2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (u 0) := E.input 0 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 1) := E.input 1 (by decide)
theorem n6 (E : Eqs s u f) : f 6 = (1:ℝ) := lit_of (r6 E) (by norm_num)
theorem n8 (E : Eqs s u f) : f 8 = (0:ℝ) := lit_of (r8 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (16:ℝ) := lit_of (r11 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (-1:ℝ) := lit_of (r14 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r24 E) (by norm_num)
def P9 (f : ℕ → ℝ) : Prop := (f 8 < f 7)
theorem b9 (E : Eqs s u f) : Says (f 9) (P9 f) := says_if (r9 E) (n6 E) (n8 E) Iff.rfl
def P10 (f : ℕ → ℝ) : Prop := ¬P9 f
theorem b10 (E : Eqs s u f) : Says (f 10) (P10 f) := says_not (r10 E) (n6 E) (b9 E)
def P13 (f : ℕ → ℝ) : Prop := ¬(f 8 < f 12) ∧ P10 f
theorem b13 (E : Eqs s u f) : Says (f 13) (P13 f) := says_and_not (r13 E) Iff.rfl (n8 E) (b10 E)
def P16 (f : ℕ → ℝ) : Prop := ¬(f 8 < f 15) ∧ P13 f
theorem b16 (E : Eqs s u f) : Says (f 16) (P16 f) := says_and_not (r16 E) Iff.rfl (n8 E) (b13 E)
def P18 (f : ℕ → ℝ) : Prop := ¬(f 8 < f 17) ∧ P16 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_and_not (r18 E) Iff.rfl (n8 E) (b16 E)
def P26 (f : ℕ → ℝ) : Prop := (f 8 < f 25)
theorem b26 (E : Eqs s u f) : Says (f 26) (P26 f) := says_if (r26 E) (n6 E) (n8 E) Iff.rfl
def P28 (f : ℕ → ℝ) : Prop := ¬(f 8 < f 27) ∧ P26 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n8 E) (b26 E)
def P29 (f : ℕ → ℝ) : Prop := ¬(f 8 < f 1) ∧ P28 f
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_and_not (r29 E) Iff.rfl (n8 E) (b28 E)
def P30 (f : ℕ → ℝ) : Prop := P29 f ∧ P18 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and (r30 E) ((gt_zero (n8 E) rfl).trans (says_pos (b29 E))) (b18 E) (n8 E)
def P32 (f : ℕ → ℝ) : Prop := ¬P30 f
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_unless (r32 E) (n8 E) (n6 E) ((gt_zero (n8 E) rfl).trans (says_pos (b30 E)))
theorem g0 (E : Eqs s u f) : ¬(f 8 < f 7) ↔ ((1:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n8 E) rfl)).trans (le_iff (sub_of (r7 E) (n6 E) (l2 E))))
theorem g1 (E : Eqs s u f) : ¬(f 8 < f 12) ↔ ((u 0) ≤ (16:ℝ)) := ((not_congr (gt_zero (n8 E) rfl)).trans (le_iff (sub_of (r12 E) (l2 E) (n11 E))))
theorem g2 (E : Eqs s u f) : ¬(f 8 < f 15) ↔ ((-1:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n8 E) rfl)).trans (le_iff (sub_of (r15 E) (n14 E) (l3 E))))
theorem g3 (E : Eqs s u f) : ¬(f 8 < f 17) ↔ ((u 1) ≤ (1:ℝ)) := ((not_congr (gt_zero (n8 E) rfl)).trans (le_iff (sub_of (r17 E) (l3 E) (n6 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 8 < f 27) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n8 E) rfl)).trans (le_iff ((neg_of (r27 E) (l1 E)).trans (e0 (s 1)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g5 (E : Eqs s u f) : ¬(f 8 < f 1) ↔ ((s 1) ≤ (0:ℝ)) := ((not_congr (gt_zero (n8 E) rfl)).trans (le_iff ((l1 E).trans (e1 (s 1)))))
theorem m19 (E : Eqs s u f) (h : Valid s u) : f 19 ≤ (0:ℝ) := abs_le_of (r19 E) (l1 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m20 (E : Eqs s u f) (h : Valid s u) : f 20 ≤ (16:ℝ) := abs_le_of (r20 E) (l2 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m21 (E : Eqs s u f) (h : Valid s u) : f 21 ≤ (16:ℝ) := add_bound (r21 E) (m19 E h) (m20 E h) (by norm_num)
theorem m22 (E : Eqs s u f) (h : Valid s u) : f 22 ≤ (1:ℝ) := abs_le_of (r22 E) (l3 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m23 (E : Eqs s u f) (h : Valid s u) : f 23 ≤ (17:ℝ) := add_bound (r23 E) (m21 E h) (m22 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P30 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P30 f := by
  have v13 : P13 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v16 : P16 f := And.intro ((g2 E).2 h.1.2.2.1) v13
  have v18 : P18 f := And.intro ((g3 E).2 h.1.2.2.2) v16
  have v28 : P28 f := And.intro ((g4 E).2 h.2.1) ((gt_zero (n8 E) rfl).2 (fits (r25 E) (n24 E) (m23 E h) (by norm_num)))
  have v29 : P29 f := And.intro ((g5 E).2 h.2.2) v28
  have v30 : P30 f := And.intro v29 v18
  exact v30
theorem valid (E : Eqs s u f) : f 8 < f 30 ↔ Valid s u :=
  ((gt_zero (n8 E) rfl).trans (says_pos (b30 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = ((x1 ^ 2) * x0) := by field_identity
theorem t5 (E : Eqs s u f) : f 5 = (c0 s u) := ((mul_of (r5 E) (l3 E) (mul_of (r4 E) (l2 E) (l2 E))).trans (e2 (u 1) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 31 = (c0 s u) := (pick_yes (r31 E) (valid E) h).trans (t5 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 31 = (s 0) := (pick_no (r31 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 1 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 32 = (0:ℝ) := (pick_yes (r32 E) (valid E) h).trans (n8 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 32 = (1:ℝ) := (pick_no (r32 E) (valid E) h).trans (n6 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 1 then 1 else s 1 := (w1 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 8589934576 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := (dU s u 31 (by decide +kernel) (by decide +kernel))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 32 (by decide +kernel) (by decide +kernel))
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
