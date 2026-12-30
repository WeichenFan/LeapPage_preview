import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract isotropic_power_spreading, SHA-256 598d903d3d4bf4f23a97aa1b6c548bb9c17985ce8280612dd7254ac9560d2833. `s j` are the states, `u k` the inputs:
(s 0) intensity
(s 1) invalid
(u 0) power
(u 1) radius
-/

/-- next.intensity -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) / (((4:ℝ) * (3141592653589793/1000000000000000:ℝ)) * ((u 1) ^ 2)))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (32:ℝ)) ∧ ((1/2:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (16:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨2, 2, [
    .lit 0x402921fb54442d18 (3141592653589793) 250000000000000,
    .bin .mul 3 3,
    .bin .mul 4 5,
    .una .rcp 6,
    .bin .mul 2 7,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 2,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 10 9 11 9,
    .bin .sub 11 12,
    .lit 0x4040000000000000 (32) 1,
    .bin .sub 2 14,
    .ite .gt 15 9 9 13,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 17 3,
    .ite .gt 18 9 9 16,
    .lit 0x4030000000000000 (16) 1,
    .bin .sub 3 20,
    .ite .gt 21 9 9 19,
    .una .abs 1,
    .una .abs 2,
    .bin .add 23 24,
    .una .abs 3,
    .bin .add 25 26,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 28 27,
    .ite .gt 29 9 11 9,
    .una .neg 1,
    .ite .gt 31 9 9 30,
    .ite .gt 1 9 9 32,
    .ite .gt 33 9 22 9,
    .ite .gt 34 9 8 0,
    .ite .gt 34 9 9 11],
  [35, 36], [⟨.ge, 1, 9⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 17⟩, ⟨.le, 3, 20⟩]⟩

def B0 : List Node := [.lit 0x402921fb54442d18 (3141592653589793) 250000000000000, .bin .mul 3 3, .bin .mul 4 5, .una .rcp 6, .bin .mul 2 7, .lit 0x0000000000000000 (0) 1, .una .neg 2, .lit 0x3ff0000000000000 (1) 1, .ite .gt 10 9 11 9, .bin .sub 11 12, .lit 0x4040000000000000 (32) 1, .bin .sub 2 14, .ite .gt 15 9 9 13, .lit 0x3fe0000000000000 (1) 2, .bin .sub 17 3, .ite .gt 18 9 9 16, .lit 0x4030000000000000 (16) 1, .bin .sub 3 20, .ite .gt 21 9 9 19, .una .abs 1, .una .abs 2, .bin .add 23 24, .una .abs 3, .bin .add 25 26, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1]
def B1 : List Node := [.bin .sub 28 27, .ite .gt 29 9 11 9, .una .neg 1, .ite .gt 31 9 9 30, .ite .gt 1 9 9 32, .ite .gt 33 9 22 9, .ite .gt 34 9 8 0, .ite .gt 34 9 9 11]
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
theorem S0 (E : Eqs s u f) : f 4 = (((3141592653589793) : ℤ) : ℝ) / ((250000000000000 : ℕ) : ℝ) ∧ f 5 = f 3 * f 3 ∧ f 6 = f 4 * f 5 ∧ f 7 = (f 6)⁻¹ ∧ f 8 = f 2 * f 7 ∧ f 9 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 10 = -f 2 ∧ f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = sel (f 9 < f 10) (f 11) (f 9) ∧ f 13 = f 11 - f 12 ∧ f 14 = (((32) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = f 2 - f 14 ∧ f 16 = sel (f 9 < f 15) (f 9) (f 13) ∧ f 17 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 18 = f 17 - f 3 ∧ f 19 = sel (f 9 < f 18) (f 9) (f 16) ∧ f 20 = (((16) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 21 = f 3 - f 20 ∧ f 22 = sel (f 9 < f 21) (f 9) (f 19) ∧ f 23 = |f 1| ∧ f 24 = |f 2| ∧ f 25 = f 23 + f 24 ∧ f 26 = |f 3| ∧ f 27 = f 25 + f 26 ∧ f 28 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k0 E).1
theorem r4 (E : Eqs s u f) : f 4 = (((3141592653589793) : ℤ) : ℝ) / ((250000000000000 : ℕ) : ℝ) := (S0 E).1
theorem r5 (E : Eqs s u f) : f 5 = f 3 * f 3 := (S0 E).2.1
theorem r6 (E : Eqs s u f) : f 6 = f 4 * f 5 := (S0 E).2.2.1
theorem r7 (E : Eqs s u f) : f 7 = (f 6)⁻¹ := (S0 E).2.2.2.1
theorem r8 (E : Eqs s u f) : f 8 = f 2 * f 7 := (S0 E).2.2.2.2.1
theorem r9 (E : Eqs s u f) : f 9 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = -f 2 := (S0 E).2.2.2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = sel (f 9 < f 10) (f 11) (f 9) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = f 11 - f 12 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((32) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 2 - f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = sel (f 9 < f 15) (f 9) (f 13) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 17 - f 3 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = sel (f 9 < f 18) (f 9) (f 16) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (((16) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 3 - f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 9 < f 21) (f 9) (f 19) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = |f 1| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = |f 2| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 23 + f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = |f 3| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 25 + f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 29 = f 28 - f 27 ∧ f 30 = sel (f 9 < f 29) (f 11) (f 9) ∧ f 31 = -f 1 ∧ f 32 = sel (f 9 < f 31) (f 9) (f 30) ∧ f 33 = sel (f 9 < f 1) (f 9) (f 32) ∧ f 34 = sel (f 9 < f 33) (f 22) (f 9) ∧ f 35 = sel (f 9 < f 34) (f 8) (f 0) ∧ f 36 = sel (f 9 < f 34) (f 9) (f 11) ∧ True := a1 E
theorem r29 (E : Eqs s u f) : f 29 = f 28 - f 27 := (S1 E).1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 9 < f 29) (f 11) (f 9) := (S1 E).2.1
theorem r31 (E : Eqs s u f) : f 31 = -f 1 := (S1 E).2.2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 9 < f 31) (f 9) (f 30) := (S1 E).2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 9 < f 1) (f 9) (f 32) := (S1 E).2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = sel (f 9 < f 33) (f 22) (f 9) := (S1 E).2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 9 < f 34) (f 8) (f 0) := (S1 E).2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 9 < f 34) (f 9) (f 11) := (S1 E).2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (u 0) := E.input 0 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 1) := E.input 1 (by decide)
theorem n4 (E : Eqs s u f) : f 4 = (3141592653589793/250000000000000:ℝ) := lit_of (r4 E) (by norm_num)
theorem n9 (E : Eqs s u f) : f 9 = (0:ℝ) := lit_of (r9 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (1:ℝ) := lit_of (r11 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (32:ℝ) := lit_of (r14 E) (by norm_num)
theorem n17 (E : Eqs s u f) : f 17 = (1/2:ℝ) := lit_of (r17 E) (by norm_num)
theorem n20 (E : Eqs s u f) : f 20 = (16:ℝ) := lit_of (r20 E) (by norm_num)
theorem n28 (E : Eqs s u f) : f 28 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r28 E) (by norm_num)
def P12 (f : ℕ → ℝ) : Prop := (f 9 < f 10)
theorem b12 (E : Eqs s u f) : Says (f 12) (P12 f) := says_if (r12 E) (n11 E) (n9 E) Iff.rfl
def P13 (f : ℕ → ℝ) : Prop := ¬P12 f
theorem b13 (E : Eqs s u f) : Says (f 13) (P13 f) := says_not (r13 E) (n11 E) (b12 E)
def P16 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 15) ∧ P13 f
theorem b16 (E : Eqs s u f) : Says (f 16) (P16 f) := says_and_not (r16 E) Iff.rfl (n9 E) (b13 E)
def P19 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 18) ∧ P16 f
theorem b19 (E : Eqs s u f) : Says (f 19) (P19 f) := says_and_not (r19 E) Iff.rfl (n9 E) (b16 E)
def P22 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 21) ∧ P19 f
theorem b22 (E : Eqs s u f) : Says (f 22) (P22 f) := says_and_not (r22 E) Iff.rfl (n9 E) (b19 E)
def P30 (f : ℕ → ℝ) : Prop := (f 9 < f 29)
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_if (r30 E) (n11 E) (n9 E) Iff.rfl
def P32 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 31) ∧ P30 f
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_and_not (r32 E) Iff.rfl (n9 E) (b30 E)
def P33 (f : ℕ → ℝ) : Prop := ¬(f 9 < f 1) ∧ P32 f
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_and_not (r33 E) Iff.rfl (n9 E) (b32 E)
def P34 (f : ℕ → ℝ) : Prop := P33 f ∧ P22 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_and (r34 E) ((gt_zero (n9 E) rfl).trans (says_pos (b33 E))) (b22 E) (n9 E)
def P36 (f : ℕ → ℝ) : Prop := ¬P34 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_unless (r36 E) (n9 E) (n11 E) ((gt_zero (n9 E) rfl).trans (says_pos (b34 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 9 < f 10) ↔ ((0:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff ((neg_of (r10 E) (l2 E)).trans (e0 (u 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 9 < f 15) ↔ ((u 0) ≤ (32:ℝ)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff (sub_of (r15 E) (l2 E) (n14 E))))
theorem g2 (E : Eqs s u f) : ¬(f 9 < f 18) ↔ ((1/2:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff (sub_of (r18 E) (n17 E) (l3 E))))
theorem g3 (E : Eqs s u f) : ¬(f 9 < f 21) ↔ ((u 1) ≤ (16:ℝ)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff (sub_of (r21 E) (l3 E) (n20 E))))
theorem g4 (E : Eqs s u f) : ¬(f 9 < f 31) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff ((neg_of (r31 E) (l1 E)).trans (e0 (s 1)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g5 (E : Eqs s u f) : ¬(f 9 < f 1) ↔ ((s 1) ≤ (0:ℝ)) := ((not_congr (gt_zero (n9 E) rfl)).trans (le_iff ((l1 E).trans (e1 (s 1)))))
theorem m23 (E : Eqs s u f) (h : Valid s u) : f 23 ≤ (0:ℝ) := abs_le_of (r23 E) (l1 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m24 (E : Eqs s u f) (h : Valid s u) : f 24 ≤ (32:ℝ) := abs_le_of (r24 E) (l2 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m25 (E : Eqs s u f) (h : Valid s u) : f 25 ≤ (32:ℝ) := add_bound (r25 E) (m23 E h) (m24 E h) (by norm_num)
theorem m26 (E : Eqs s u f) (h : Valid s u) : f 26 ≤ (16:ℝ) := abs_le_of (r26 E) (l3 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m27 (E : Eqs s u f) (h : Valid s u) : f 27 ≤ (48:ℝ) := add_bound (r27 E) (m25 E h) (m26 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P34 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P34 f := by
  have v16 : P16 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v19 : P19 f := And.intro ((g2 E).2 h.1.2.2.1) v16
  have v22 : P22 f := And.intro ((g3 E).2 h.1.2.2.2) v19
  have v32 : P32 f := And.intro ((g4 E).2 h.2.1) ((gt_zero (n9 E) rfl).2 (fits (r29 E) (n28 E) (m27 E h) (by norm_num)))
  have v33 : P33 f := And.intro ((g5 E).2 h.2.2) v32
  have v34 : P34 f := And.intro v33 v22
  exact v34
theorem valid (E : Eqs s u f) : f 9 < f 34 ↔ Valid s u :=
  ((gt_zero (n9 E) rfl).trans (says_pos (b34 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : (x0 * (((3141592653589793/250000000000000:ℝ) * (x1 * x1))⁻¹)) = (x0 / (((4:ℝ) * (3141592653589793/1000000000000000:ℝ)) * (x1 ^ 2))) := by field_identity
theorem t8 (E : Eqs s u f) : f 8 = (c0 s u) := ((mul_of (r8 E) (l2 E) (rcp_of (r7 E) (mul_of (r6 E) (n4 E) (mul_of (r5 E) (l3 E) (l3 E))))).trans (e2 (u 0) (u 1)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 35 = (c0 s u) := (pick_yes (r35 E) (valid E) h).trans (t8 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 35 = (s 0) := (pick_no (r35 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 1 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 36 = (0:ℝ) := (pick_yes (r36 E) (valid E) h).trans (n9 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 36 = (1:ℝ) := (pick_no (r36 E) (valid E) h).trans (n11 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 1 then 1 else s 1 := (w1 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 103079214704 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 496 k = true → prog.defR s u k := closed_sound (C := 496) (K := []) (N := [6]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r6 (eqs s u)) (n4 (eqs s u)) (mul_of (r5 (eqs s u)) (l3 (eqs s u)) (l3 (eqs s u)))) (LT.lt.ne' (mul_pos (by norm_num : (0:ℝ) < (3141592653589793/250000000000000:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1))))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 8 := dV h 8 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 31) (c := .gt) (a := 34) (b := 9) (x := 8) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 34 (by decide +kernel) (by decide +kernel)) (dU s u 9 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 36 (by decide +kernel) (by decide +kernel))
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
