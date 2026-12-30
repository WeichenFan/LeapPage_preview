import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract traveling_sound_intensity, SHA-256 d8cf01b27e59ffff4e6a084b0859ec16f6dba2495a55001b5b64f8e2772ef2f8. `s j` are the states, `u k` the inputs:
(s 0) intensity
(s 1) invalid
(u 0) density
(u 1) speed
(u 2) peak_pressure
-/

/-- next.intensity -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 2) ^ 2) / (((2:ℝ) * (u 0)) * (u 1)))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2:ℝ)) ∧ ((300:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (360:ℝ)) ∧ ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (2:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨2, 3, [
    .bin .mul 4 4,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 2 6,
    .bin .mul 3 7,
    .una .rcp 8,
    .bin .mul 5 9,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 11 2,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 12 13 11 13,
    .bin .sub 11 14,
    .bin .sub 2 6,
    .ite .gt 16 13 13 15,
    .lit 0x4072c00000000000 (300) 1,
    .bin .sub 18 3,
    .ite .gt 19 13 13 17,
    .lit 0x4076800000000000 (360) 1,
    .bin .sub 3 21,
    .ite .gt 22 13 13 20,
    .una .neg 4,
    .ite .gt 24 13 13 23,
    .bin .sub 4 6,
    .ite .gt 26 13 13 25,
    .una .abs 1,
    .una .abs 2,
    .bin .add 28 29,
    .una .abs 3,
    .bin .add 30 31,
    .una .abs 4,
    .bin .add 32 33,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 35 34,
    .ite .gt 36 13 11 13,
    .una .neg 1,
    .ite .gt 38 13 13 37,
    .ite .gt 1 13 13 39,
    .ite .gt 40 13 27 13,
    .ite .gt 41 13 10 0,
    .ite .gt 41 13 13 11],
  [42, 43], [⟨.ge, 1, 13⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 6⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 21⟩, ⟨.ge, 4, 13⟩, ⟨.le, 4, 6⟩]⟩

def B0 : List Node := [.bin .mul 4 4, .lit 0x4000000000000000 (2) 1, .bin .mul 2 6, .bin .mul 3 7, .una .rcp 8, .bin .mul 5 9, .lit 0x3ff0000000000000 (1) 1, .bin .sub 11 2, .lit 0x0000000000000000 (0) 1, .ite .gt 12 13 11 13, .bin .sub 11 14, .bin .sub 2 6, .ite .gt 16 13 13 15, .lit 0x4072c00000000000 (300) 1, .bin .sub 18 3, .ite .gt 19 13 13 17, .lit 0x4076800000000000 (360) 1, .bin .sub 3 21, .ite .gt 22 13 13 20, .una .neg 4, .ite .gt 24 13 13 23, .bin .sub 4 6, .ite .gt 26 13 13 25, .una .abs 1, .una .abs 2]
def B1 : List Node := [.bin .add 28 29, .una .abs 3, .bin .add 30 31, .una .abs 4, .bin .add 32 33, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 35 34, .ite .gt 36 13 11 13, .una .neg 1, .ite .gt 38 13 13 37, .ite .gt 1 13 13 39, .ite .gt 40 13 27 13, .ite .gt 41 13 10 0, .ite .gt 41 13 13 11]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 2, f k = s k
  input : ∀ k < 3, f (2 + k) = u k
  rows : Rows f T0 5
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 5 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 5 ∧ Rows f T1 30 := rows_append B0 T1 5 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 30 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 5 = f 4 * f 4 ∧ f 6 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 7 = f 2 * f 6 ∧ f 8 = f 3 * f 7 ∧ f 9 = (f 8)⁻¹ ∧ f 10 = f 5 * f 9 ∧ f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = f 11 - f 2 ∧ f 13 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 14 = sel (f 13 < f 12) (f 11) (f 13) ∧ f 15 = f 11 - f 14 ∧ f 16 = f 2 - f 6 ∧ f 17 = sel (f 13 < f 16) (f 13) (f 15) ∧ f 18 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 19 = f 18 - f 3 ∧ f 20 = sel (f 13 < f 19) (f 13) (f 17) ∧ f 21 = (((360) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 22 = f 3 - f 21 ∧ f 23 = sel (f 13 < f 22) (f 13) (f 20) ∧ f 24 = -f 4 ∧ f 25 = sel (f 13 < f 24) (f 13) (f 23) ∧ f 26 = f 4 - f 6 ∧ f 27 = sel (f 13 < f 26) (f 13) (f 25) ∧ f 28 = |f 1| ∧ f 29 = |f 2| ∧ True := (k0 E).1
theorem r5 (E : Eqs s u f) : f 5 = f 4 * f 4 := (S0 E).1
theorem r6 (E : Eqs s u f) : f 6 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.1
theorem r7 (E : Eqs s u f) : f 7 = f 2 * f 6 := (S0 E).2.2.1
theorem r8 (E : Eqs s u f) : f 8 = f 3 * f 7 := (S0 E).2.2.2.1
theorem r9 (E : Eqs s u f) : f 9 = (f 8)⁻¹ := (S0 E).2.2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = f 5 * f 9 := (S0 E).2.2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 11 - f 2 := (S0 E).2.2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = sel (f 13 < f 12) (f 11) (f 13) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 11 - f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 2 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = sel (f 13 < f 16) (f 13) (f 15) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 18 - f 3 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = sel (f 13 < f 19) (f 13) (f 17) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (((360) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 3 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = sel (f 13 < f 22) (f 13) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = -f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = sel (f 13 < f 24) (f 13) (f 23) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 4 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 13 < f 26) (f 13) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = |f 1| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = |f 2| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 30 = f 28 + f 29 ∧ f 31 = |f 3| ∧ f 32 = f 30 + f 31 ∧ f 33 = |f 4| ∧ f 34 = f 32 + f 33 ∧ f 35 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 36 = f 35 - f 34 ∧ f 37 = sel (f 13 < f 36) (f 11) (f 13) ∧ f 38 = -f 1 ∧ f 39 = sel (f 13 < f 38) (f 13) (f 37) ∧ f 40 = sel (f 13 < f 1) (f 13) (f 39) ∧ f 41 = sel (f 13 < f 40) (f 27) (f 13) ∧ f 42 = sel (f 13 < f 41) (f 10) (f 0) ∧ f 43 = sel (f 13 < f 41) (f 13) (f 11) ∧ True := a1 E
theorem r30 (E : Eqs s u f) : f 30 = f 28 + f 29 := (S1 E).1
theorem r31 (E : Eqs s u f) : f 31 = |f 3| := (S1 E).2.1
theorem r32 (E : Eqs s u f) : f 32 = f 30 + f 31 := (S1 E).2.2.1
theorem r33 (E : Eqs s u f) : f 33 = |f 4| := (S1 E).2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 32 + f 33 := (S1 E).2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 35 - f 34 := (S1 E).2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 13 < f 36) (f 11) (f 13) := (S1 E).2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 13 < f 38) (f 13) (f 37) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 13 < f 1) (f 13) (f 39) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 13 < f 40) (f 27) (f 13) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 13 < f 41) (f 10) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 13 < f 41) (f 13) (f 11) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (u 0) := E.input 0 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 1) := E.input 1 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 2) := E.input 2 (by decide)
theorem n6 (E : Eqs s u f) : f 6 = (2:ℝ) := lit_of (r6 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (1:ℝ) := lit_of (r11 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (0:ℝ) := lit_of (r13 E) (by norm_num)
theorem n18 (E : Eqs s u f) : f 18 = (300:ℝ) := lit_of (r18 E) (by norm_num)
theorem n21 (E : Eqs s u f) : f 21 = (360:ℝ) := lit_of (r21 E) (by norm_num)
theorem n35 (E : Eqs s u f) : f 35 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r35 E) (by norm_num)
def P14 (f : ℕ → ℝ) : Prop := (f 13 < f 12)
theorem b14 (E : Eqs s u f) : Says (f 14) (P14 f) := says_if (r14 E) (n11 E) (n13 E) Iff.rfl
def P15 (f : ℕ → ℝ) : Prop := ¬P14 f
theorem b15 (E : Eqs s u f) : Says (f 15) (P15 f) := says_not (r15 E) (n11 E) (b14 E)
def P17 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 16) ∧ P15 f
theorem b17 (E : Eqs s u f) : Says (f 17) (P17 f) := says_and_not (r17 E) Iff.rfl (n13 E) (b15 E)
def P20 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 19) ∧ P17 f
theorem b20 (E : Eqs s u f) : Says (f 20) (P20 f) := says_and_not (r20 E) Iff.rfl (n13 E) (b17 E)
def P23 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 22) ∧ P20 f
theorem b23 (E : Eqs s u f) : Says (f 23) (P23 f) := says_and_not (r23 E) Iff.rfl (n13 E) (b20 E)
def P25 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 24) ∧ P23 f
theorem b25 (E : Eqs s u f) : Says (f 25) (P25 f) := says_and_not (r25 E) Iff.rfl (n13 E) (b23 E)
def P27 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 26) ∧ P25 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_and_not (r27 E) Iff.rfl (n13 E) (b25 E)
def P37 (f : ℕ → ℝ) : Prop := (f 13 < f 36)
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_if (r37 E) (n11 E) (n13 E) Iff.rfl
def P39 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 38) ∧ P37 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n13 E) (b37 E)
def P40 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 1) ∧ P39 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_and_not (r40 E) Iff.rfl (n13 E) (b39 E)
def P41 (f : ℕ → ℝ) : Prop := P40 f ∧ P27 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and (r41 E) ((gt_zero (n13 E) rfl).trans (says_pos (b40 E))) (b27 E) (n13 E)
def P43 (f : ℕ → ℝ) : Prop := ¬P41 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_unless (r43 E) (n13 E) (n11 E) ((gt_zero (n13 E) rfl).trans (says_pos (b41 E)))
theorem g0 (E : Eqs s u f) : ¬(f 13 < f 12) ↔ ((1:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r12 E) (n11 E) (l2 E))))
theorem g1 (E : Eqs s u f) : ¬(f 13 < f 16) ↔ ((u 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r16 E) (l2 E) (n6 E))))
theorem g2 (E : Eqs s u f) : ¬(f 13 < f 19) ↔ ((300:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r19 E) (n18 E) (l3 E))))
theorem g3 (E : Eqs s u f) : ¬(f 13 < f 22) ↔ ((u 1) ≤ (360:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r22 E) (l3 E) (n21 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 13 < f 24) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff ((neg_of (r24 E) (l4 E)).trans (e0 (u 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 13 < f 26) ↔ ((u 2) ≤ (2:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r26 E) (l4 E) (n6 E))))
theorem g6 (E : Eqs s u f) : ¬(f 13 < f 38) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff ((neg_of (r38 E) (l1 E)).trans (e0 (s 1)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 13 < f 1) ↔ ((s 1) ≤ (0:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff ((l1 E).trans (e1 (s 1)))))
theorem m28 (E : Eqs s u f) (h : Valid s u) : f 28 ≤ (0:ℝ) := abs_le_of (r28 E) (l1 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m29 (E : Eqs s u f) (h : Valid s u) : f 29 ≤ (2:ℝ) := abs_le_of (r29 E) (l2 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m30 (E : Eqs s u f) (h : Valid s u) : f 30 ≤ (2:ℝ) := add_bound (r30 E) (m28 E h) (m29 E h) (by norm_num)
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (360:ℝ) := abs_le_of (r31 E) (l3 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (362:ℝ) := add_bound (r32 E) (m30 E h) (m31 E h) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (2:ℝ) := abs_le_of (r33 E) (l4 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (364:ℝ) := add_bound (r34 E) (m32 E h) (m33 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P41 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P41 f := by
  have v17 : P17 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v20 : P20 f := And.intro ((g2 E).2 h.1.2.2.1) v17
  have v23 : P23 f := And.intro ((g3 E).2 h.1.2.2.2.1) v20
  have v25 : P25 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v23
  have v27 : P27 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v25
  have v39 : P39 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n13 E) rfl).2 (fits (r36 E) (n35 E) (m34 E h) (by norm_num)))
  have v40 : P40 f := And.intro ((g7 E).2 h.2.2) v39
  have v41 : P41 f := And.intro v40 v27
  exact v41
theorem valid (E : Eqs s u f) : f 13 < f 41 ↔ Valid s u :=
  ((gt_zero (n13 E) rfl).trans (says_pos (b41 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * x0) * ((x1 * (x2 * (2:ℝ)))⁻¹)) = ((x0 ^ 2) / (((2:ℝ) * x2) * x1)) := by field_identity
theorem t10 (E : Eqs s u f) : f 10 = (c0 s u) := ((mul_of (r10 E) (mul_of (r5 E) (l4 E) (l4 E)) (rcp_of (r9 E) (mul_of (r8 E) (l3 E) (mul_of (r7 E) (l2 E) (n6 E))))).trans (e2 (u 2) (u 1) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 42 = (c0 s u) := (pick_yes (r42 E) (valid E) h).trans (t10 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 42 = (s 0) := (pick_no (r42 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 1 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 43 = (0:ℝ) := (pick_yes (r43 E) (valid E) h).trans (n13 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 43 = (1:ℝ) := (pick_no (r43 E) (valid E) h).trans (n11 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 1 then 1 else s 1 := (w1 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 13194139531744 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 2016 k = true → prog.defR s u k := closed_sound (C := 2016) (K := []) (N := [8]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r8 (eqs s u)) (l3 (eqs s u)) (mul_of (r7 (eqs s u)) (l2 (eqs s u)) (n6 (eqs s u)))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (300:ℝ)) h.1.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.1) (by norm_num : (0:ℝ) < (2:ℝ)))))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 10 := dV h 10 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 37) (c := .gt) (a := 41) (b := 13) (x := 10) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 41 (by decide +kernel) (by decide +kernel)) (dU s u 13 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 43 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 2 3 1 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 2) (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 1 then 1 else s j) (n := 2) (And.intro (And.intro trivial (W0 s u h)) (W1 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 2) (And.intro (And.intro trivial (D0 s u)) (D1 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 2 3 1 Valid next := judged

#print axioms verdict
