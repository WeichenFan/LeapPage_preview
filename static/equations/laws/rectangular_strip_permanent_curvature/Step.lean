import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract rectangular_strip_permanent_curvature, SHA-256 08b45e19a2c1228da849866ddfe3457679437d6d6520df751cbedb56943e4856. `s j` are the states, `u k` the inputs:
(s 0) permanent
(s 1) recovered
(s 2) invalid
(u 0) modulus
(u 1) flow_stress
(u 2) thickness
(u 3) peak
-/

/-- first_yield -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((2:ℝ) * (u 1)) / ((u 0) * (u 2)))
/-- magnitude -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (abs (u 3))
/-- plastic_fraction -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((max ((c1 s u) - (c0 s u)) (0:ℝ)) / (max (c1 s u) (c0 s u)))
/-- retained -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((u 3) * ((c2 s u) ^ 2)) * ((3:ℝ) - (c2 s u))) / (2:ℝ))
/-- next.permanent -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.recovered -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((u 3) - (c3 s u))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((50000000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (210000000000:ℝ)) ∧ ((50000000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (300000000:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/250:ℝ)) ∧ ((-5/2:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (5/2:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c4 s u), (c5 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 4, [
    .una .abs 6,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 4 8,
    .bin .mul 3 5,
    .una .rcp 10,
    .bin .mul 9 11,
    .bin .sub 7 12,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 13 14,
    .ite .gt 13 14 7 12,
    .una .rcp 16,
    .bin .mul 15 17,
    .bin .mul 18 18,
    .bin .mul 6 19,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 21 18,
    .bin .mul 20 22,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 23 24,
    .lit 0x42274876e8000000 (50000000000) 1,
    .bin .sub 26 3,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 27 14 28 14,
    .bin .sub 28 29,
    .lit 0x4248727cda000000 (210000000000) 1,
    .bin .sub 3 31,
    .ite .gt 32 14 14 30,
    .lit 0x4187d78400000000 (50000000) 1,
    .bin .sub 34 4,
    .ite .gt 35 14 14 33,
    .lit 0x41b1e1a300000000 (300000000) 1,
    .bin .sub 4 37,
    .ite .gt 38 14 14 36,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 40 5,
    .ite .gt 41 14 14 39,
    .lit 0x3f70624dd2f1a9fc (1) 250,
    .bin .sub 5 43,
    .ite .gt 44 14 14 42,
    .lit 0x4004000000000000 (5) 2,
    .lit 0xc004000000000000 (-5) 2,
    .bin .sub 47 6,
    .ite .gt 48 14 14 45,
    .bin .sub 6 46,
    .ite .gt 50 14 14 49,
    .una .abs 2,
    .una .abs 3,
    .bin .add 52 53,
    .una .abs 4,
    .bin .add 54 55,
    .una .abs 5,
    .bin .add 56 57,
    .bin .add 7 58,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 60 59,
    .ite .gt 61 14 28 14,
    .una .neg 2,
    .ite .gt 63 14 14 62,
    .ite .gt 2 14 14 64,
    .ite .gt 65 14 51 14,
    .ite .gt 66 14 25 0,
    .bin .sub 6 25,
    .ite .gt 66 14 68 1,
    .ite .gt 66 14 14 28,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744],
  [67, 69, 70], [⟨.ge, 2, 14⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 26⟩, ⟨.le, 3, 31⟩, ⟨.ge, 4, 34⟩, ⟨.le, 4, 37⟩, ⟨.ge, 5, 71⟩, ⟨.le, 5, 72⟩, ⟨.ge, 6, 47⟩, ⟨.le, 6, 46⟩]⟩

def B0 : List Node := [.una .abs 6, .lit 0x4000000000000000 (2) 1, .bin .mul 4 8, .bin .mul 3 5, .una .rcp 10, .bin .mul 9 11, .bin .sub 7 12, .lit 0x0000000000000000 (0) 1, .bin .max 13 14, .ite .gt 13 14 7 12, .una .rcp 16, .bin .mul 15 17, .bin .mul 18 18, .bin .mul 6 19, .lit 0x4008000000000000 (3) 1, .bin .sub 21 18, .bin .mul 20 22, .lit 0x3fe0000000000000 (1) 2, .bin .mul 23 24, .lit 0x42274876e8000000 (50000000000) 1, .bin .sub 26 3, .lit 0x3ff0000000000000 (1) 1, .ite .gt 27 14 28 14, .bin .sub 28 29, .lit 0x4248727cda000000 (210000000000) 1]
def B1 : List Node := [.bin .sub 3 31, .ite .gt 32 14 14 30, .lit 0x4187d78400000000 (50000000) 1, .bin .sub 34 4, .ite .gt 35 14 14 33, .lit 0x41b1e1a300000000 (300000000) 1, .bin .sub 4 37, .ite .gt 38 14 14 36, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 40 5, .ite .gt 41 14 14 39, .lit 0x3f70624dd2f1a9fc (1) 250, .bin .sub 5 43, .ite .gt 44 14 14 42, .lit 0x4004000000000000 (5) 2, .lit 0xc004000000000000 (-5) 2, .bin .sub 47 6, .ite .gt 48 14 14 45, .bin .sub 6 46, .ite .gt 50 14 14 49, .una .abs 2, .una .abs 3, .bin .add 52 53, .una .abs 4, .bin .add 54 55]
def B2 : List Node := [.una .abs 5, .bin .add 56 57, .bin .add 7 58, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 60 59, .ite .gt 61 14 28 14, .una .neg 2, .ite .gt 63 14 14 62, .ite .gt 2 14 14 64, .ite .gt 65 14 51 14, .ite .gt 66 14 25 0, .bin .sub 6 25, .ite .gt 66 14 68 1, .ite .gt 66 14 14 28, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744]
def T2 : List Node := B2
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 3, f k = s k
  input : ∀ k < 4, f (3 + k) = u k
  rows : Rows f T0 7
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 7 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 7 ∧ Rows f T1 32 := rows_append B0 T1 7 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 32 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 32 ∧ Rows f T2 57 := rows_append B1 T2 32 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 57 := (k1 E).2
theorem S0 (E : Eqs s u f) : f 7 = |f 6| ∧ f 8 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 9 = f 4 * f 8 ∧ f 10 = f 3 * f 5 ∧ f 11 = (f 10)⁻¹ ∧ f 12 = f 9 * f 11 ∧ f 13 = f 7 - f 12 ∧ f 14 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = max (f 13) (f 14) ∧ f 16 = sel (f 14 < f 13) (f 7) (f 12) ∧ f 17 = (f 16)⁻¹ ∧ f 18 = f 15 * f 17 ∧ f 19 = f 18 * f 18 ∧ f 20 = f 6 * f 19 ∧ f 21 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 22 = f 21 - f 18 ∧ f 23 = f 20 * f 22 ∧ f 24 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 25 = f 23 * f 24 ∧ f 26 = (((50000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 26 - f 3 ∧ f 28 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 29 = sel (f 14 < f 27) (f 28) (f 14) ∧ f 30 = f 28 - f 29 ∧ f 31 = (((210000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k0 E).1
theorem r7 (E : Eqs s u f) : f 7 = |f 6| := (S0 E).1
theorem r8 (E : Eqs s u f) : f 8 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.1
theorem r9 (E : Eqs s u f) : f 9 = f 4 * f 8 := (S0 E).2.2.1
theorem r10 (E : Eqs s u f) : f 10 = f 3 * f 5 := (S0 E).2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (f 10)⁻¹ := (S0 E).2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 9 * f 11 := (S0 E).2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = f 7 - f 12 := (S0 E).2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = max (f 13) (f 14) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = sel (f 14 < f 13) (f 7) (f 12) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (f 16)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 15 * f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 18 * f 18 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 6 * f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 21 - f 18 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 20 * f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 23 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((50000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 3 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = sel (f 14 < f 27) (f 28) (f 14) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 28 - f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (((210000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 32 = f 3 - f 31 ∧ f 33 = sel (f 14 < f 32) (f 14) (f 30) ∧ f 34 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 35 = f 34 - f 4 ∧ f 36 = sel (f 14 < f 35) (f 14) (f 33) ∧ f 37 = (((300000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = f 4 - f 37 ∧ f 39 = sel (f 14 < f 38) (f 14) (f 36) ∧ f 40 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 41 = f 40 - f 5 ∧ f 42 = sel (f 14 < f 41) (f 14) (f 39) ∧ f 43 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) ∧ f 44 = f 5 - f 43 ∧ f 45 = sel (f 14 < f 44) (f 14) (f 42) ∧ f 46 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 47 = (((-5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 48 = f 47 - f 6 ∧ f 49 = sel (f 14 < f 48) (f 14) (f 45) ∧ f 50 = f 6 - f 46 ∧ f 51 = sel (f 14 < f 50) (f 14) (f 49) ∧ f 52 = |f 2| ∧ f 53 = |f 3| ∧ f 54 = f 52 + f 53 ∧ f 55 = |f 4| ∧ f 56 = f 54 + f 55 ∧ True := (k1 E).1
theorem r32 (E : Eqs s u f) : f 32 = f 3 - f 31 := (S1 E).1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 14 < f 32) (f 14) (f 30) := (S1 E).2.1
theorem r34 (E : Eqs s u f) : f 34 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 34 - f 4 := (S1 E).2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 14 < f 35) (f 14) (f 33) := (S1 E).2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((300000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 4 - f 37 := (S1 E).2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 14 < f 38) (f 14) (f 36) := (S1 E).2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 40 - f 5 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 14 < f 41) (f 14) (f 39) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 5 - f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 14 < f 44) (f 14) (f 42) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((-5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 47 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 14 < f 48) (f 14) (f 45) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 6 - f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 14 < f 50) (f 14) (f 49) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = |f 2| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = |f 3| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 52 + f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = |f 4| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 54 + f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 57 = |f 5| ∧ f 58 = f 56 + f 57 ∧ f 59 = f 7 + f 58 ∧ f 60 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 61 = f 60 - f 59 ∧ f 62 = sel (f 14 < f 61) (f 28) (f 14) ∧ f 63 = -f 2 ∧ f 64 = sel (f 14 < f 63) (f 14) (f 62) ∧ f 65 = sel (f 14 < f 2) (f 14) (f 64) ∧ f 66 = sel (f 14 < f 65) (f 51) (f 14) ∧ f 67 = sel (f 14 < f 66) (f 25) (f 0) ∧ f 68 = f 6 - f 25 ∧ f 69 = sel (f 14 < f 66) (f 68) (f 1) ∧ f 70 = sel (f 14 < f 66) (f 14) (f 28) ∧ f 71 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 72 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := a2 E
theorem r57 (E : Eqs s u f) : f 57 = |f 5| := (S2 E).1
theorem r58 (E : Eqs s u f) : f 58 = f 56 + f 57 := (S2 E).2.1
theorem r59 (E : Eqs s u f) : f 59 = f 7 + f 58 := (S2 E).2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 60 - f 59 := (S2 E).2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 14 < f 61) (f 28) (f 14) := (S2 E).2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = -f 2 := (S2 E).2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 14 < f 63) (f 14) (f 62) := (S2 E).2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 14 < f 2) (f 14) (f 64) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 14 < f 65) (f 51) (f 14) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 14 < f 66) (f 25) (f 0) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 6 - f 25 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 14 < f 66) (f 68) (f 1) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 14 < f 66) (f 14) (f 28) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 3) := E.input 3 (by decide)
theorem n8 (E : Eqs s u f) : f 8 = (2:ℝ) := lit_of (r8 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (0:ℝ) := lit_of (r14 E) (by norm_num)
theorem n21 (E : Eqs s u f) : f 21 = (3:ℝ) := lit_of (r21 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (1/2:ℝ) := lit_of (r24 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (50000000000:ℝ) := lit_of (r26 E) (by norm_num)
theorem n28 (E : Eqs s u f) : f 28 = (1:ℝ) := lit_of (r28 E) (by norm_num)
theorem n31 (E : Eqs s u f) : f 31 = (210000000000:ℝ) := lit_of (r31 E) (by norm_num)
theorem n34 (E : Eqs s u f) : f 34 = (50000000:ℝ) := lit_of (r34 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (300000000:ℝ) := lit_of (r37 E) (by norm_num)
theorem n40 (E : Eqs s u f) : f 40 = (1/1000:ℝ) := lit_of (r40 E) (by norm_num)
theorem n43 (E : Eqs s u f) : f 43 = (1/250:ℝ) := lit_of (r43 E) (by norm_num)
theorem n46 (E : Eqs s u f) : f 46 = (5/2:ℝ) := lit_of (r46 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (-5/2:ℝ) := lit_of (r47 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r60 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r71 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (1152921504606847/288230376151711744:ℝ) := lit_of (r72 E) (by norm_num)
def P29 (f : ℕ → ℝ) : Prop := (f 14 < f 27)
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_if (r29 E) (n28 E) (n14 E) Iff.rfl
def P30 (f : ℕ → ℝ) : Prop := ¬P29 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_not (r30 E) (n28 E) (b29 E)
def P33 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 32) ∧ P30 f
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_and_not (r33 E) Iff.rfl (n14 E) (b30 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 35) ∧ P33 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n14 E) (b33 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 38) ∧ P36 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n14 E) (b36 E)
def P42 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 41) ∧ P39 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n14 E) (b39 E)
def P45 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 44) ∧ P42 f
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_and_not (r45 E) Iff.rfl (n14 E) (b42 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 48) ∧ P45 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n14 E) (b45 E)
def P51 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 50) ∧ P49 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and_not (r51 E) Iff.rfl (n14 E) (b49 E)
def P62 (f : ℕ → ℝ) : Prop := (f 14 < f 61)
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_if (r62 E) (n28 E) (n14 E) Iff.rfl
def P64 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 63) ∧ P62 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n14 E) (b62 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 2) ∧ P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n14 E) (b64 E)
def P66 (f : ℕ → ℝ) : Prop := P65 f ∧ P51 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and (r66 E) ((gt_zero (n14 E) rfl).trans (says_pos (b65 E))) (b51 E) (n14 E)
def P70 (f : ℕ → ℝ) : Prop := ¬P66 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_unless (r70 E) (n14 E) (n28 E) ((gt_zero (n14 E) rfl).trans (says_pos (b66 E)))
theorem g0 (E : Eqs s u f) : ¬(f 14 < f 27) ↔ ((50000000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r27 E) (n26 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 14 < f 32) ↔ ((u 0) ≤ (210000000000:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r32 E) (l3 E) (n31 E))))
theorem g2 (E : Eqs s u f) : ¬(f 14 < f 35) ↔ ((50000000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r35 E) (n34 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 14 < f 38) ↔ ((u 1) ≤ (300000000:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r38 E) (l4 E) (n37 E))))
theorem g4 (E : Eqs s u f) : ¬(f 14 < f 41) ↔ ((1/1000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r41 E) (n40 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 14 < f 44) ↔ ((u 2) ≤ (1/250:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r44 E) (l5 E) (n43 E))))
theorem g6 (E : Eqs s u f) : ¬(f 14 < f 48) ↔ ((-5/2:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r48 E) (n47 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 14 < f 50) ↔ ((u 3) ≤ (5/2:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r50 E) (l6 E) (n46 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g8 (E : Eqs s u f) : ¬(f 14 < f 63) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff ((neg_of (r63 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g9 (E : Eqs s u f) : ¬(f 14 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m7 (E : Eqs s u f) (h : Valid s u) : f 7 ≤ (5/2:ℝ) := abs_le_of (r7 E) (l6 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m52 (E : Eqs s u f) (h : Valid s u) : f 52 ≤ (0:ℝ) := abs_le_of (r52 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m53 (E : Eqs s u f) (h : Valid s u) : f 53 ≤ (210000000000:ℝ) := abs_le_of (r53 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m54 (E : Eqs s u f) (h : Valid s u) : f 54 ≤ (210000000000:ℝ) := add_bound (r54 E) (m52 E h) (m53 E h) (by norm_num)
theorem m55 (E : Eqs s u f) (h : Valid s u) : f 55 ≤ (300000000:ℝ) := abs_le_of (r55 E) (l4 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m56 (E : Eqs s u f) (h : Valid s u) : f 56 ≤ (210300000000:ℝ) := add_bound (r56 E) (m54 E h) (m55 E h) (by norm_num)
theorem m57 (E : Eqs s u f) (h : Valid s u) : f 57 ≤ (1/250:ℝ) := abs_le_of (r57 E) (l5 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m58 (E : Eqs s u f) (h : Valid s u) : f 58 ≤ (52575000000001/250:ℝ) := add_bound (r58 E) (m56 E h) (m57 E h) (by norm_num)
theorem m59 (E : Eqs s u f) (h : Valid s u) : f 59 ≤ (26287500000313/125:ℝ) := add_bound (r59 E) (m7 E h) (m58 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P66 f) : Valid s u := by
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
  have q16 := q15.1
  have q17 := q15.2
  have q18 := q17.1
  have q19 := q17.2
  exact (And.intro (And.intro ((g0 E).1 q19) (And.intro ((g1 E).1 q18) (And.intro ((g2 E).1 q16) (And.intro ((g3 E).1 q14) (And.intro ((g4 E).1 q12) (And.intro ((g5 E).1 q10) (And.intro ((g6 E).1 q8) ((g7 E).1 q6)))))))) (And.intro ((g8 E).1 q4) ((g9 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P66 f := by
  have v33 : P33 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v36 : P36 f := And.intro ((g2 E).2 h.1.2.2.1) v33
  have v39 : P39 f := And.intro ((g3 E).2 h.1.2.2.2.1) v36
  have v42 : P42 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v39
  have v45 : P45 f := And.intro ((g5 E).2 h.1.2.2.2.2.2.1) v42
  have v49 : P49 f := And.intro ((g6 E).2 h.1.2.2.2.2.2.2.1) v45
  have v51 : P51 f := And.intro ((g7 E).2 h.1.2.2.2.2.2.2.2) v49
  have v64 : P64 f := And.intro ((g8 E).2 h.2.1) ((gt_zero (n14 E) rfl).2 (fits (r61 E) (n60 E) (m59 E h) (by norm_num)))
  have v65 : P65 f := And.intro ((g9 E).2 h.2.2) v64
  have v66 : P66 f := And.intro v65 v51
  exact v66
theorem valid (E : Eqs s u f) : f 14 < f 66 ↔ Valid s u :=
  ((gt_zero (n14 E) rfl).trans (says_pos (b66 E))).trans ⟨back E, forth E⟩
theorem t7 (E : Eqs s u f) : f 7 = (c1 s u) := (abs_of (r7 E) (l6 E))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * (2:ℝ)) * ((x1 * x2)⁻¹)) = (((2:ℝ) * x0) / (x1 * x2)) := by field_identity
theorem t12 (E : Eqs s u f) : f 12 = (c0 s u) := ((mul_of (r12 E) (mul_of (r9 E) (l4 E) (n8 E)) (rcp_of (r11 E) (mul_of (r10 E) (l3 E) (l5 E)))).trans (e2 (u 1) (u 0) (u 2)))
noncomputable def p13 (s u : ℕ → ℝ) : ℝ := ((c1 s u) - (c0 s u))
theorem t13 (E : Eqs s u f) : f 13 = (p13 s u) := (sub_of (r13 E) (t7 E) (t12 E))
theorem t15 (E : Eqs s u f) : f 15 = (max ((c1 s u) - (c0 s u)) (0:ℝ)) := (max_of (r15 E) (t13 E) (n14 E))
theorem t16 (E : Eqs s u f) : f 16 = (max (c1 s u) (c0 s u)) := ((max_sel (r16 E) (n14 E) (t13 E) (t7 E) (t12 E)))
theorem e3 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t18 (E : Eqs s u f) : f 18 = (c2 s u) := ((mul_of (r18 E) (t15 E) (rcp_of (r17 E) (t16 E))).trans (e3 (max ((c1 s u) - (c0 s u)) (0:ℝ)) (max (c1 s u) (c0 s u))))
theorem e4 (x0 x1 : ℝ) : (((x0 * (x1 * x1)) * ((3:ℝ) - x1)) * (1/2:ℝ)) = (((x0 * (x1 ^ 2)) * ((3:ℝ) - x1)) / (2:ℝ)) := by field_identity
theorem t25 (E : Eqs s u f) : f 25 = (c3 s u) := ((mul_of (r25 E) (mul_of (r23 E) (mul_of (r20 E) (l6 E) (mul_of (r19 E) (t18 E) (t18 E))) (sub_of (r22 E) (n21 E) (t18 E))) (n24 E)).trans (e4 (u 3) (c2 s u)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 67 = (c4 s u) := (pick_yes (r67 E) (valid E) h).trans (t25 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 67 = (s 0) := (pick_no (r67 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t68 (E : Eqs s u f) : f 68 = (c5 s u) := (sub_of (r68 E) (l6 E) (t25 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 69 = (c5 s u) := (pick_yes (r69 E) (valid E) h).trans (t68 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 69 = (s 1) := (pick_no (r69 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 70 = (0:ℝ) := (pick_yes (r70 E) (valid E) h).trans (n14 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 70 = (1:ℝ) := (pick_no (r70 E) (valid E) h).trans (n28 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 8411715297611507320704 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 295147905179419934592 k = true → prog.defR s u k := closed_sound (C := 295147905179419934592) (K := []) (N := [10, 16]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r10 (eqs s u)) (l3 (eqs s u)) (l5 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000000000:ℝ)) h.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.1)))) (And.intro (ne_of (t16 (eqs s u)) (LT.lt.ne' (lt_max_of_lt_right (show (0:ℝ) < (c0 s u) from (div_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000000:ℝ)) h.1.2.2.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000000000:ℝ)) h.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.1))))))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 25 := dV h 25 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 60) (c := .gt) (a := 66) (b := 14) (x := 25) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 66 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 68 := dV h 68 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 62) (c := .gt) (a := 66) (b := 14) (x := 68) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 66 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 70 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 3 4 2 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 3) (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 2 then 1 else s j) (n := 3) (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 3) (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 3 4 2 Valid next := judged

#print axioms verdict
