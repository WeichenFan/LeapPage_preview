import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract traveling_string_power, SHA-256 9a0a2c92d78e6f69e8e1bec7ce4b8145e4579b3c2425104fa0e4194291fea81f. `s j` are the states, `u k` the inputs:
(s 0) peak_speed
(s 1) mean_power
(s 2) invalid
(u 0) line_density
(u 1) wave_speed
(u 2) amplitude
(u 3) angular_rate
-/

/-- next.peak_speed -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 2) * (u 3))
/-- next.mean_power -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((((u 0) * (u 1)) * (((u 2) * (u 3)) ^ 2)) / (2:ℝ))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/200:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/25:ℝ)) ∧ ((50:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (125:ℝ)) ∧ ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/250:ℝ)) ∧ ((25:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (125:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 4, [
    .bin .mul 5 6,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 8 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 9 10 11 10,
    .bin .sub 11 12,
    .lit 0x3fa47ae147ae147b (1) 25,
    .bin .sub 3 14,
    .ite .gt 15 10 10 13,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 17 4,
    .ite .gt 18 10 10 16,
    .lit 0x405f400000000000 (125) 1,
    .bin .sub 4 20,
    .ite .gt 21 10 10 19,
    .una .neg 5,
    .ite .gt 23 10 10 22,
    .lit 0x3f70624dd2f1a9fc (1) 250,
    .bin .sub 5 25,
    .ite .gt 26 10 10 24,
    .lit 0x4039000000000000 (25) 1,
    .bin .sub 28 6,
    .ite .gt 29 10 10 27,
    .bin .sub 6 20,
    .ite .gt 31 10 10 30,
    .una .abs 2,
    .una .abs 3,
    .bin .add 33 34,
    .una .abs 4,
    .bin .add 35 36,
    .una .abs 5,
    .bin .add 37 38,
    .una .abs 6,
    .bin .add 39 40,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 42 41,
    .ite .gt 43 10 11 10,
    .una .neg 2,
    .ite .gt 45 10 10 44,
    .ite .gt 2 10 10 46,
    .ite .gt 47 10 32 10,
    .ite .gt 48 10 7 0,
    .bin .mul 3 4,
    .bin .mul 7 7,
    .bin .mul 50 51,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 52 53,
    .ite .gt 48 10 54 1,
    .ite .gt 48 10 10 11,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872,
    .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744],
  [49, 55, 56], [⟨.ge, 2, 10⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 57⟩, ⟨.le, 3, 58⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 20⟩, ⟨.ge, 5, 10⟩, ⟨.le, 5, 59⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 20⟩]⟩

def B0 : List Node := [.bin .mul 5 6, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 8 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 9 10 11 10, .bin .sub 11 12, .lit 0x3fa47ae147ae147b (1) 25, .bin .sub 3 14, .ite .gt 15 10 10 13, .lit 0x4049000000000000 (50) 1, .bin .sub 17 4, .ite .gt 18 10 10 16, .lit 0x405f400000000000 (125) 1, .bin .sub 4 20, .ite .gt 21 10 10 19, .una .neg 5, .ite .gt 23 10 10 22, .lit 0x3f70624dd2f1a9fc (1) 250, .bin .sub 5 25, .ite .gt 26 10 10 24, .lit 0x4039000000000000 (25) 1, .bin .sub 28 6, .ite .gt 29 10 10 27, .bin .sub 6 20]
def B1 : List Node := [.ite .gt 31 10 10 30, .una .abs 2, .una .abs 3, .bin .add 33 34, .una .abs 4, .bin .add 35 36, .una .abs 5, .bin .add 37 38, .una .abs 6, .bin .add 39 40, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 42 41, .ite .gt 43 10 11 10, .una .neg 2, .ite .gt 45 10 10 44, .ite .gt 2 10 10 46, .ite .gt 47 10 32 10, .ite .gt 48 10 7 0, .bin .mul 3 4, .bin .mul 7 7, .bin .mul 50 51, .lit 0x3fe0000000000000 (1) 2, .bin .mul 52 53, .ite .gt 48 10 54 1, .ite .gt 48 10 10 11]
def B2 : List Node := [.lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872, .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744]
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
theorem S0 (E : Eqs s u f) : f 7 = f 5 * f 6 ∧ f 8 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 9 = f 8 - f 3 ∧ f 10 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = sel (f 10 < f 9) (f 11) (f 10) ∧ f 13 = f 11 - f 12 ∧ f 14 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 15 = f 3 - f 14 ∧ f 16 = sel (f 10 < f 15) (f 10) (f 13) ∧ f 17 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 18 = f 17 - f 4 ∧ f 19 = sel (f 10 < f 18) (f 10) (f 16) ∧ f 20 = (((125) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 21 = f 4 - f 20 ∧ f 22 = sel (f 10 < f 21) (f 10) (f 19) ∧ f 23 = -f 5 ∧ f 24 = sel (f 10 < f 23) (f 10) (f 22) ∧ f 25 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) ∧ f 26 = f 5 - f 25 ∧ f 27 = sel (f 10 < f 26) (f 10) (f 24) ∧ f 28 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 29 = f 28 - f 6 ∧ f 30 = sel (f 10 < f 29) (f 10) (f 27) ∧ f 31 = f 6 - f 20 ∧ True := (k0 E).1
theorem r7 (E : Eqs s u f) : f 7 = f 5 * f 6 := (S0 E).1
theorem r8 (E : Eqs s u f) : f 8 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S0 E).2.1
theorem r9 (E : Eqs s u f) : f 9 = f 8 - f 3 := (S0 E).2.2.1
theorem r10 (E : Eqs s u f) : f 10 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = sel (f 10 < f 9) (f 11) (f 10) := (S0 E).2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = f 11 - f 12 := (S0 E).2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 3 - f 14 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = sel (f 10 < f 15) (f 10) (f 13) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 17 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = sel (f 10 < f 18) (f 10) (f 16) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (((125) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 4 - f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 10 < f 21) (f 10) (f 19) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = -f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 10 < f 23) (f 10) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 5 - f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 10 < f 26) (f 10) (f 24) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 28 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 10 < f 29) (f 10) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 6 - f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 32 = sel (f 10 < f 31) (f 10) (f 30) ∧ f 33 = |f 2| ∧ f 34 = |f 3| ∧ f 35 = f 33 + f 34 ∧ f 36 = |f 4| ∧ f 37 = f 35 + f 36 ∧ f 38 = |f 5| ∧ f 39 = f 37 + f 38 ∧ f 40 = |f 6| ∧ f 41 = f 39 + f 40 ∧ f 42 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 43 = f 42 - f 41 ∧ f 44 = sel (f 10 < f 43) (f 11) (f 10) ∧ f 45 = -f 2 ∧ f 46 = sel (f 10 < f 45) (f 10) (f 44) ∧ f 47 = sel (f 10 < f 2) (f 10) (f 46) ∧ f 48 = sel (f 10 < f 47) (f 32) (f 10) ∧ f 49 = sel (f 10 < f 48) (f 7) (f 0) ∧ f 50 = f 3 * f 4 ∧ f 51 = f 7 * f 7 ∧ f 52 = f 50 * f 51 ∧ f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 54 = f 52 * f 53 ∧ f 55 = sel (f 10 < f 48) (f 54) (f 1) ∧ f 56 = sel (f 10 < f 48) (f 10) (f 11) ∧ True := (k1 E).1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 10 < f 31) (f 10) (f 30) := (S1 E).1
theorem r33 (E : Eqs s u f) : f 33 = |f 2| := (S1 E).2.1
theorem r34 (E : Eqs s u f) : f 34 = |f 3| := (S1 E).2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 33 + f 34 := (S1 E).2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = |f 4| := (S1 E).2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 35 + f 36 := (S1 E).2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = |f 5| := (S1 E).2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 37 + f 38 := (S1 E).2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = |f 6| := (S1 E).2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 39 + f 40 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 42 - f 41 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 10 < f 43) (f 11) (f 10) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 10 < f 45) (f 10) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 10 < f 2) (f 10) (f 46) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 10 < f 47) (f 32) (f 10) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 10 < f 48) (f 7) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 3 * f 4 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 7 * f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 50 * f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 52 * f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 10 < f 48) (f 54) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 10 < f 48) (f 10) (f 11) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 57 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 58 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ f 59 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := a2 E
theorem r57 (E : Eqs s u f) : f 57 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S2 E).1
theorem r58 (E : Eqs s u f) : f 58 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S2 E).2.1
theorem r59 (E : Eqs s u f) : f 59 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S2 E).2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 3) := E.input 3 (by decide)
theorem n8 (E : Eqs s u f) : f 8 = (1/200:ℝ) := lit_of (r8 E) (by norm_num)
theorem n10 (E : Eqs s u f) : f 10 = (0:ℝ) := lit_of (r10 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (1:ℝ) := lit_of (r11 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (1/25:ℝ) := lit_of (r14 E) (by norm_num)
theorem n17 (E : Eqs s u f) : f 17 = (50:ℝ) := lit_of (r17 E) (by norm_num)
theorem n20 (E : Eqs s u f) : f 20 = (125:ℝ) := lit_of (r20 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (1/250:ℝ) := lit_of (r25 E) (by norm_num)
theorem n28 (E : Eqs s u f) : f 28 = (25:ℝ) := lit_of (r28 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r42 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (1/2:ℝ) := lit_of (r53 E) (by norm_num)
theorem n57 (E : Eqs s u f) : f 57 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r57 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (5764607523034235/144115188075855872:ℝ) := lit_of (r58 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (1152921504606847/288230376151711744:ℝ) := lit_of (r59 E) (by norm_num)
def P12 (f : ℕ → ℝ) : Prop := (f 10 < f 9)
theorem b12 (E : Eqs s u f) : Says (f 12) (P12 f) := says_if (r12 E) (n11 E) (n10 E) Iff.rfl
def P13 (f : ℕ → ℝ) : Prop := ¬P12 f
theorem b13 (E : Eqs s u f) : Says (f 13) (P13 f) := says_not (r13 E) (n11 E) (b12 E)
def P16 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 15) ∧ P13 f
theorem b16 (E : Eqs s u f) : Says (f 16) (P16 f) := says_and_not (r16 E) Iff.rfl (n10 E) (b13 E)
def P19 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 18) ∧ P16 f
theorem b19 (E : Eqs s u f) : Says (f 19) (P19 f) := says_and_not (r19 E) Iff.rfl (n10 E) (b16 E)
def P22 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 21) ∧ P19 f
theorem b22 (E : Eqs s u f) : Says (f 22) (P22 f) := says_and_not (r22 E) Iff.rfl (n10 E) (b19 E)
def P24 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 23) ∧ P22 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_and_not (r24 E) Iff.rfl (n10 E) (b22 E)
def P27 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 26) ∧ P24 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_and_not (r27 E) Iff.rfl (n10 E) (b24 E)
def P30 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 29) ∧ P27 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and_not (r30 E) Iff.rfl (n10 E) (b27 E)
def P32 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 31) ∧ P30 f
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_and_not (r32 E) Iff.rfl (n10 E) (b30 E)
def P44 (f : ℕ → ℝ) : Prop := (f 10 < f 43)
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_if (r44 E) (n11 E) (n10 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 45) ∧ P44 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_and_not (r46 E) Iff.rfl (n10 E) (b44 E)
def P47 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 2) ∧ P46 f
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_and_not (r47 E) Iff.rfl (n10 E) (b46 E)
def P48 (f : ℕ → ℝ) : Prop := P47 f ∧ P32 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and (r48 E) ((gt_zero (n10 E) rfl).trans (says_pos (b47 E))) (b32 E) (n10 E)
def P56 (f : ℕ → ℝ) : Prop := ¬P48 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_unless (r56 E) (n10 E) (n11 E) ((gt_zero (n10 E) rfl).trans (says_pos (b48 E)))
theorem g0 (E : Eqs s u f) : ¬(f 10 < f 9) ↔ ((1/200:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r9 E) (n8 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 10 < f 15) ↔ ((u 0) ≤ (1/25:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r15 E) (l3 E) (n14 E))))
theorem g2 (E : Eqs s u f) : ¬(f 10 < f 18) ↔ ((50:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r18 E) (n17 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 10 < f 21) ↔ ((u 1) ≤ (125:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r21 E) (l4 E) (n20 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 10 < f 23) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff ((neg_of (r23 E) (l5 E)).trans (e0 (u 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 10 < f 26) ↔ ((u 2) ≤ (1/250:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r26 E) (l5 E) (n25 E))))
theorem g6 (E : Eqs s u f) : ¬(f 10 < f 29) ↔ ((25:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r29 E) (n28 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 10 < f 31) ↔ ((u 3) ≤ (125:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r31 E) (l6 E) (n20 E))))
theorem g8 (E : Eqs s u f) : ¬(f 10 < f 45) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff ((neg_of (r45 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g9 (E : Eqs s u f) : ¬(f 10 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (0:ℝ) := abs_le_of (r33 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (1/25:ℝ) := abs_le_of (r34 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m35 (E : Eqs s u f) (h : Valid s u) : f 35 ≤ (1/25:ℝ) := add_bound (r35 E) (m33 E h) (m34 E h) (by norm_num)
theorem m36 (E : Eqs s u f) (h : Valid s u) : f 36 ≤ (125:ℝ) := abs_le_of (r36 E) (l4 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m37 (E : Eqs s u f) (h : Valid s u) : f 37 ≤ (3126/25:ℝ) := add_bound (r37 E) (m35 E h) (m36 E h) (by norm_num)
theorem m38 (E : Eqs s u f) (h : Valid s u) : f 38 ≤ (1/250:ℝ) := abs_le_of (r38 E) (l5 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m39 (E : Eqs s u f) (h : Valid s u) : f 39 ≤ (31261/250:ℝ) := add_bound (r39 E) (m37 E h) (m38 E h) (by norm_num)
theorem m40 (E : Eqs s u f) (h : Valid s u) : f 40 ≤ (125:ℝ) := abs_le_of (r40 E) (l6 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m41 (E : Eqs s u f) (h : Valid s u) : f 41 ≤ (62511/250:ℝ) := add_bound (r41 E) (m39 E h) (m40 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P48 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P48 f := by
  have v16 : P16 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v19 : P19 f := And.intro ((g2 E).2 h.1.2.2.1) v16
  have v22 : P22 f := And.intro ((g3 E).2 h.1.2.2.2.1) v19
  have v24 : P24 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v22
  have v27 : P27 f := And.intro ((g5 E).2 h.1.2.2.2.2.2.1) v24
  have v30 : P30 f := And.intro ((g6 E).2 h.1.2.2.2.2.2.2.1) v27
  have v32 : P32 f := And.intro ((g7 E).2 h.1.2.2.2.2.2.2.2) v30
  have v46 : P46 f := And.intro ((g8 E).2 h.2.1) ((gt_zero (n10 E) rfl).2 (fits (r43 E) (n42 E) (m41 E h) (by norm_num)))
  have v47 : P47 f := And.intro ((g9 E).2 h.2.2) v46
  have v48 : P48 f := And.intro v47 v32
  exact v48
theorem valid (E : Eqs s u f) : f 10 < f 48 ↔ Valid s u :=
  ((gt_zero (n10 E) rfl).trans (says_pos (b48 E))).trans ⟨back E, forth E⟩
theorem t7 (E : Eqs s u f) : f 7 = (c0 s u) := (mul_of (r7 E) (l5 E) (l6 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 49 = (c0 s u) := (pick_yes (r49 E) (valid E) h).trans (t7 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 49 = (s 0) := (pick_no (r49 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e2 (x0 x1 x2 x3 : ℝ) : (((x0 * x1) * ((x2 * x3) * (x2 * x3))) * (1/2:ℝ)) = (((x0 * x1) * ((x2 * x3) ^ 2)) / (2:ℝ)) := by field_identity
theorem t54 (E : Eqs s u f) : f 54 = (c1 s u) := ((mul_of (r54 E) (mul_of (r52 E) (mul_of (r50 E) (l3 E) (l4 E)) (mul_of (r51 E) (t7 E) (t7 E))) (n53 E)).trans (e2 (u 0) (u 1) (u 2) (u 3)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 55 = (c1 s u) := (pick_yes (r55 E) (valid E) h).trans (t54 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 55 = (s 1) := (pick_no (r55 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 56 = (0:ℝ) := (pick_yes (r56 E) (valid E) h).trans (n10 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 56 = (1:ℝ) := (pick_no (r56 E) (valid E) h).trans (n11 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1152921504606846848 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := (dU s u 49 (by decide +kernel) (by decide +kernel))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 55 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 56 (by decide +kernel) (by decide +kernel))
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
