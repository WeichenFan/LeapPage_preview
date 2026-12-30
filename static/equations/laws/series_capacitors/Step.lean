import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract series_capacitors, SHA-256 568e704e456f09c7aafcc00e3241c45b6226103149a64967787a25edd8e53c06. `s j` are the states, `u k` the inputs:
(s 0) equivalent
(s 1) charge
(s 2) drop_a
(s 3) drop_b
(s 4) invalid
(u 0) first
(u 1) second
(u 2) voltage
-/

/-- next.equivalent -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 0) * (u 1)) / ((u 0) + (u 1)))
/-- next.charge -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((((u 2) * (u 0)) * (u 1)) / ((u 0) + (u 1)))
/-- next.drop_a -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 2) * (u 1)) / ((u 0) + (u 1)))
/-- next.drop_b -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 2) * (u 0)) / ((u 0) + (u 1)))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/1000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/100:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/100:ℝ)) ∧ ((-48:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (48:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (c2 s u), (c3 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 3, [
    .bin .mul 5 6,
    .bin .add 5 6,
    .una .rcp 9,
    .bin .mul 8 10,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 12 5,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 13 14 15 14,
    .bin .sub 15 16,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 5 18,
    .ite .gt 19 14 14 17,
    .bin .sub 12 6,
    .ite .gt 21 14 14 20,
    .bin .sub 6 18,
    .ite .gt 23 14 14 22,
    .lit 0x4048000000000000 (48) 1,
    .lit 0xc048000000000000 (-48) 1,
    .bin .sub 26 7,
    .ite .gt 27 14 14 24,
    .bin .sub 7 25,
    .ite .gt 29 14 14 28,
    .una .abs 4,
    .una .abs 5,
    .bin .add 31 32,
    .una .abs 6,
    .bin .add 33 34,
    .una .abs 7,
    .bin .add 35 36,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 38 37,
    .ite .gt 39 14 15 14,
    .una .neg 4,
    .ite .gt 41 14 14 40,
    .ite .gt 4 14 14 42,
    .ite .gt 43 14 30 14,
    .ite .gt 44 14 11 0,
    .bin .mul 5 7,
    .bin .mul 6 46,
    .bin .mul 10 47,
    .ite .gt 44 14 48 1,
    .bin .mul 6 7,
    .bin .mul 10 50,
    .ite .gt 44 14 51 2,
    .bin .mul 10 46,
    .ite .gt 44 14 53 3,
    .ite .gt 44 14 14 15,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488],
  [45, 49, 52, 54, 55], [⟨.ge, 4, 14⟩, ⟨.le, 4, 14⟩, ⟨.ge, 5, 56⟩, ⟨.le, 5, 57⟩, ⟨.ge, 6, 56⟩, ⟨.le, 6, 57⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 25⟩]⟩

def B0 : List Node := [.bin .mul 5 6, .bin .add 5 6, .una .rcp 9, .bin .mul 8 10, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 12 5, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 13 14 15 14, .bin .sub 15 16, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 5 18, .ite .gt 19 14 14 17, .bin .sub 12 6, .ite .gt 21 14 14 20, .bin .sub 6 18, .ite .gt 23 14 14 22, .lit 0x4048000000000000 (48) 1, .lit 0xc048000000000000 (-48) 1, .bin .sub 26 7, .ite .gt 27 14 14 24, .bin .sub 7 25, .ite .gt 29 14 14 28, .una .abs 4, .una .abs 5]
def B1 : List Node := [.bin .add 31 32, .una .abs 6, .bin .add 33 34, .una .abs 7, .bin .add 35 36, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 38 37, .ite .gt 39 14 15 14, .una .neg 4, .ite .gt 41 14 14 40, .ite .gt 4 14 14 42, .ite .gt 43 14 30 14, .ite .gt 44 14 11 0, .bin .mul 5 7, .bin .mul 6 46, .bin .mul 10 47, .ite .gt 44 14 48 1, .bin .mul 6 7, .bin .mul 10 50, .ite .gt 44 14 51 2, .bin .mul 10 46, .ite .gt 44 14 53 3, .ite .gt 44 14 14 15, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 5, f k = s k
  input : ∀ k < 3, f (5 + k) = u k
  rows : Rows f T0 8
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 8 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 8 ∧ Rows f T1 33 := rows_append B0 T1 8 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 33 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 8 = f 5 * f 6 ∧ f 9 = f 5 + f 6 ∧ f 10 = (f 9)⁻¹ ∧ f 11 = f 8 * f 10 ∧ f 12 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 13 = f 12 - f 5 ∧ f 14 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 16 = sel (f 14 < f 13) (f 15) (f 14) ∧ f 17 = f 15 - f 16 ∧ f 18 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 19 = f 5 - f 18 ∧ f 20 = sel (f 14 < f 19) (f 14) (f 17) ∧ f 21 = f 12 - f 6 ∧ f 22 = sel (f 14 < f 21) (f 14) (f 20) ∧ f 23 = f 6 - f 18 ∧ f 24 = sel (f 14 < f 23) (f 14) (f 22) ∧ f 25 = (((48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = (((-48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 26 - f 7 ∧ f 28 = sel (f 14 < f 27) (f 14) (f 24) ∧ f 29 = f 7 - f 25 ∧ f 30 = sel (f 14 < f 29) (f 14) (f 28) ∧ f 31 = |f 4| ∧ f 32 = |f 5| ∧ True := (k0 E).1
theorem r8 (E : Eqs s u f) : f 8 = f 5 * f 6 := (S0 E).1
theorem r9 (E : Eqs s u f) : f 9 = f 5 + f 6 := (S0 E).2.1
theorem r10 (E : Eqs s u f) : f 10 = (f 9)⁻¹ := (S0 E).2.2.1
theorem r11 (E : Eqs s u f) : f 11 = f 8 * f 10 := (S0 E).2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = f 12 - f 5 := (S0 E).2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = sel (f 14 < f 13) (f 15) (f 14) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 15 - f 16 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 5 - f 18 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = sel (f 14 < f 19) (f 14) (f 17) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 12 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 14 < f 21) (f 14) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 6 - f 18 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 14 < f 23) (f 14) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((-48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 14 < f 27) (f 14) (f 24) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 7 - f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 14 < f 29) (f 14) (f 28) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = |f 4| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = |f 5| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 33 = f 31 + f 32 ∧ f 34 = |f 6| ∧ f 35 = f 33 + f 34 ∧ f 36 = |f 7| ∧ f 37 = f 35 + f 36 ∧ f 38 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 39 = f 38 - f 37 ∧ f 40 = sel (f 14 < f 39) (f 15) (f 14) ∧ f 41 = -f 4 ∧ f 42 = sel (f 14 < f 41) (f 14) (f 40) ∧ f 43 = sel (f 14 < f 4) (f 14) (f 42) ∧ f 44 = sel (f 14 < f 43) (f 30) (f 14) ∧ f 45 = sel (f 14 < f 44) (f 11) (f 0) ∧ f 46 = f 5 * f 7 ∧ f 47 = f 6 * f 46 ∧ f 48 = f 10 * f 47 ∧ f 49 = sel (f 14 < f 44) (f 48) (f 1) ∧ f 50 = f 6 * f 7 ∧ f 51 = f 10 * f 50 ∧ f 52 = sel (f 14 < f 44) (f 51) (f 2) ∧ f 53 = f 10 * f 46 ∧ f 54 = sel (f 14 < f 44) (f 53) (f 3) ∧ f 55 = sel (f 14 < f 44) (f 14) (f 15) ∧ f 56 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 57 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ True := a1 E
theorem r33 (E : Eqs s u f) : f 33 = f 31 + f 32 := (S1 E).1
theorem r34 (E : Eqs s u f) : f 34 = |f 6| := (S1 E).2.1
theorem r35 (E : Eqs s u f) : f 35 = f 33 + f 34 := (S1 E).2.2.1
theorem r36 (E : Eqs s u f) : f 36 = |f 7| := (S1 E).2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 35 + f 36 := (S1 E).2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 38 - f 37 := (S1 E).2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 14 < f 39) (f 15) (f 14) := (S1 E).2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = -f 4 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 14 < f 41) (f 14) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 14 < f 4) (f 14) (f 42) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 14 < f 43) (f 30) (f 14) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 14 < f 44) (f 11) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 5 * f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 6 * f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 10 * f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 14 < f 44) (f 48) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 6 * f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 10 * f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 14 < f 44) (f 51) (f 2) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 10 * f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 14 < f 44) (f 53) (f 3) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 14 < f 44) (f 14) (f 15) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 0) := E.input 0 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 1) := E.input 1 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 2) := E.input 2 (by decide)
theorem n12 (E : Eqs s u f) : f 12 = (1/1000000:ℝ) := lit_of (r12 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (0:ℝ) := lit_of (r14 E) (by norm_num)
theorem n15 (E : Eqs s u f) : f 15 = (1:ℝ) := lit_of (r15 E) (by norm_num)
theorem n18 (E : Eqs s u f) : f 18 = (1/100:ℝ) := lit_of (r18 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (48:ℝ) := lit_of (r25 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (-48:ℝ) := lit_of (r26 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r38 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r56 E) (by norm_num)
theorem n57 (E : Eqs s u f) : f 57 = (5764607523034235/576460752303423488:ℝ) := lit_of (r57 E) (by norm_num)
def P16 (f : ℕ → ℝ) : Prop := (f 14 < f 13)
theorem b16 (E : Eqs s u f) : Says (f 16) (P16 f) := says_if (r16 E) (n15 E) (n14 E) Iff.rfl
def P17 (f : ℕ → ℝ) : Prop := ¬P16 f
theorem b17 (E : Eqs s u f) : Says (f 17) (P17 f) := says_not (r17 E) (n15 E) (b16 E)
def P20 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 19) ∧ P17 f
theorem b20 (E : Eqs s u f) : Says (f 20) (P20 f) := says_and_not (r20 E) Iff.rfl (n14 E) (b17 E)
def P22 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 21) ∧ P20 f
theorem b22 (E : Eqs s u f) : Says (f 22) (P22 f) := says_and_not (r22 E) Iff.rfl (n14 E) (b20 E)
def P24 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 23) ∧ P22 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_and_not (r24 E) Iff.rfl (n14 E) (b22 E)
def P28 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 27) ∧ P24 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n14 E) (b24 E)
def P30 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 29) ∧ P28 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and_not (r30 E) Iff.rfl (n14 E) (b28 E)
def P40 (f : ℕ → ℝ) : Prop := (f 14 < f 39)
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_if (r40 E) (n15 E) (n14 E) Iff.rfl
def P42 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 41) ∧ P40 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n14 E) (b40 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 4) ∧ P42 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n14 E) (b42 E)
def P44 (f : ℕ → ℝ) : Prop := P43 f ∧ P30 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and (r44 E) ((gt_zero (n14 E) rfl).trans (says_pos (b43 E))) (b30 E) (n14 E)
def P55 (f : ℕ → ℝ) : Prop := ¬P44 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_unless (r55 E) (n14 E) (n15 E) ((gt_zero (n14 E) rfl).trans (says_pos (b44 E)))
theorem g0 (E : Eqs s u f) : ¬(f 14 < f 13) ↔ ((1/1000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r13 E) (n12 E) (l5 E))))
theorem g1 (E : Eqs s u f) : ¬(f 14 < f 19) ↔ ((u 0) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r19 E) (l5 E) (n18 E))))
theorem g2 (E : Eqs s u f) : ¬(f 14 < f 21) ↔ ((1/1000000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r21 E) (n12 E) (l6 E))))
theorem g3 (E : Eqs s u f) : ¬(f 14 < f 23) ↔ ((u 1) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r23 E) (l6 E) (n18 E))))
theorem g4 (E : Eqs s u f) : ¬(f 14 < f 27) ↔ ((-48:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r27 E) (n26 E) (l7 E))))
theorem g5 (E : Eqs s u f) : ¬(f 14 < f 29) ↔ ((u 2) ≤ (48:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r29 E) (l7 E) (n25 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 14 < f 41) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff ((neg_of (r41 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 14 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (0:ℝ) := abs_le_of (r31 E) (l4 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (1/100:ℝ) := abs_le_of (r32 E) (l5 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (1/100:ℝ) := add_bound (r33 E) (m31 E h) (m32 E h) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (1/100:ℝ) := abs_le_of (r34 E) (l6 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m35 (E : Eqs s u f) (h : Valid s u) : f 35 ≤ (1/50:ℝ) := add_bound (r35 E) (m33 E h) (m34 E h) (by norm_num)
theorem m36 (E : Eqs s u f) (h : Valid s u) : f 36 ≤ (48:ℝ) := abs_le_of (r36 E) (l7 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m37 (E : Eqs s u f) (h : Valid s u) : f 37 ≤ (2401/50:ℝ) := add_bound (r37 E) (m35 E h) (m36 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P44 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P44 f := by
  have v20 : P20 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v22 : P22 f := And.intro ((g2 E).2 h.1.2.2.1) v20
  have v24 : P24 f := And.intro ((g3 E).2 h.1.2.2.2.1) v22
  have v28 : P28 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v24
  have v30 : P30 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v28
  have v42 : P42 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n14 E) rfl).2 (fits (r39 E) (n38 E) (m37 E h) (by norm_num)))
  have v43 : P43 f := And.intro ((g7 E).2 h.2.2) v42
  have v44 : P44 f := And.intro v43 v30
  exact v44
theorem valid (E : Eqs s u f) : f 14 < f 44 ↔ Valid s u :=
  ((gt_zero (n14 E) rfl).trans (says_pos (b44 E))).trans ⟨back E, forth E⟩
noncomputable def p10 (s u : ℕ → ℝ) : ℝ := (((u 0) + (u 1))⁻¹)
theorem t10 (E : Eqs s u f) : f 10 = (p10 s u) := (rcp_of (r10 E) (add_of (r9 E) (l5 E) (l6 E)))
theorem e2 (x0 x1 : ℝ) : ((x0 * x1) * ((x0 + x1)⁻¹)) = ((x0 * x1) / (x0 + x1)) := by field_identity
theorem t11 (E : Eqs s u f) : f 11 = (c0 s u) := ((mul_of (r11 E) (mul_of (r8 E) (l5 E) (l6 E)) (t10 E)).trans (e2 (u 0) (u 1)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 45 = (c0 s u) := (pick_yes (r45 E) (valid E) h).trans (t11 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 45 = (s 0) := (pick_no (r45 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p46 (s u : ℕ → ℝ) : ℝ := ((u 0) * (u 2))
theorem t46 (E : Eqs s u f) : f 46 = (p46 s u) := (mul_of (r46 E) (l5 E) (l7 E))
theorem e3 (x0 x1 x2 : ℝ) : (((x0 + x1)⁻¹) * (x1 * (x0 * x2))) = (((x2 * x0) * x1) / (x0 + x1)) := by field_identity
theorem t48 (E : Eqs s u f) : f 48 = (c1 s u) := ((mul_of (r48 E) (t10 E) (mul_of (r47 E) (l6 E) (t46 E))).trans (e3 (u 0) (u 1) (u 2)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 49 = (c1 s u) := (pick_yes (r49 E) (valid E) h).trans (t48 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 49 = (s 1) := (pick_no (r49 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 x2 : ℝ) : (((x0 + x1)⁻¹) * (x1 * x2)) = ((x2 * x1) / (x0 + x1)) := by field_identity
theorem t51 (E : Eqs s u f) : f 51 = (c2 s u) := ((mul_of (r51 E) (t10 E) (mul_of (r50 E) (l6 E) (l7 E))).trans (e4 (u 0) (u 1) (u 2)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 52 = (c2 s u) := (pick_yes (r52 E) (valid E) h).trans (t51 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 52 = (s 2) := (pick_no (r52 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 x2 : ℝ) : (((x0 + x1)⁻¹) * (x0 * x2)) = ((x2 * x0) / (x0 + x1)) := by field_identity
theorem t53 (E : Eqs s u f) : f 53 = (c3 s u) := ((mul_of (r53 E) (t10 E) (t46 E)).trans (e5 (u 0) (u 1) (u 2)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 54 = (c3 s u) := (pick_yes (r54 E) (valid E) h).trans (t53 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 54 = (s 3) := (pick_no (r54 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 55 = (0:ℝ) := (pick_yes (r55 E) (valid E) h).trans (n14 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 55 = (1:ℝ) := (pick_no (r55 E) (valid E) h).trans (n15 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 253573769644208896 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 12877480184516352 k = true → prog.defR s u k := closed_sound (C := 12877480184516352) (K := []) (N := [9]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r9 (eqs s u)) (l5 (eqs s u)) (l6 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.2.2.1)))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 11 := dV h 11 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 37) (c := .gt) (a := 44) (b := 14) (x := 11) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 44 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 48 := dV h 48 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 41) (c := .gt) (a := 44) (b := 14) (x := 48) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 44 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 51 := dV h 51 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 44) (c := .gt) (a := 44) (b := 14) (x := 51) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 44 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 53 := dV h 53 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 46) (c := .gt) (a := 44) (b := 14) (x := 53) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 44 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 55 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 5 3 4 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 4 then 1 else s j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 5 3 4 Valid next := judged

#print axioms verdict
