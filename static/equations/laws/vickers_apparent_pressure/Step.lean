import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract vickers_apparent_pressure, SHA-256 40406e04b8f7075a30451dc0eedfa674771c857fd295336c4e380e92d709a2ca. `s j` are the states, `u k` the inputs:
(s 0) diagonal
(s 1) pressure
(s 2) invalid
(u 0) load
(u 1) diagonal_a
(u 2) diagonal_b
-/

/-- mean_diagonal -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 1) + (u 2)) / (2:ℝ))
/-- next.diagonal -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.pressure -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((4635919272833937/2500000000000000:ℝ) * (u 0)) / ((c0 s u) ^ 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((2:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (12:ℝ)) ∧ ((1/20000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/5000:ℝ)) ∧ ((1/20000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/5000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ)) ∧ (((16:ℝ) * (max (u 1) (u 2))) ≤ ((17:ℝ) * (min (u 1) (u 2))))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c1 s u), (c2 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 3, [
    .bin .add 4 5,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 6 8,
    .bin .sub 7 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 10 11 12 11,
    .bin .sub 12 13,
    .lit 0x4028000000000000 (12) 1,
    .bin .sub 3 15,
    .ite .gt 16 11 11 14,
    .lit 0x3f0a36e2eb1c432d (1) 20000,
    .bin .sub 18 4,
    .ite .gt 19 11 11 17,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 4 21,
    .ite .gt 22 11 11 20,
    .bin .sub 18 5,
    .ite .gt 24 11 11 23,
    .bin .sub 5 21,
    .ite .gt 26 11 11 25,
    .lit 0x4030000000000000 (16) 1,
    .bin .sub 4 5,
    .ite .gt 29 11 4 5,
    .bin .mul 28 30,
    .lit 0x4031000000000000 (17) 1,
    .ite .gt 29 11 5 4,
    .bin .mul 32 33,
    .bin .sub 31 34,
    .ite .gt 35 11 11 27,
    .una .abs 2,
    .una .abs 3,
    .bin .add 37 38,
    .una .abs 4,
    .bin .add 39 40,
    .una .abs 5,
    .bin .add 41 42,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 44 43,
    .ite .gt 45 11 12 11,
    .una .neg 2,
    .ite .gt 47 11 11 46,
    .ite .gt 2 11 11 48,
    .ite .gt 49 11 36 11,
    .ite .gt 50 11 9 0,
    .lit 0x3ffdab7d7997cb58 (4635919272833937) 2500000000000000,
    .bin .mul 3 52,
    .bin .mul 9 9,
    .una .rcp 54,
    .bin .mul 53 55,
    .ite .gt 50 11 56 1,
    .ite .gt 50 11 11 12,
    .lit 0x3f0a36e2eb1c432d (7378697629483821) 147573952589676412928,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232],
  [51, 57, 58], [⟨.ge, 2, 11⟩, ⟨.le, 2, 11⟩, ⟨.ge, 3, 7⟩, ⟨.le, 3, 15⟩, ⟨.ge, 4, 59⟩, ⟨.le, 4, 60⟩, ⟨.ge, 5, 59⟩, ⟨.le, 5, 60⟩]⟩

def B0 : List Node := [.bin .add 4 5, .lit 0x4000000000000000 (2) 1, .lit 0x3fe0000000000000 (1) 2, .bin .mul 6 8, .bin .sub 7 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 10 11 12 11, .bin .sub 12 13, .lit 0x4028000000000000 (12) 1, .bin .sub 3 15, .ite .gt 16 11 11 14, .lit 0x3f0a36e2eb1c432d (1) 20000, .bin .sub 18 4, .ite .gt 19 11 11 17, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 4 21, .ite .gt 22 11 11 20, .bin .sub 18 5, .ite .gt 24 11 11 23, .bin .sub 5 21, .ite .gt 26 11 11 25, .lit 0x4030000000000000 (16) 1, .bin .sub 4 5, .ite .gt 29 11 4 5]
def B1 : List Node := [.bin .mul 28 30, .lit 0x4031000000000000 (17) 1, .ite .gt 29 11 5 4, .bin .mul 32 33, .bin .sub 31 34, .ite .gt 35 11 11 27, .una .abs 2, .una .abs 3, .bin .add 37 38, .una .abs 4, .bin .add 39 40, .una .abs 5, .bin .add 41 42, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 44 43, .ite .gt 45 11 12 11, .una .neg 2, .ite .gt 47 11 11 46, .ite .gt 2 11 11 48, .ite .gt 49 11 36 11, .ite .gt 50 11 9 0, .lit 0x3ffdab7d7997cb58 (4635919272833937) 2500000000000000, .bin .mul 3 52, .bin .mul 9 9, .una .rcp 54]
def B2 : List Node := [.bin .mul 53 55, .ite .gt 50 11 56 1, .ite .gt 50 11 11 12, .lit 0x3f0a36e2eb1c432d (7378697629483821) 147573952589676412928, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232]
def T2 : List Node := B2
def T1 : List Node := B1 ++ T2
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
theorem k1 (E : Eqs s u f) : Rows f B1 31 ∧ Rows f T2 56 := rows_append B1 T2 31 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 56 := (k1 E).2
theorem S0 (E : Eqs s u f) : f 6 = f 4 + f 5 ∧ f 7 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 8 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 9 = f 6 * f 8 ∧ f 10 = f 7 - f 3 ∧ f 11 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = sel (f 11 < f 10) (f 12) (f 11) ∧ f 14 = f 12 - f 13 ∧ f 15 = (((12) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 16 = f 3 - f 15 ∧ f 17 = sel (f 11 < f 16) (f 11) (f 14) ∧ f 18 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 19 = f 18 - f 4 ∧ f 20 = sel (f 11 < f 19) (f 11) (f 17) ∧ f 21 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 22 = f 4 - f 21 ∧ f 23 = sel (f 11 < f 22) (f 11) (f 20) ∧ f 24 = f 18 - f 5 ∧ f 25 = sel (f 11 < f 24) (f 11) (f 23) ∧ f 26 = f 5 - f 21 ∧ f 27 = sel (f 11 < f 26) (f 11) (f 25) ∧ f 28 = (((16) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 29 = f 4 - f 5 ∧ f 30 = sel (f 11 < f 29) (f 4) (f 5) ∧ True := (k0 E).1
theorem r6 (E : Eqs s u f) : f 6 = f 4 + f 5 := (S0 E).1
theorem r7 (E : Eqs s u f) : f 7 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.1
theorem r8 (E : Eqs s u f) : f 8 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r9 (E : Eqs s u f) : f 9 = f 6 * f 8 := (S0 E).2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = f 7 - f 3 := (S0 E).2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = sel (f 11 < f 10) (f 12) (f 11) := (S0 E).2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = f 12 - f 13 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = (((12) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 3 - f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = sel (f 11 < f 16) (f 11) (f 14) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 18 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = sel (f 11 < f 19) (f 11) (f 17) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 4 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = sel (f 11 < f 22) (f 11) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 18 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = sel (f 11 < f 24) (f 11) (f 23) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 5 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 11 < f 26) (f 11) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (((16) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 4 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 11 < f 29) (f 4) (f 5) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 31 = f 28 * f 30 ∧ f 32 = (((17) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 33 = sel (f 11 < f 29) (f 5) (f 4) ∧ f 34 = f 32 * f 33 ∧ f 35 = f 31 - f 34 ∧ f 36 = sel (f 11 < f 35) (f 11) (f 27) ∧ f 37 = |f 2| ∧ f 38 = |f 3| ∧ f 39 = f 37 + f 38 ∧ f 40 = |f 4| ∧ f 41 = f 39 + f 40 ∧ f 42 = |f 5| ∧ f 43 = f 41 + f 42 ∧ f 44 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = f 44 - f 43 ∧ f 46 = sel (f 11 < f 45) (f 12) (f 11) ∧ f 47 = -f 2 ∧ f 48 = sel (f 11 < f 47) (f 11) (f 46) ∧ f 49 = sel (f 11 < f 2) (f 11) (f 48) ∧ f 50 = sel (f 11 < f 49) (f 36) (f 11) ∧ f 51 = sel (f 11 < f 50) (f 9) (f 0) ∧ f 52 = (((4635919272833937) : ℤ) : ℝ) / ((2500000000000000 : ℕ) : ℝ) ∧ f 53 = f 3 * f 52 ∧ f 54 = f 9 * f 9 ∧ f 55 = (f 54)⁻¹ ∧ True := (k1 E).1
theorem r31 (E : Eqs s u f) : f 31 = f 28 * f 30 := (S1 E).1
theorem r32 (E : Eqs s u f) : f 32 = (((17) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 11 < f 29) (f 5) (f 4) := (S1 E).2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 32 * f 33 := (S1 E).2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 31 - f 34 := (S1 E).2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 11 < f 35) (f 11) (f 27) := (S1 E).2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = |f 2| := (S1 E).2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = |f 3| := (S1 E).2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 37 + f 38 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = |f 4| := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 39 + f 40 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = |f 5| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 41 + f 42 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 44 - f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 11 < f 45) (f 12) (f 11) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 11 < f 47) (f 11) (f 46) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 11 < f 2) (f 11) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 11 < f 49) (f 36) (f 11) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 11 < f 50) (f 9) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((4635919272833937) : ℤ) : ℝ) / ((2500000000000000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 3 * f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 9 * f 9 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (f 54)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 56 = f 53 * f 55 ∧ f 57 = sel (f 11 < f 50) (f 56) (f 1) ∧ f 58 = sel (f 11 < f 50) (f 11) (f 12) ∧ f 59 = (((7378697629483821) : ℤ) : ℝ) / ((147573952589676412928 : ℕ) : ℝ) ∧ f 60 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ True := a2 E
theorem r56 (E : Eqs s u f) : f 56 = f 53 * f 55 := (S2 E).1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 11 < f 50) (f 56) (f 1) := (S2 E).2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 11 < f 50) (f 11) (f 12) := (S2 E).2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((7378697629483821) : ℤ) : ℝ) / ((147573952589676412928 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem n7 (E : Eqs s u f) : f 7 = (2:ℝ) := lit_of (r7 E) (by norm_num)
theorem n8 (E : Eqs s u f) : f 8 = (1/2:ℝ) := lit_of (r8 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (0:ℝ) := lit_of (r11 E) (by norm_num)
theorem n12 (E : Eqs s u f) : f 12 = (1:ℝ) := lit_of (r12 E) (by norm_num)
theorem n15 (E : Eqs s u f) : f 15 = (12:ℝ) := lit_of (r15 E) (by norm_num)
theorem n18 (E : Eqs s u f) : f 18 = (1/20000:ℝ) := lit_of (r18 E) (by norm_num)
theorem n21 (E : Eqs s u f) : f 21 = (1/5000:ℝ) := lit_of (r21 E) (by norm_num)
theorem n28 (E : Eqs s u f) : f 28 = (16:ℝ) := lit_of (r28 E) (by norm_num)
theorem n32 (E : Eqs s u f) : f 32 = (17:ℝ) := lit_of (r32 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r44 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (4635919272833937/2500000000000000:ℝ) := lit_of (r52 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (7378697629483821/147573952589676412928:ℝ) := lit_of (r59 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r60 E) (by norm_num)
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
def P25 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 24) ∧ P23 f
theorem b25 (E : Eqs s u f) : Says (f 25) (P25 f) := says_and_not (r25 E) Iff.rfl (n11 E) (b23 E)
def P27 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 26) ∧ P25 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_and_not (r27 E) Iff.rfl (n11 E) (b25 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 35) ∧ P27 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n11 E) (b27 E)
def P46 (f : ℕ → ℝ) : Prop := (f 11 < f 45)
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_if (r46 E) (n12 E) (n11 E) Iff.rfl
def P48 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n11 E) (b46 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 11 < f 2) ∧ P48 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n11 E) (b48 E)
def P50 (f : ℕ → ℝ) : Prop := P49 f ∧ P36 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and (r50 E) ((gt_zero (n11 E) rfl).trans (says_pos (b49 E))) (b36 E) (n11 E)
def P58 (f : ℕ → ℝ) : Prop := ¬P50 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_unless (r58 E) (n11 E) (n12 E) ((gt_zero (n11 E) rfl).trans (says_pos (b50 E)))
theorem g0 (E : Eqs s u f) : ¬(f 11 < f 10) ↔ ((2:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r10 E) (n7 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 11 < f 16) ↔ ((u 0) ≤ (12:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r16 E) (l3 E) (n15 E))))
theorem g2 (E : Eqs s u f) : ¬(f 11 < f 19) ↔ ((1/20000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r19 E) (n18 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 11 < f 22) ↔ ((u 1) ≤ (1/5000:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r22 E) (l4 E) (n21 E))))
theorem g4 (E : Eqs s u f) : ¬(f 11 < f 24) ↔ ((1/20000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r24 E) (n18 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 11 < f 26) ↔ ((u 2) ≤ (1/5000:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r26 E) (l5 E) (n21 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 11 < f 47) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff ((neg_of (r47 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 11 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
noncomputable def p29 (s u : ℕ → ℝ) : ℝ := ((u 1) - (u 2))
theorem t29 (E : Eqs s u f) : f 29 = (p29 s u) := (sub_of (r29 E) (l4 E) (l5 E))
theorem t30 (E : Eqs s u f) : f 30 = (max (u 1) (u 2)) := ((max_sel (r30 E) (n11 E) (t29 E) (l4 E) (l5 E)))
theorem t33 (E : Eqs s u f) : f 33 = (min (u 1) (u 2)) := ((min_sel (r33 E) (n11 E) (t29 E) (l5 E) (l4 E)))
theorem g8 (E : Eqs s u f) : ¬(f 11 < f 35) ↔ (((16:ℝ) * (max (u 1) (u 2))) ≤ ((17:ℝ) * (min (u 1) (u 2)))) := ((not_congr (gt_zero (n11 E) rfl)).trans (le_iff (sub_of (r35 E) (mul_of (r31 E) (n28 E) (t30 E)) (mul_of (r34 E) (n32 E) (t33 E)))))
theorem m37 (E : Eqs s u f) (h : Valid s u) : f 37 ≤ (0:ℝ) := abs_le_of (r37 E) (l2 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m38 (E : Eqs s u f) (h : Valid s u) : f 38 ≤ (12:ℝ) := abs_le_of (r38 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m39 (E : Eqs s u f) (h : Valid s u) : f 39 ≤ (12:ℝ) := add_bound (r39 E) (m37 E h) (m38 E h) (by norm_num)
theorem m40 (E : Eqs s u f) (h : Valid s u) : f 40 ≤ (1/5000:ℝ) := abs_le_of (r40 E) (l4 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m41 (E : Eqs s u f) (h : Valid s u) : f 41 ≤ (60001/5000:ℝ) := add_bound (r41 E) (m39 E h) (m40 E h) (by norm_num)
theorem m42 (E : Eqs s u f) (h : Valid s u) : f 42 ≤ (1/5000:ℝ) := abs_le_of (r42 E) (l5 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m43 (E : Eqs s u f) (h : Valid s u) : f 43 ≤ (30001/2500:ℝ) := add_bound (r43 E) (m41 E h) (m42 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P50 f) : Valid s u := by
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
  exact (And.intro (And.intro ((g0 E).1 q17) (And.intro ((g1 E).1 q16) (And.intro ((g2 E).1 q14) (And.intro ((g3 E).1 q12) (And.intro ((g4 E).1 q10) ((g5 E).1 q8)))))) (And.intro ((g6 E).1 q4) (And.intro ((g7 E).1 q2) ((g8 E).1 q6))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P50 f := by
  have v17 : P17 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v20 : P20 f := And.intro ((g2 E).2 h.1.2.2.1) v17
  have v23 : P23 f := And.intro ((g3 E).2 h.1.2.2.2.1) v20
  have v25 : P25 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v23
  have v27 : P27 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v25
  have v36 : P36 f := And.intro ((g8 E).2 h.2.2.2) v27
  have v48 : P48 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n11 E) rfl).2 (fits (r45 E) (n44 E) (m43 E h) (by norm_num)))
  have v49 : P49 f := And.intro ((g7 E).2 h.2.2.1) v48
  have v50 : P50 f := And.intro v49 v36
  exact v50
theorem valid (E : Eqs s u f) : f 11 < f 50 ↔ Valid s u :=
  ((gt_zero (n11 E) rfl).trans (says_pos (b50 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : ((x0 + x1) * (1/2:ℝ)) = ((x0 + x1) / (2:ℝ)) := by field_identity
theorem t9 (E : Eqs s u f) : f 9 = (c0 s u) := ((mul_of (r9 E) (add_of (r6 E) (l4 E) (l5 E)) (n8 E)).trans (e2 (u 1) (u 2)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 51 = (c1 s u) := (pick_yes (r51 E) (valid E) h).trans (t9 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 51 = (s 0) := (pick_no (r51 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 : ℝ) : ((x0 * (4635919272833937/2500000000000000:ℝ)) * ((x1 * x1)⁻¹)) = (((4635919272833937/2500000000000000:ℝ) * x0) / (x1 ^ 2)) := by field_identity
theorem t56 (E : Eqs s u f) : f 56 = (c2 s u) := ((mul_of (r56 E) (mul_of (r53 E) (l3 E) (n52 E)) (rcp_of (r55 E) (mul_of (r54 E) (t9 E) (t9 E)))).trans (e3 (u 0) (c0 s u)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 57 = (c2 s u) := (pick_yes (r57 E) (valid E) h).trans (t56 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 57 = (s 1) := (pick_no (r57 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 58 = (0:ℝ) := (pick_yes (r58 E) (valid E) h).trans (n11 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 58 = (1:ℝ) := (pick_no (r58 E) (valid E) h).trans (n12 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 2053641430080946112 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 139611588448486208 k = true → prog.defR s u k := closed_sound (C := 139611588448486208) (K := []) (N := [54]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r54 (eqs s u)) (t9 (eqs s u)) (t9 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) h.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) h.1.2.2.2.2.1)) (by norm_num : (0:ℝ) < (2:ℝ)))) (show (0:ℝ) < (c0 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) h.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) h.1.2.2.2.2.1)) (by norm_num : (0:ℝ) < (2:ℝ))))))) trivial) trivial
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := (dU s u 51 (by decide +kernel) (by decide +kernel))
theorem V1 (h : Valid s u) : prog.defR s u 56 := dV h 56 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 51) (c := .gt) (a := 50) (b := 11) (x := 56) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 50 (by decide +kernel) (by decide +kernel)) (dU s u 11 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 58 (by decide +kernel) (by decide +kernel))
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
