import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract physical_pendulum_small_angle, SHA-256 6623223539fae31f97cc0db628c6e0162bf0c140858508d54cb7fc232b4acbc4. `s j` are the states, `u k` the inputs:
(s 0) omega
(s 1) torque
(s 2) alpha
(s 3) invalid
(u 0) mass
(u 1) gravity
(u 2) offset
(u 3) pivot_inertia
(u 4) angle
-/

/-- next.omega -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (Real.sqrt ((((u 0) * (u 1)) * (u 2)) / (u 3)))
/-- next.torque -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((((-(u 0)) * (u 1)) * (u 2)) * (u 4))
/-- next.alpha -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((((-(u 0)) * (u 1)) * (u 2)) * (u 4)) / (u 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (3:ℝ)) ∧ ((8:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (10:ℝ)) ∧ ((1/4:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (3/4:ℝ)) ∧ ((1/2:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (9/4:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((-1/20:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/20:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (0:ℝ)) ∧ (((u 0) * ((u 2) ^ 2)) ≤ (u 3))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (c2 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨4, 5, [
    .bin .mul 4 5,
    .bin .mul 6 9,
    .una .rcp 7,
    .bin .mul 10 11,
    .una .sqrt 12,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 14 4,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 15 16 14 16,
    .bin .sub 14 17,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 4 19,
    .ite .gt 20 16 16 18,
    .lit 0x4020000000000000 (8) 1,
    .bin .sub 22 5,
    .ite .gt 23 16 16 21,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 5 25,
    .ite .gt 26 16 16 24,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 28 6,
    .ite .gt 29 16 16 27,
    .lit 0x3fe8000000000000 (3) 4,
    .bin .sub 6 31,
    .ite .gt 32 16 16 30,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 34 7,
    .ite .gt 35 16 16 33,
    .lit 0x4002000000000000 (9) 4,
    .bin .sub 7 37,
    .ite .gt 38 16 16 36,
    .lit 0x3fa999999999999a (1) 20,
    .lit 0xbfa999999999999a (-1) 20,
    .bin .sub 41 8,
    .ite .gt 42 16 16 39,
    .bin .sub 8 40,
    .ite .gt 44 16 16 43,
    .bin .mul 6 6,
    .bin .mul 4 46,
    .bin .sub 47 7,
    .ite .gt 48 16 16 45,
    .una .abs 3,
    .una .abs 4,
    .bin .add 50 51,
    .una .abs 5,
    .bin .add 52 53,
    .una .abs 6,
    .bin .add 54 55,
    .una .abs 7,
    .bin .add 56 57,
    .una .abs 8,
    .bin .add 58 59,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 61 60,
    .ite .gt 62 16 14 16,
    .una .neg 3,
    .ite .gt 64 16 16 63,
    .ite .gt 3 16 16 65,
    .ite .gt 66 16 49 16,
    .ite .gt 67 16 13 0,
    .una .neg 4,
    .bin .mul 5 69,
    .bin .mul 6 70,
    .bin .mul 8 71,
    .ite .gt 67 16 72 1,
    .bin .mul 11 72,
    .ite .gt 67 16 74 2,
    .ite .gt 67 16 16 14,
    .lit 0xbfa999999999999a (-3602879701896397) 72057594037927936,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936],
  [68, 73, 75, 76], [⟨.ge, 3, 16⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 14⟩, ⟨.le, 4, 19⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 25⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 31⟩, ⟨.ge, 7, 34⟩, ⟨.le, 7, 37⟩, ⟨.ge, 8, 77⟩, ⟨.le, 8, 78⟩]⟩

def B0 : List Node := [.bin .mul 4 5, .bin .mul 6 9, .una .rcp 7, .bin .mul 10 11, .una .sqrt 12, .lit 0x3ff0000000000000 (1) 1, .bin .sub 14 4, .lit 0x0000000000000000 (0) 1, .ite .gt 15 16 14 16, .bin .sub 14 17, .lit 0x4008000000000000 (3) 1, .bin .sub 4 19, .ite .gt 20 16 16 18, .lit 0x4020000000000000 (8) 1, .bin .sub 22 5, .ite .gt 23 16 16 21, .lit 0x4024000000000000 (10) 1, .bin .sub 5 25, .ite .gt 26 16 16 24, .lit 0x3fd0000000000000 (1) 4, .bin .sub 28 6, .ite .gt 29 16 16 27, .lit 0x3fe8000000000000 (3) 4, .bin .sub 6 31, .ite .gt 32 16 16 30]
def B1 : List Node := [.lit 0x3fe0000000000000 (1) 2, .bin .sub 34 7, .ite .gt 35 16 16 33, .lit 0x4002000000000000 (9) 4, .bin .sub 7 37, .ite .gt 38 16 16 36, .lit 0x3fa999999999999a (1) 20, .lit 0xbfa999999999999a (-1) 20, .bin .sub 41 8, .ite .gt 42 16 16 39, .bin .sub 8 40, .ite .gt 44 16 16 43, .bin .mul 6 6, .bin .mul 4 46, .bin .sub 47 7, .ite .gt 48 16 16 45, .una .abs 3, .una .abs 4, .bin .add 50 51, .una .abs 5, .bin .add 52 53, .una .abs 6, .bin .add 54 55, .una .abs 7, .bin .add 56 57]
def B2 : List Node := [.una .abs 8, .bin .add 58 59, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 61 60, .ite .gt 62 16 14 16, .una .neg 3, .ite .gt 64 16 16 63, .ite .gt 3 16 16 65, .ite .gt 66 16 49 16, .ite .gt 67 16 13 0, .una .neg 4, .bin .mul 5 69, .bin .mul 6 70, .bin .mul 8 71, .ite .gt 67 16 72 1, .bin .mul 11 72, .ite .gt 67 16 74 2, .ite .gt 67 16 16 14, .lit 0xbfa999999999999a (-3602879701896397) 72057594037927936, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936]
def T2 : List Node := B2
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 4, f k = s k
  input : ∀ k < 5, f (4 + k) = u k
  rows : Rows f T0 9
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 9 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 9 ∧ Rows f T1 34 := rows_append B0 T1 9 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 34 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 34 ∧ Rows f T2 59 := rows_append B1 T2 34 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 59 := (k1 E).2
theorem S0 (E : Eqs s u f) : f 9 = f 4 * f 5 ∧ f 10 = f 6 * f 9 ∧ f 11 = (f 7)⁻¹ ∧ f 12 = f 10 * f 11 ∧ f 13 = √(f 12) ∧ f 14 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = f 14 - f 4 ∧ f 16 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 17 = sel (f 16 < f 15) (f 14) (f 16) ∧ f 18 = f 14 - f 17 ∧ f 19 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = f 4 - f 19 ∧ f 21 = sel (f 16 < f 20) (f 16) (f 18) ∧ f 22 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = f 22 - f 5 ∧ f 24 = sel (f 16 < f 23) (f 16) (f 21) ∧ f 25 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = f 5 - f 25 ∧ f 27 = sel (f 16 < f 26) (f 16) (f 24) ∧ f 28 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 29 = f 28 - f 6 ∧ f 30 = sel (f 16 < f 29) (f 16) (f 27) ∧ f 31 = (((3) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 32 = f 6 - f 31 ∧ f 33 = sel (f 16 < f 32) (f 16) (f 30) ∧ True := (k0 E).1
theorem r9 (E : Eqs s u f) : f 9 = f 4 * f 5 := (S0 E).1
theorem r10 (E : Eqs s u f) : f 10 = f 6 * f 9 := (S0 E).2.1
theorem r11 (E : Eqs s u f) : f 11 = (f 7)⁻¹ := (S0 E).2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 10 * f 11 := (S0 E).2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = √(f 12) := (S0 E).2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 14 - f 4 := (S0 E).2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = sel (f 16 < f 15) (f 14) (f 16) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 14 - f 17 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 4 - f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 16 < f 20) (f 16) (f 18) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 22 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 16 < f 23) (f 16) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 5 - f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 16 < f 26) (f 16) (f 24) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 28 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 16 < f 29) (f 16) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (((3) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 6 - f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 16 < f 32) (f 16) (f 30) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 34 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 35 = f 34 - f 7 ∧ f 36 = sel (f 16 < f 35) (f 16) (f 33) ∧ f 37 = (((9) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 38 = f 7 - f 37 ∧ f 39 = sel (f 16 < f 38) (f 16) (f 36) ∧ f 40 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 41 = (((-1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 42 = f 41 - f 8 ∧ f 43 = sel (f 16 < f 42) (f 16) (f 39) ∧ f 44 = f 8 - f 40 ∧ f 45 = sel (f 16 < f 44) (f 16) (f 43) ∧ f 46 = f 6 * f 6 ∧ f 47 = f 4 * f 46 ∧ f 48 = f 47 - f 7 ∧ f 49 = sel (f 16 < f 48) (f 16) (f 45) ∧ f 50 = |f 3| ∧ f 51 = |f 4| ∧ f 52 = f 50 + f 51 ∧ f 53 = |f 5| ∧ f 54 = f 52 + f 53 ∧ f 55 = |f 6| ∧ f 56 = f 54 + f 55 ∧ f 57 = |f 7| ∧ f 58 = f 56 + f 57 ∧ True := (k1 E).1
theorem r34 (E : Eqs s u f) : f 34 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).1
theorem r35 (E : Eqs s u f) : f 35 = f 34 - f 7 := (S1 E).2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 16 < f 35) (f 16) (f 33) := (S1 E).2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((9) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S1 E).2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 7 - f 37 := (S1 E).2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 16 < f 38) (f 16) (f 36) := (S1 E).2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (((-1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 41 - f 8 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 16 < f 42) (f 16) (f 39) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 8 - f 40 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 16 < f 44) (f 16) (f 43) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 6 * f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 4 * f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 47 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 16 < f 48) (f 16) (f 45) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = |f 3| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = |f 4| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 50 + f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = |f 5| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 52 + f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = |f 6| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 54 + f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = |f 7| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 56 + f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 59 = |f 8| ∧ f 60 = f 58 + f 59 ∧ f 61 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 62 = f 61 - f 60 ∧ f 63 = sel (f 16 < f 62) (f 14) (f 16) ∧ f 64 = -f 3 ∧ f 65 = sel (f 16 < f 64) (f 16) (f 63) ∧ f 66 = sel (f 16 < f 3) (f 16) (f 65) ∧ f 67 = sel (f 16 < f 66) (f 49) (f 16) ∧ f 68 = sel (f 16 < f 67) (f 13) (f 0) ∧ f 69 = -f 4 ∧ f 70 = f 5 * f 69 ∧ f 71 = f 6 * f 70 ∧ f 72 = f 8 * f 71 ∧ f 73 = sel (f 16 < f 67) (f 72) (f 1) ∧ f 74 = f 11 * f 72 ∧ f 75 = sel (f 16 < f 67) (f 74) (f 2) ∧ f 76 = sel (f 16 < f 67) (f 16) (f 14) ∧ f 77 = (((-3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 78 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ True := a2 E
theorem r59 (E : Eqs s u f) : f 59 = |f 8| := (S2 E).1
theorem r60 (E : Eqs s u f) : f 60 = f 58 + f 59 := (S2 E).2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 61 - f 60 := (S2 E).2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 16 < f 62) (f 14) (f 16) := (S2 E).2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = -f 3 := (S2 E).2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 16 < f 64) (f 16) (f 63) := (S2 E).2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 16 < f 3) (f 16) (f 65) := (S2 E).2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 16 < f 66) (f 49) (f 16) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 16 < f 67) (f 13) (f 0) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = -f 4 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 5 * f 69 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 6 * f 70 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 8 * f 71 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 16 < f 67) (f 72) (f 1) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 11 * f 72 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 16 < f 67) (f 74) (f 2) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 16 < f 67) (f 16) (f 14) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = (((-3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 0) := E.input 0 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 1) := E.input 1 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 2) := E.input 2 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 3) := E.input 3 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 4) := E.input 4 (by decide)
theorem n14 (E : Eqs s u f) : f 14 = (1:ℝ) := lit_of (r14 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (0:ℝ) := lit_of (r16 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (3:ℝ) := lit_of (r19 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (8:ℝ) := lit_of (r22 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (10:ℝ) := lit_of (r25 E) (by norm_num)
theorem n28 (E : Eqs s u f) : f 28 = (1/4:ℝ) := lit_of (r28 E) (by norm_num)
theorem n31 (E : Eqs s u f) : f 31 = (3/4:ℝ) := lit_of (r31 E) (by norm_num)
theorem n34 (E : Eqs s u f) : f 34 = (1/2:ℝ) := lit_of (r34 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (9/4:ℝ) := lit_of (r37 E) (by norm_num)
theorem n40 (E : Eqs s u f) : f 40 = (1/20:ℝ) := lit_of (r40 E) (by norm_num)
theorem n41 (E : Eqs s u f) : f 41 = (-1/20:ℝ) := lit_of (r41 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r61 E) (by norm_num)
theorem n77 (E : Eqs s u f) : f 77 = (-3602879701896397/72057594037927936:ℝ) := lit_of (r77 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (3602879701896397/72057594037927936:ℝ) := lit_of (r78 E) (by norm_num)
def P17 (f : ℕ → ℝ) : Prop := (f 16 < f 15)
theorem b17 (E : Eqs s u f) : Says (f 17) (P17 f) := says_if (r17 E) (n14 E) (n16 E) Iff.rfl
def P18 (f : ℕ → ℝ) : Prop := ¬P17 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_not (r18 E) (n14 E) (b17 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 20) ∧ P18 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n16 E) (b18 E)
def P24 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 23) ∧ P21 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_and_not (r24 E) Iff.rfl (n16 E) (b21 E)
def P27 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 26) ∧ P24 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_and_not (r27 E) Iff.rfl (n16 E) (b24 E)
def P30 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 29) ∧ P27 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and_not (r30 E) Iff.rfl (n16 E) (b27 E)
def P33 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 32) ∧ P30 f
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_and_not (r33 E) Iff.rfl (n16 E) (b30 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 35) ∧ P33 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n16 E) (b33 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 38) ∧ P36 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n16 E) (b36 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 42) ∧ P39 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n16 E) (b39 E)
def P45 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 44) ∧ P43 f
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_and_not (r45 E) Iff.rfl (n16 E) (b43 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 48) ∧ P45 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n16 E) (b45 E)
def P63 (f : ℕ → ℝ) : Prop := (f 16 < f 62)
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_if (r63 E) (n14 E) (n16 E) Iff.rfl
def P65 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 64) ∧ P63 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n16 E) (b63 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 3) ∧ P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n16 E) (b65 E)
def P67 (f : ℕ → ℝ) : Prop := P66 f ∧ P49 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and (r67 E) ((gt_zero (n16 E) rfl).trans (says_pos (b66 E))) (b49 E) (n16 E)
def P76 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_unless (r76 E) (n16 E) (n14 E) ((gt_zero (n16 E) rfl).trans (says_pos (b67 E)))
theorem g0 (E : Eqs s u f) : ¬(f 16 < f 15) ↔ ((1:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r15 E) (n14 E) (l4 E))))
theorem g1 (E : Eqs s u f) : ¬(f 16 < f 20) ↔ ((u 0) ≤ (3:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r20 E) (l4 E) (n19 E))))
theorem g2 (E : Eqs s u f) : ¬(f 16 < f 23) ↔ ((8:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r23 E) (n22 E) (l5 E))))
theorem g3 (E : Eqs s u f) : ¬(f 16 < f 26) ↔ ((u 1) ≤ (10:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r26 E) (l5 E) (n25 E))))
theorem g4 (E : Eqs s u f) : ¬(f 16 < f 29) ↔ ((1/4:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r29 E) (n28 E) (l6 E))))
theorem g5 (E : Eqs s u f) : ¬(f 16 < f 32) ↔ ((u 2) ≤ (3/4:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r32 E) (l6 E) (n31 E))))
theorem g6 (E : Eqs s u f) : ¬(f 16 < f 35) ↔ ((1/2:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r35 E) (n34 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 16 < f 38) ↔ ((u 3) ≤ (9/4:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r38 E) (l7 E) (n37 E))))
theorem g8 (E : Eqs s u f) : ¬(f 16 < f 42) ↔ ((-1/20:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r42 E) (n41 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 16 < f 44) ↔ ((u 4) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r44 E) (l8 E) (n40 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g10 (E : Eqs s u f) : ¬(f 16 < f 64) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff ((neg_of (r64 E) (l3 E)).trans (e0 (s 3)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g11 (E : Eqs s u f) : ¬(f 16 < f 3) ↔ ((s 3) ≤ (0:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff ((l3 E).trans (e1 (s 3)))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * (x1 * x1)) - x2) = ((x0 * (x1 ^ 2)) - x2) := by field_identity
theorem g12 (E : Eqs s u f) : ¬(f 16 < f 48) ↔ (((u 0) * ((u 2) ^ 2)) ≤ (u 3)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff ((sub_of (r48 E) (mul_of (r47 E) (l4 E) (mul_of (r46 E) (l6 E) (l6 E))) (l7 E)).trans (e2 (u 0) (u 2) (u 3)))))
theorem m50 (E : Eqs s u f) (h : Valid s u) : f 50 ≤ (0:ℝ) := abs_le_of (r50 E) (l3 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m51 (E : Eqs s u f) (h : Valid s u) : f 51 ≤ (3:ℝ) := abs_le_of (r51 E) (l4 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m52 (E : Eqs s u f) (h : Valid s u) : f 52 ≤ (3:ℝ) := add_bound (r52 E) (m50 E h) (m51 E h) (by norm_num)
theorem m53 (E : Eqs s u f) (h : Valid s u) : f 53 ≤ (10:ℝ) := abs_le_of (r53 E) (l5 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m54 (E : Eqs s u f) (h : Valid s u) : f 54 ≤ (13:ℝ) := add_bound (r54 E) (m52 E h) (m53 E h) (by norm_num)
theorem m55 (E : Eqs s u f) (h : Valid s u) : f 55 ≤ (3/4:ℝ) := abs_le_of (r55 E) (l6 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m56 (E : Eqs s u f) (h : Valid s u) : f 56 ≤ (55/4:ℝ) := add_bound (r56 E) (m54 E h) (m55 E h) (by norm_num)
theorem m57 (E : Eqs s u f) (h : Valid s u) : f 57 ≤ (9/4:ℝ) := abs_le_of (r57 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m58 (E : Eqs s u f) (h : Valid s u) : f 58 ≤ (16:ℝ) := add_bound (r58 E) (m56 E h) (m57 E h) (by norm_num)
theorem m59 (E : Eqs s u f) (h : Valid s u) : f 59 ≤ (1/20:ℝ) := abs_le_of (r59 E) (l8 E) h.1.2.1 h.1.2.2 (by norm_num) (by norm_num)
theorem m60 (E : Eqs s u f) (h : Valid s u) : f 60 ≤ (321/20:ℝ) := add_bound (r60 E) (m58 E h) (m59 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P67 f) : Valid s u := by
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
  have q20 := q19.1
  have q21 := q19.2
  have q22 := q21.1
  have q23 := q21.2
  have q24 := q23.1
  have q25 := q23.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q25) (And.intro ((g1 E).1 q24) (And.intro ((g2 E).1 q22) (And.intro ((g3 E).1 q20) (And.intro ((g4 E).1 q18) (And.intro ((g5 E).1 q16) (And.intro ((g6 E).1 q14) ((g7 E).1 q12)))))))) (And.intro ((g8 E).1 q10) ((g9 E).1 q8))) (And.intro ((g10 E).1 q4) (And.intro ((g11 E).1 q2) ((g12 E).1 q6))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P67 f := by
  have v21 : P21 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v24 : P24 f := And.intro ((g2 E).2 h.1.1.2.2.1) v21
  have v27 : P27 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v24
  have v30 : P30 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v27
  have v33 : P33 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v30
  have v36 : P36 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v33
  have v39 : P39 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v36
  have v43 : P43 f := And.intro ((g8 E).2 h.1.2.1) v39
  have v45 : P45 f := And.intro ((g9 E).2 h.1.2.2) v43
  have v49 : P49 f := And.intro ((g12 E).2 h.2.2.2) v45
  have v65 : P65 f := And.intro ((g10 E).2 h.2.1) ((gt_zero (n16 E) rfl).2 (fits (r62 E) (n61 E) (m60 E h) (by norm_num)))
  have v66 : P66 f := And.intro ((g11 E).2 h.2.2.1) v65
  have v67 : P67 f := And.intro v66 v49
  exact v67
theorem valid (E : Eqs s u f) : f 16 < f 67 ↔ Valid s u :=
  ((gt_zero (n16 E) rfl).trans (says_pos (b67 E))).trans ⟨back E, forth E⟩
noncomputable def p11 (s u : ℕ → ℝ) : ℝ := ((u 3)⁻¹)
theorem t11 (E : Eqs s u f) : f 11 = (p11 s u) := (rcp_of (r11 E) (l7 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 * x2)) * (x3⁻¹)) = (((x1 * x2) * x0) / x3) := by field_identity
theorem t13 (E : Eqs s u f) : f 13 = (c0 s u) := (sqrt_of (r13 E) ((mul_of (r12 E) (mul_of (r10 E) (l6 E) (mul_of (r9 E) (l4 E) (l5 E))) (t11 E)).trans (e3 (u 2) (u 0) (u 1) (u 3))))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 68 = (c0 s u) := (pick_yes (r68 E) (valid E) h).trans (t13 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 68 = (s 0) := (pick_no (r68 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 3 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 x2 x3 : ℝ) : (x0 * (x1 * (x2 * (-x3)))) = ((((-x3) * x2) * x1) * x0) := by field_identity
theorem t72 (E : Eqs s u f) : f 72 = (c1 s u) := ((mul_of (r72 E) (l8 E) (mul_of (r71 E) (l6 E) (mul_of (r70 E) (l5 E) (neg_of (r69 E) (l4 E))))).trans (e4 (u 4) (u 2) (u 1) (u 0)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 73 = (c1 s u) := (pick_yes (r73 E) (valid E) h).trans (t72 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 73 = (s 1) := (pick_no (r73 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 3 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : ((x0⁻¹) * ((((-x1) * x2) * x3) * x4)) = (((((-x1) * x2) * x3) * x4) / x0) := by field_identity
theorem t74 (E : Eqs s u f) : f 74 = (c2 s u) := ((mul_of (r74 E) (t11 E) (t72 E)).trans (e5 (u 3) (u 0) (u 1) (u 2) (u 4)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 75 = (c2 s u) := (pick_yes (r75 E) (valid E) h).trans (t74 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 75 = (s 2) := (pick_no (r75 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 3 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 76 = (0:ℝ) := (pick_yes (r76 E) (valid E) h).trans (n16 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 76 = (1:ℝ) := (pick_no (r76 E) (valid E) h).trans (n14 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 3 then 1 else s 3 := (w3 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 547499364107699491948032 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 27743903086859165646336 k = true → prog.defR s u k := closed_sound (C := 27743903086859165646336) (K := []) (N := [7]) (R := [12]) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.1.2.2.2.2.2.2.1))) trivial) (And.intro (nn_of (mul_of (r12 (eqs s u)) (mul_of (r10 (eqs s u)) (l6 (eqs s u)) (mul_of (r9 (eqs s u)) (l4 (eqs s u)) (l5 (eqs s u)))) (t11 (eqs s u))) (le_of_lt (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) h.1.1.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (8:ℝ)) h.1.1.2.2.1))) (show (0:ℝ) < (p11 s u) from (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.1.2.2.2.2.2.2.1)))))) trivial)
theorem V0 (h : Valid s u) : prog.defR s u 13 := dV h 13 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 59) (c := .gt) (a := 67) (b := 16) (x := 13) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 67 (by decide +kernel) (by decide +kernel)) (dU s u 16 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 73 (by decide +kernel) (by decide +kernel))
theorem V2 (h : Valid s u) : prog.defR s u 74 := dV h 74 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 66) (c := .gt) (a := 67) (b := 16) (x := 74) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 67 (by decide +kernel) (by decide +kernel)) (dU s u 16 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 76 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 4 5 3 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 3 then 1 else s j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 4 5 3 Valid next := judged

#print axioms verdict
