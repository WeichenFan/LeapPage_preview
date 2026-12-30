import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract pulse_recovery_strain, SHA-256 cebaf7e6979ab352c5aa86c0ce8dade7f97d6d96303f28c2de352196897c8c6e. `s j` are the states, `u k` the inputs:
(s 0) retardation
(s 1) after_release
(s 2) remaining
(s 3) invalid
(u 0) kelvin_modulus
(u 1) viscosity
(u 2) pulse_stress
(u 3) hold_time
(u 4) elapsed
-/

/-- tau -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) / (u 0))
/-- half_tangent -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (Real.tanh ((u 3) / ((2:ℝ) * (c0 s u))))
/-- loaded -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 2) / (u 0)) * (((2:ℝ) * (c1 s u)) / ((1:ℝ) + (c1 s u))))
/-- next.retardation -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.after_release -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.remaining -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((c2 s u) * ((((((((((1:ℝ) + (Real.tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u))))) / ((1:ℝ) - (Real.tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u)))))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (4000000:ℝ)) ∧ ((1000000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (4000000:ℝ)) ∧ ((-10000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (10000:ℝ)) ∧ ((1/40:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (2:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (2:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c3 s u), (c4 s u), (c5 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨4, 5, [
    .una .rcp 4,
    .bin .mul 5 9,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .una .neg 8,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 14 4,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 15 16 12 16,
    .bin .sub 12 17,
    .lit 0x414e848000000000 (4000000) 1,
    .bin .sub 4 19,
    .ite .gt 20 16 16 18,
    .bin .sub 14 5,
    .ite .gt 22 16 16 21,
    .bin .sub 5 19,
    .ite .gt 24 16 16 23,
    .lit 0x40c3880000000000 (10000) 1,
    .lit 0xc0c3880000000000 (-10000) 1,
    .bin .sub 27 6,
    .ite .gt 28 16 16 25,
    .bin .sub 6 26,
    .ite .gt 30 16 16 29,
    .lit 0x3f9999999999999a (1) 40,
    .bin .sub 32 7,
    .ite .gt 33 16 16 31,
    .bin .sub 7 11,
    .ite .gt 35 16 16 34,
    .ite .gt 13 16 16 36,
    .bin .sub 8 11,
    .ite .gt 38 16 16 37,
    .una .abs 3,
    .una .abs 4,
    .bin .add 40 41,
    .una .abs 5,
    .bin .add 42 43,
    .una .abs 6,
    .bin .add 44 45,
    .una .abs 7,
    .bin .add 46 47,
    .una .abs 8,
    .bin .add 48 49,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 51 50,
    .ite .gt 52 16 12 16,
    .una .neg 3,
    .ite .gt 54 16 16 53,
    .ite .gt 3 16 16 55,
    .ite .gt 56 16 39 16,
    .ite .gt 57 16 10 0,
    .bin .mul 6 9,
    .bin .mul 10 11,
    .una .rcp 60,
    .bin .mul 7 61,
    .una .tanh 62,
    .bin .mul 11 63,
    .bin .add 12 63,
    .una .rcp 65,
    .bin .mul 64 66,
    .bin .mul 59 67,
    .ite .gt 57 16 68 1,
    .lit 0x3f70000000000000 (1) 256,
    .una .rcp 10,
    .bin .mul 13 71,
    .bin .mul 70 72,
    .una .tanh 73,
    .bin .add 12 74,
    .bin .sub 12 74,
    .una .rcp 76,
    .bin .mul 75 77,
    .bin .mul 78 78,
    .bin .mul 79 79,
    .bin .mul 80 80,
    .bin .mul 81 81,
    .bin .mul 82 82,
    .bin .mul 83 83,
    .bin .mul 84 84,
    .bin .mul 68 85,
    .ite .gt 57 16 86 2,
    .ite .gt 57 16 16 12,
    .lit 0x3f9999999999999a (3602879701896397) 144115188075855872],
  [58, 69, 87, 88], [⟨.ge, 3, 16⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 14⟩, ⟨.le, 4, 19⟩, ⟨.ge, 5, 14⟩, ⟨.le, 5, 19⟩, ⟨.ge, 6, 27⟩, ⟨.le, 6, 26⟩, ⟨.ge, 7, 89⟩, ⟨.le, 7, 11⟩, ⟨.ge, 8, 16⟩, ⟨.le, 8, 11⟩]⟩

def B0 : List Node := [.una .rcp 4, .bin .mul 5 9, .lit 0x4000000000000000 (2) 1, .lit 0x3ff0000000000000 (1) 1, .una .neg 8, .lit 0x412e848000000000 (1000000) 1, .bin .sub 14 4, .lit 0x0000000000000000 (0) 1, .ite .gt 15 16 12 16, .bin .sub 12 17, .lit 0x414e848000000000 (4000000) 1, .bin .sub 4 19, .ite .gt 20 16 16 18, .bin .sub 14 5, .ite .gt 22 16 16 21, .bin .sub 5 19, .ite .gt 24 16 16 23, .lit 0x40c3880000000000 (10000) 1, .lit 0xc0c3880000000000 (-10000) 1, .bin .sub 27 6, .ite .gt 28 16 16 25, .bin .sub 6 26, .ite .gt 30 16 16 29, .lit 0x3f9999999999999a (1) 40, .bin .sub 32 7]
def B1 : List Node := [.ite .gt 33 16 16 31, .bin .sub 7 11, .ite .gt 35 16 16 34, .ite .gt 13 16 16 36, .bin .sub 8 11, .ite .gt 38 16 16 37, .una .abs 3, .una .abs 4, .bin .add 40 41, .una .abs 5, .bin .add 42 43, .una .abs 6, .bin .add 44 45, .una .abs 7, .bin .add 46 47, .una .abs 8, .bin .add 48 49, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 51 50, .ite .gt 52 16 12 16, .una .neg 3, .ite .gt 54 16 16 53, .ite .gt 3 16 16 55, .ite .gt 56 16 39 16, .ite .gt 57 16 10 0]
def B2 : List Node := [.bin .mul 6 9, .bin .mul 10 11, .una .rcp 60, .bin .mul 7 61, .una .tanh 62, .bin .mul 11 63, .bin .add 12 63, .una .rcp 65, .bin .mul 64 66, .bin .mul 59 67, .ite .gt 57 16 68 1, .lit 0x3f70000000000000 (1) 256, .una .rcp 10, .bin .mul 13 71, .bin .mul 70 72, .una .tanh 73, .bin .add 12 74, .bin .sub 12 74, .una .rcp 76, .bin .mul 75 77, .bin .mul 78 78, .bin .mul 79 79, .bin .mul 80 80, .bin .mul 81 81, .bin .mul 82 82]
def B3 : List Node := [.bin .mul 83 83, .bin .mul 84 84, .bin .mul 68 85, .ite .gt 57 16 86 2, .ite .gt 57 16 16 12, .lit 0x3f9999999999999a (3602879701896397) 144115188075855872]
def T3 : List Node := B3
def T2 : List Node := B2 ++ T3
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
theorem k2 (E : Eqs s u f) : Rows f B2 59 ∧ Rows f T3 84 := rows_append B2 T3 59 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 84 := (k2 E).2
theorem S0 (E : Eqs s u f) : f 9 = (f 4)⁻¹ ∧ f 10 = f 5 * f 9 ∧ f 11 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = -f 8 ∧ f 14 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = f 14 - f 4 ∧ f 16 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 17 = sel (f 16 < f 15) (f 12) (f 16) ∧ f 18 = f 12 - f 17 ∧ f 19 = (((4000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = f 4 - f 19 ∧ f 21 = sel (f 16 < f 20) (f 16) (f 18) ∧ f 22 = f 14 - f 5 ∧ f 23 = sel (f 16 < f 22) (f 16) (f 21) ∧ f 24 = f 5 - f 19 ∧ f 25 = sel (f 16 < f 24) (f 16) (f 23) ∧ f 26 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = (((-10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 28 = f 27 - f 6 ∧ f 29 = sel (f 16 < f 28) (f 16) (f 25) ∧ f 30 = f 6 - f 26 ∧ f 31 = sel (f 16 < f 30) (f 16) (f 29) ∧ f 32 = (((1) : ℤ) : ℝ) / ((40 : ℕ) : ℝ) ∧ f 33 = f 32 - f 7 ∧ True := (k0 E).1
theorem r9 (E : Eqs s u f) : f 9 = (f 4)⁻¹ := (S0 E).1
theorem r10 (E : Eqs s u f) : f 10 = f 5 * f 9 := (S0 E).2.1
theorem r11 (E : Eqs s u f) : f 11 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r12 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = -f 8 := (S0 E).2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 14 - f 4 := (S0 E).2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = sel (f 16 < f 15) (f 12) (f 16) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 12 - f 17 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((4000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 4 - f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 16 < f 20) (f 16) (f 18) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 14 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = sel (f 16 < f 22) (f 16) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 5 - f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = sel (f 16 < f 24) (f 16) (f 23) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (((-10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 27 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = sel (f 16 < f 28) (f 16) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 6 - f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 16 < f 30) (f 16) (f 29) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (((1) : ℤ) : ℝ) / ((40 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 32 - f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 34 = sel (f 16 < f 33) (f 16) (f 31) ∧ f 35 = f 7 - f 11 ∧ f 36 = sel (f 16 < f 35) (f 16) (f 34) ∧ f 37 = sel (f 16 < f 13) (f 16) (f 36) ∧ f 38 = f 8 - f 11 ∧ f 39 = sel (f 16 < f 38) (f 16) (f 37) ∧ f 40 = |f 3| ∧ f 41 = |f 4| ∧ f 42 = f 40 + f 41 ∧ f 43 = |f 5| ∧ f 44 = f 42 + f 43 ∧ f 45 = |f 6| ∧ f 46 = f 44 + f 45 ∧ f 47 = |f 7| ∧ f 48 = f 46 + f 47 ∧ f 49 = |f 8| ∧ f 50 = f 48 + f 49 ∧ f 51 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 52 = f 51 - f 50 ∧ f 53 = sel (f 16 < f 52) (f 12) (f 16) ∧ f 54 = -f 3 ∧ f 55 = sel (f 16 < f 54) (f 16) (f 53) ∧ f 56 = sel (f 16 < f 3) (f 16) (f 55) ∧ f 57 = sel (f 16 < f 56) (f 39) (f 16) ∧ f 58 = sel (f 16 < f 57) (f 10) (f 0) ∧ True := (k1 E).1
theorem r34 (E : Eqs s u f) : f 34 = sel (f 16 < f 33) (f 16) (f 31) := (S1 E).1
theorem r35 (E : Eqs s u f) : f 35 = f 7 - f 11 := (S1 E).2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 16 < f 35) (f 16) (f 34) := (S1 E).2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 16 < f 13) (f 16) (f 36) := (S1 E).2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 8 - f 11 := (S1 E).2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 16 < f 38) (f 16) (f 37) := (S1 E).2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = |f 3| := (S1 E).2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = |f 4| := (S1 E).2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 40 + f 41 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = |f 5| := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 42 + f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = |f 6| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 44 + f 45 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = |f 7| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 46 + f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = |f 8| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 48 + f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 51 - f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 16 < f 52) (f 12) (f 16) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = -f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 16 < f 54) (f 16) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 16 < f 3) (f 16) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 16 < f 56) (f 39) (f 16) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 16 < f 57) (f 10) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 59 = f 6 * f 9 ∧ f 60 = f 10 * f 11 ∧ f 61 = (f 60)⁻¹ ∧ f 62 = f 7 * f 61 ∧ f 63 = Real.tanh (f 62) ∧ f 64 = f 11 * f 63 ∧ f 65 = f 12 + f 63 ∧ f 66 = (f 65)⁻¹ ∧ f 67 = f 64 * f 66 ∧ f 68 = f 59 * f 67 ∧ f 69 = sel (f 16 < f 57) (f 68) (f 1) ∧ f 70 = (((1) : ℤ) : ℝ) / ((256 : ℕ) : ℝ) ∧ f 71 = (f 10)⁻¹ ∧ f 72 = f 13 * f 71 ∧ f 73 = f 70 * f 72 ∧ f 74 = Real.tanh (f 73) ∧ f 75 = f 12 + f 74 ∧ f 76 = f 12 - f 74 ∧ f 77 = (f 76)⁻¹ ∧ f 78 = f 75 * f 77 ∧ f 79 = f 78 * f 78 ∧ f 80 = f 79 * f 79 ∧ f 81 = f 80 * f 80 ∧ f 82 = f 81 * f 81 ∧ f 83 = f 82 * f 82 ∧ True := (k2 E).1
theorem r59 (E : Eqs s u f) : f 59 = f 6 * f 9 := (S2 E).1
theorem r60 (E : Eqs s u f) : f 60 = f 10 * f 11 := (S2 E).2.1
theorem r61 (E : Eqs s u f) : f 61 = (f 60)⁻¹ := (S2 E).2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 7 * f 61 := (S2 E).2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = Real.tanh (f 62) := (S2 E).2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 11 * f 63 := (S2 E).2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 12 + f 63 := (S2 E).2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = (f 65)⁻¹ := (S2 E).2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 64 * f 66 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 59 * f 67 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 16 < f 57) (f 68) (f 1) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((256 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (f 10)⁻¹ := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 13 * f 71 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 70 * f 72 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = Real.tanh (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 12 + f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 12 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = (f 76)⁻¹ := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 75 * f 77 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 78 * f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 79 * f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 80 * f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 81 * f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 82 * f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 84 = f 83 * f 83 ∧ f 85 = f 84 * f 84 ∧ f 86 = f 68 * f 85 ∧ f 87 = sel (f 16 < f 57) (f 86) (f 2) ∧ f 88 = sel (f 16 < f 57) (f 16) (f 12) ∧ f 89 = (((3602879701896397) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ True := a3 E
theorem r84 (E : Eqs s u f) : f 84 = f 83 * f 83 := (S3 E).1
theorem r85 (E : Eqs s u f) : f 85 = f 84 * f 84 := (S3 E).2.1
theorem r86 (E : Eqs s u f) : f 86 = f 68 * f 85 := (S3 E).2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 16 < f 57) (f 86) (f 2) := (S3 E).2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 16 < f 57) (f 16) (f 12) := (S3 E).2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((3602879701896397) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 0) := E.input 0 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 1) := E.input 1 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 2) := E.input 2 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 3) := E.input 3 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 4) := E.input 4 (by decide)
theorem n11 (E : Eqs s u f) : f 11 = (2:ℝ) := lit_of (r11 E) (by norm_num)
theorem n12 (E : Eqs s u f) : f 12 = (1:ℝ) := lit_of (r12 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (1000000:ℝ) := lit_of (r14 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (0:ℝ) := lit_of (r16 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (4000000:ℝ) := lit_of (r19 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (10000:ℝ) := lit_of (r26 E) (by norm_num)
theorem n27 (E : Eqs s u f) : f 27 = (-10000:ℝ) := lit_of (r27 E) (by norm_num)
theorem n32 (E : Eqs s u f) : f 32 = (1/40:ℝ) := lit_of (r32 E) (by norm_num)
theorem n51 (E : Eqs s u f) : f 51 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r51 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1/256:ℝ) := lit_of (r70 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (3602879701896397/144115188075855872:ℝ) := lit_of (r89 E) (by norm_num)
def P17 (f : ℕ → ℝ) : Prop := (f 16 < f 15)
theorem b17 (E : Eqs s u f) : Says (f 17) (P17 f) := says_if (r17 E) (n12 E) (n16 E) Iff.rfl
def P18 (f : ℕ → ℝ) : Prop := ¬P17 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_not (r18 E) (n12 E) (b17 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 20) ∧ P18 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n16 E) (b18 E)
def P23 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 22) ∧ P21 f
theorem b23 (E : Eqs s u f) : Says (f 23) (P23 f) := says_and_not (r23 E) Iff.rfl (n16 E) (b21 E)
def P25 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 24) ∧ P23 f
theorem b25 (E : Eqs s u f) : Says (f 25) (P25 f) := says_and_not (r25 E) Iff.rfl (n16 E) (b23 E)
def P29 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 28) ∧ P25 f
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_and_not (r29 E) Iff.rfl (n16 E) (b25 E)
def P31 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 30) ∧ P29 f
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_and_not (r31 E) Iff.rfl (n16 E) (b29 E)
def P34 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 33) ∧ P31 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_and_not (r34 E) Iff.rfl (n16 E) (b31 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 35) ∧ P34 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n16 E) (b34 E)
def P37 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 13) ∧ P36 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_and_not (r37 E) Iff.rfl (n16 E) (b36 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 38) ∧ P37 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n16 E) (b37 E)
def P53 (f : ℕ → ℝ) : Prop := (f 16 < f 52)
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_if (r53 E) (n12 E) (n16 E) Iff.rfl
def P55 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 54) ∧ P53 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n16 E) (b53 E)
def P56 (f : ℕ → ℝ) : Prop := ¬(f 16 < f 3) ∧ P55 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and_not (r56 E) Iff.rfl (n16 E) (b55 E)
def P57 (f : ℕ → ℝ) : Prop := P56 f ∧ P39 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and (r57 E) ((gt_zero (n16 E) rfl).trans (says_pos (b56 E))) (b39 E) (n16 E)
def P88 (f : ℕ → ℝ) : Prop := ¬P57 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_unless (r88 E) (n16 E) (n12 E) ((gt_zero (n16 E) rfl).trans (says_pos (b57 E)))
theorem g0 (E : Eqs s u f) : ¬(f 16 < f 15) ↔ ((1000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r15 E) (n14 E) (l4 E))))
theorem g1 (E : Eqs s u f) : ¬(f 16 < f 20) ↔ ((u 0) ≤ (4000000:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r20 E) (l4 E) (n19 E))))
theorem g2 (E : Eqs s u f) : ¬(f 16 < f 22) ↔ ((1000000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r22 E) (n14 E) (l5 E))))
theorem g3 (E : Eqs s u f) : ¬(f 16 < f 24) ↔ ((u 1) ≤ (4000000:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r24 E) (l5 E) (n19 E))))
theorem g4 (E : Eqs s u f) : ¬(f 16 < f 28) ↔ ((-10000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r28 E) (n27 E) (l6 E))))
theorem g5 (E : Eqs s u f) : ¬(f 16 < f 30) ↔ ((u 2) ≤ (10000:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r30 E) (l6 E) (n26 E))))
theorem g6 (E : Eqs s u f) : ¬(f 16 < f 33) ↔ ((1/40:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r33 E) (n32 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 16 < f 35) ↔ ((u 3) ≤ (2:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r35 E) (l7 E) (n11 E))))
noncomputable def p13 (s u : ℕ → ℝ) : ℝ := (-(u 4))
theorem t13 (E : Eqs s u f) : f 13 = (p13 s u) := (neg_of (r13 E) (l8 E))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g8 (E : Eqs s u f) : ¬(f 16 < f 13) ↔ ((0:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff ((t13 E).trans (e0 (u 4)))))
theorem g9 (E : Eqs s u f) : ¬(f 16 < f 38) ↔ ((u 4) ≤ (2:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff (sub_of (r38 E) (l8 E) (n11 E))))
theorem g10 (E : Eqs s u f) : ¬(f 16 < f 54) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff ((neg_of (r54 E) (l3 E)).trans (e0 (s 3)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g11 (E : Eqs s u f) : ¬(f 16 < f 3) ↔ ((s 3) ≤ (0:ℝ)) := ((not_congr (gt_zero (n16 E) rfl)).trans (le_iff ((l3 E).trans (e1 (s 3)))))
theorem m40 (E : Eqs s u f) (h : Valid s u) : f 40 ≤ (0:ℝ) := abs_le_of (r40 E) (l3 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m41 (E : Eqs s u f) (h : Valid s u) : f 41 ≤ (4000000:ℝ) := abs_le_of (r41 E) (l4 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m42 (E : Eqs s u f) (h : Valid s u) : f 42 ≤ (4000000:ℝ) := add_bound (r42 E) (m40 E h) (m41 E h) (by norm_num)
theorem m43 (E : Eqs s u f) (h : Valid s u) : f 43 ≤ (4000000:ℝ) := abs_le_of (r43 E) (l5 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m44 (E : Eqs s u f) (h : Valid s u) : f 44 ≤ (8000000:ℝ) := add_bound (r44 E) (m42 E h) (m43 E h) (by norm_num)
theorem m45 (E : Eqs s u f) (h : Valid s u) : f 45 ≤ (10000:ℝ) := abs_le_of (r45 E) (l6 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m46 (E : Eqs s u f) (h : Valid s u) : f 46 ≤ (8010000:ℝ) := add_bound (r46 E) (m44 E h) (m45 E h) (by norm_num)
theorem m47 (E : Eqs s u f) (h : Valid s u) : f 47 ≤ (2:ℝ) := abs_le_of (r47 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m48 (E : Eqs s u f) (h : Valid s u) : f 48 ≤ (8010002:ℝ) := add_bound (r48 E) (m46 E h) (m47 E h) (by norm_num)
theorem m49 (E : Eqs s u f) (h : Valid s u) : f 49 ≤ (2:ℝ) := abs_le_of (r49 E) (l8 E) h.1.2.1 h.1.2.2 (by norm_num) (by norm_num)
theorem m50 (E : Eqs s u f) (h : Valid s u) : f 50 ≤ (8010004:ℝ) := add_bound (r50 E) (m48 E h) (m49 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P57 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q23) (And.intro ((g1 E).1 q22) (And.intro ((g2 E).1 q20) (And.intro ((g3 E).1 q18) (And.intro ((g4 E).1 q16) (And.intro ((g5 E).1 q14) (And.intro ((g6 E).1 q12) ((g7 E).1 q10)))))))) (And.intro ((g8 E).1 q8) ((g9 E).1 q6))) (And.intro ((g10 E).1 q4) ((g11 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P57 f := by
  have v21 : P21 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v23 : P23 f := And.intro ((g2 E).2 h.1.1.2.2.1) v21
  have v25 : P25 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v23
  have v29 : P29 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v25
  have v31 : P31 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v29
  have v34 : P34 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v31
  have v36 : P36 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v34
  have v37 : P37 f := And.intro ((g8 E).2 h.1.2.1) v36
  have v39 : P39 f := And.intro ((g9 E).2 h.1.2.2) v37
  have v55 : P55 f := And.intro ((g10 E).2 h.2.1) ((gt_zero (n16 E) rfl).2 (fits (r52 E) (n51 E) (m50 E h) (by norm_num)))
  have v56 : P56 f := And.intro ((g11 E).2 h.2.2) v55
  have v57 : P57 f := And.intro v56 v39
  exact v57
theorem valid (E : Eqs s u f) : f 16 < f 57 ↔ Valid s u :=
  ((gt_zero (n16 E) rfl).trans (says_pos (b57 E))).trans ⟨back E, forth E⟩
noncomputable def p9 (s u : ℕ → ℝ) : ℝ := ((u 0)⁻¹)
theorem t9 (E : Eqs s u f) : f 9 = (p9 s u) := (rcp_of (r9 E) (l4 E))
theorem e2 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t10 (E : Eqs s u f) : f 10 = (c0 s u) := ((mul_of (r10 E) (l5 E) (t9 E)).trans (e2 (u 1) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 58 = (c3 s u) := (pick_yes (r58 E) (valid E) h).trans (t10 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 58 = (s 0) := (pick_no (r58 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 3 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 : ℝ) : (x0 * ((x1 * (2:ℝ))⁻¹)) = (x0 / ((2:ℝ) * x1)) := by field_identity
theorem t63 (E : Eqs s u f) : f 63 = (c1 s u) := (tanh_of (r63 E) ((mul_of (r62 E) (l7 E) (rcp_of (r61 E) (mul_of (r60 E) (t10 E) (n11 E)))).trans (e3 (u 3) (c0 s u))))
theorem e4 (x0 x1 x2 : ℝ) : ((x0 * (x1⁻¹)) * (((2:ℝ) * x2) * (((1:ℝ) + x2)⁻¹))) = ((x0 / x1) * (((2:ℝ) * x2) / ((1:ℝ) + x2))) := by field_identity
theorem t68 (E : Eqs s u f) : f 68 = (c2 s u) := ((mul_of (r68 E) (mul_of (r59 E) (l6 E) (t9 E)) (mul_of (r67 E) (mul_of (r64 E) (n11 E) (t63 E)) (rcp_of (r66 E) (add_of (r65 E) (n12 E) (t63 E))))).trans (e4 (u 2) (u 0) (c1 s u)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 69 = (c4 s u) := (pick_yes (r69 E) (valid E) h).trans (t68 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 69 = (s 1) := (pick_no (r69 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 3 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 : ℝ) : ((1/256:ℝ) * ((-x0) * (x1⁻¹))) = ((1/256:ℝ) * ((-x0) / x1)) := by field_identity
theorem t74 (E : Eqs s u f) : f 74 = (Real.tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u)))) := (tanh_of (r74 E) ((mul_of (r73 E) (n70 E) (mul_of (r72 E) (t13 E) (rcp_of (r71 E) (t10 E)))).trans (e5 (u 4) (c0 s u))))
noncomputable def p78 (s u : ℕ → ℝ) : ℝ := (((1:ℝ) + (Real.tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u))))) * (((1:ℝ) - (Real.tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u)))))⁻¹))
theorem t78 (E : Eqs s u f) : f 78 = (p78 s u) := (mul_of (r78 E) (add_of (r75 E) (n12 E) (t74 E)) (rcp_of (r77 E) (sub_of (r76 E) (n12 E) (t74 E))))
noncomputable def p79 (s u : ℕ → ℝ) : ℝ := ((p78 s u) * (p78 s u))
theorem t79 (E : Eqs s u f) : f 79 = (p79 s u) := (mul_of (r79 E) (t78 E) (t78 E))
noncomputable def p80 (s u : ℕ → ℝ) : ℝ := ((p79 s u) * (p79 s u))
theorem t80 (E : Eqs s u f) : f 80 = (p80 s u) := (mul_of (r80 E) (t79 E) (t79 E))
noncomputable def p81 (s u : ℕ → ℝ) : ℝ := ((p80 s u) * (p80 s u))
theorem t81 (E : Eqs s u f) : f 81 = (p81 s u) := (mul_of (r81 E) (t80 E) (t80 E))
noncomputable def p82 (s u : ℕ → ℝ) : ℝ := ((p81 s u) * (p81 s u))
theorem t82 (E : Eqs s u f) : f 82 = (p82 s u) := (mul_of (r82 E) (t81 E) (t81 E))
noncomputable def p83 (s u : ℕ → ℝ) : ℝ := ((p82 s u) * (p82 s u))
theorem t83 (E : Eqs s u f) : f 83 = (p83 s u) := (mul_of (r83 E) (t82 E) (t82 E))
noncomputable def p84 (s u : ℕ → ℝ) : ℝ := ((p83 s u) * (p83 s u))
theorem t84 (E : Eqs s u f) : f 84 = (p84 s u) := (mul_of (r84 E) (t83 E) (t83 E))
theorem e6 (x0 x1 : ℝ) : (x0 * ((((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))))) * ((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))))) * (((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))))) * ((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))))))) = (x0 * ((((((((((1:ℝ) + x1) / ((1:ℝ) - x1)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2)) := by field_identity
theorem t86 (E : Eqs s u f) : f 86 = (c5 s u) := ((mul_of (r86 E) (t68 E) (mul_of (r85 E) (t84 E) (t84 E))).trans (e6 (c2 s u) (Real.tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u))))))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 87 = (c5 s u) := (pick_yes (r87 E) (valid E) h).trans (t86 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 87 = (s 2) := (pick_no (r87 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 3 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 88 = (0:ℝ) := (pick_yes (r88 E) (valid E) h).trans (n16 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 88 = (1:ℝ) := (pick_no (r88 E) (valid E) h).trans (n12 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 3 then 1 else s 3 := (w3 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 928456210343886299737356288 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem e7 (x0 : ℝ) (h0 : (-1:ℝ) < x0) (h1 : x0 < (1:ℝ)) : (0:ℝ) < ((1:ℝ) - x0) := by nlinarith [mul_nonneg (sub_nonneg.2 (le_of_lt h0)) (sub_nonneg.2 (le_of_lt h0)), mul_nonneg (sub_nonneg.2 (le_of_lt h0)) (sub_nonneg.2 (le_of_lt h1)), mul_nonneg (sub_nonneg.2 (le_of_lt h1)) (sub_nonneg.2 (le_of_lt h1)), sq_nonneg (x0 * x0)]
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 154741914038401423353331200 k = true → prog.defR s u k := closed_sound (C := 154741914038401423353331200) (K := []) (N := [4, 10, 60, 65, 76]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l4 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.1.1))) (And.intro (ne_of (t10 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.1.1))))) (And.intro (ne_of (mul_of (r60 (eqs s u)) (t10 (eqs s u)) (n11 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.1.1))) (by norm_num : (0:ℝ) < (2:ℝ))))) (And.intro (ne_of (add_of (r65 (eqs s u)) (n12 (eqs s u)) (t63 (eqs s u))) (LT.lt.ne' (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (show (0:ℝ) < (c1 s u) from (show (0:ℝ) < (Real.tanh ((u 3) / ((2:ℝ) * (c0 s u)))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/40:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.1.1)))))) (Real.cosh_pos _)))))) (And.intro (ne_of (sub_of (r76 (eqs s u)) (n12 (eqs s u)) (t74 (eqs s u))) (LT.lt.ne' (e7 (Real.tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u)))) (Real.neg_one_lt_tanh ((1/256:ℝ) * ((-(u 4)) / (c0 s u)))) (Real.tanh_lt_one ((1/256:ℝ) * ((-(u 4)) / (c0 s u))))))) trivial))))) trivial
theorem V0 (h : Valid s u) : prog.defR s u 10 := dV h 10 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 49) (c := .gt) (a := 57) (b := 16) (x := 10) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 57 (by decide +kernel) (by decide +kernel)) (dU s u 16 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 68 := dV h 68 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 60) (c := .gt) (a := 57) (b := 16) (x := 68) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 57 (by decide +kernel) (by decide +kernel)) (dU s u 16 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 86 := dV h 86 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 78) (c := .gt) (a := 57) (b := 16) (x := 86) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 57 (by decide +kernel) (by decide +kernel)) (dU s u 16 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 88 (by decide +kernel) (by decide +kernel))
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
