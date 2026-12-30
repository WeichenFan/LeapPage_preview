import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract capstan_belt_drive, SHA-256 cc8ea7d647689aed8c8a2f216e92de3d8e71e446a92ff807c5faa06b0e7c414b. `s j` are the states, `u k` the inputs:
(s 0) omega
(s 1) T_tight
(s 2) tau_belt
(s 3) invalid
(u 0) I_d
(u 1) r_d
(u 2) b_d
(u 3) mu
(u 4) theta
(u 5) dt
(u 6) T_slack
(u 7) T_load
-/

/-- T_hi -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 6) * ((((((((((1:ℝ) + (Real.tanh ((1/256:ℝ) * ((u 3) * (u 4))))) / ((1:ℝ) - (Real.tanh ((1/256:ℝ) * ((u 3) * (u 4)))))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2))
/-- T_lo -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 6) * ((((((((((1:ℝ) + (Real.tanh ((1/256:ℝ) * ((-(u 3)) * (u 4))))) / ((1:ℝ) - (Real.tanh ((1/256:ℝ) * ((-(u 3)) * (u 4)))))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2))
/-- T_eff -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (min (max (u 7) (c1 s u)) (c0 s u))
/-- tau -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((c2 s u) - (u 6)))
/-- next.omega -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (((c3 s u) - ((u 2) * (s 0))) / (u 0))))
/-- next.T_tight -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.tau_belt -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (c3 s u)
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1000:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (100:ℝ)) ∧ ((1/200:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (2:ℝ)) ∧ ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (100:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (3/2:ℝ)) ∧ ((1/10:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (20:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (10:ℝ)) ∧ ((1/10:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (10000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/10:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (50000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (0:ℝ)) ∧ (((u 3) * (u 4)) ≤ (12:ℝ)) ∧ (((u 5) * (u 2)) ≤ (u 0))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c4 s u), (c5 s u), (c6 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨4, 8, [
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3f70000000000000 (1) 256,
    .una .neg 7,
    .bin .mul 8 14,
    .bin .mul 13 15,
    .una .tanh 16,
    .bin .add 12 17,
    .bin .sub 12 17,
    .una .rcp 19,
    .bin .mul 18 20,
    .bin .mul 21 21,
    .bin .mul 22 22,
    .bin .mul 23 23,
    .bin .mul 24 24,
    .bin .mul 25 25,
    .bin .mul 26 26,
    .bin .mul 27 27,
    .bin .mul 10 28,
    .bin .sub 11 29,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 30 31 11 29,
    .bin .mul 7 8,
    .bin .mul 13 33,
    .una .tanh 34,
    .bin .add 12 35,
    .bin .sub 12 35,
    .una .rcp 37,
    .bin .mul 36 38,
    .bin .mul 39 39,
    .bin .mul 40 40,
    .bin .mul 41 41,
    .bin .mul 42 42,
    .bin .mul 43 43,
    .bin .mul 44 44,
    .bin .mul 45 45,
    .bin .mul 10 46,
    .bin .sub 32 47,
    .ite .gt 48 31 47 32,
    .bin .sub 49 10,
    .bin .mul 5 50,
    .bin .mul 0 6,
    .bin .sub 51 52,
    .una .rcp 4,
    .bin .mul 53 54,
    .bin .mul 9 55,
    .bin .add 0 56,
    .lit 0x408f400000000000 (1000) 1,
    .lit 0xc08f400000000000 (-1000) 1,
    .bin .sub 59 0,
    .ite .gt 60 31 12 31,
    .bin .sub 12 61,
    .bin .sub 0 58,
    .ite .gt 63 31 31 62,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 65 4,
    .ite .gt 66 31 31 64,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 4 68,
    .ite .gt 69 31 31 67,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 71 5,
    .ite .gt 72 31 31 70,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 5 74,
    .ite .gt 75 31 31 73,
    .una .neg 6,
    .ite .gt 77 31 31 76,
    .bin .sub 6 68,
    .ite .gt 79 31 31 78,
    .ite .gt 14 31 31 80,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .sub 7 82,
    .ite .gt 83 31 31 81,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 85 8,
    .ite .gt 86 31 31 84,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 8 88,
    .ite .gt 89 31 31 87,
    .bin .sub 65 9,
    .ite .gt 91 31 31 90,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 9 93,
    .ite .gt 94 31 31 92,
    .bin .sub 85 10,
    .ite .gt 96 31 31 95,
    .lit 0x40c3880000000000 (10000) 1,
    .bin .sub 10 98,
    .ite .gt 99 31 31 97,
    .bin .sub 85 11,
    .ite .gt 101 31 31 100,
    .lit 0x40e86a0000000000 (50000) 1,
    .bin .sub 11 103,
    .ite .gt 104 31 31 102,
    .lit 0x4028000000000000 (12) 1,
    .bin .sub 33 106,
    .ite .gt 107 31 31 105,
    .bin .mul 6 9,
    .bin .sub 109 4,
    .ite .gt 110 31 31 108,
    .una .abs 0,
    .una .abs 3,
    .bin .add 112 113,
    .una .abs 4,
    .bin .add 114 115,
    .una .abs 5,
    .bin .add 116 117,
    .una .abs 6,
    .bin .add 118 119,
    .una .abs 7,
    .bin .add 120 121,
    .una .abs 8,
    .bin .add 122 123,
    .una .abs 9,
    .bin .add 124 125,
    .una .abs 10,
    .bin .add 126 127,
    .una .abs 11,
    .bin .add 128 129,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 131 130,
    .ite .gt 132 31 12 31,
    .una .neg 3,
    .ite .gt 134 31 31 133,
    .ite .gt 3 31 31 135,
    .ite .gt 136 31 111 31,
    .ite .gt 137 31 57 0,
    .ite .gt 137 31 49 1,
    .ite .gt 137 31 51 2,
    .ite .gt 137 31 31 12,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968],
  [138, 139, 140, 141], [⟨.ge, 0, 59⟩, ⟨.le, 0, 58⟩, ⟨.ge, 3, 31⟩, ⟨.le, 3, 31⟩, ⟨.ge, 4, 142⟩, ⟨.le, 4, 68⟩, ⟨.ge, 5, 143⟩, ⟨.le, 5, 74⟩, ⟨.ge, 6, 31⟩, ⟨.le, 6, 68⟩, ⟨.ge, 7, 31⟩, ⟨.le, 7, 82⟩, ⟨.ge, 8, 144⟩, ⟨.le, 8, 88⟩, ⟨.ge, 9, 142⟩, ⟨.le, 9, 93⟩, ⟨.ge, 10, 144⟩, ⟨.le, 10, 98⟩, ⟨.ge, 11, 144⟩, ⟨.le, 11, 103⟩]⟩

def B0 : List Node := [.lit 0x3ff0000000000000 (1) 1, .lit 0x3f70000000000000 (1) 256, .una .neg 7, .bin .mul 8 14, .bin .mul 13 15, .una .tanh 16, .bin .add 12 17, .bin .sub 12 17, .una .rcp 19, .bin .mul 18 20, .bin .mul 21 21, .bin .mul 22 22, .bin .mul 23 23, .bin .mul 24 24, .bin .mul 25 25, .bin .mul 26 26, .bin .mul 27 27, .bin .mul 10 28, .bin .sub 11 29, .lit 0x0000000000000000 (0) 1, .ite .gt 30 31 11 29, .bin .mul 7 8, .bin .mul 13 33, .una .tanh 34, .bin .add 12 35]
def B1 : List Node := [.bin .sub 12 35, .una .rcp 37, .bin .mul 36 38, .bin .mul 39 39, .bin .mul 40 40, .bin .mul 41 41, .bin .mul 42 42, .bin .mul 43 43, .bin .mul 44 44, .bin .mul 45 45, .bin .mul 10 46, .bin .sub 32 47, .ite .gt 48 31 47 32, .bin .sub 49 10, .bin .mul 5 50, .bin .mul 0 6, .bin .sub 51 52, .una .rcp 4, .bin .mul 53 54, .bin .mul 9 55, .bin .add 0 56, .lit 0x408f400000000000 (1000) 1, .lit 0xc08f400000000000 (-1000) 1, .bin .sub 59 0, .ite .gt 60 31 12 31]
def B2 : List Node := [.bin .sub 12 61, .bin .sub 0 58, .ite .gt 63 31 31 62, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 65 4, .ite .gt 66 31 31 64, .lit 0x4059000000000000 (100) 1, .bin .sub 4 68, .ite .gt 69 31 31 67, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 71 5, .ite .gt 72 31 31 70, .lit 0x4000000000000000 (2) 1, .bin .sub 5 74, .ite .gt 75 31 31 73, .una .neg 6, .ite .gt 77 31 31 76, .bin .sub 6 68, .ite .gt 79 31 31 78, .ite .gt 14 31 31 80, .lit 0x3ff8000000000000 (3) 2, .bin .sub 7 82, .ite .gt 83 31 31 81, .lit 0x3fb999999999999a (1) 10, .bin .sub 85 8]
def B3 : List Node := [.ite .gt 86 31 31 84, .lit 0x4034000000000000 (20) 1, .bin .sub 8 88, .ite .gt 89 31 31 87, .bin .sub 65 9, .ite .gt 91 31 31 90, .lit 0x4024000000000000 (10) 1, .bin .sub 9 93, .ite .gt 94 31 31 92, .bin .sub 85 10, .ite .gt 96 31 31 95, .lit 0x40c3880000000000 (10000) 1, .bin .sub 10 98, .ite .gt 99 31 31 97, .bin .sub 85 11, .ite .gt 101 31 31 100, .lit 0x40e86a0000000000 (50000) 1, .bin .sub 11 103, .ite .gt 104 31 31 102, .lit 0x4028000000000000 (12) 1, .bin .sub 33 106, .ite .gt 107 31 31 105, .bin .mul 6 9, .bin .sub 109 4, .ite .gt 110 31 31 108]
def B4 : List Node := [.una .abs 0, .una .abs 3, .bin .add 112 113, .una .abs 4, .bin .add 114 115, .una .abs 5, .bin .add 116 117, .una .abs 6, .bin .add 118 119, .una .abs 7, .bin .add 120 121, .una .abs 8, .bin .add 122 123, .una .abs 9, .bin .add 124 125, .una .abs 10, .bin .add 126 127, .una .abs 11, .bin .add 128 129, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 131 130, .ite .gt 132 31 12 31, .una .neg 3, .ite .gt 134 31 31 133, .ite .gt 3 31 31 135]
def B5 : List Node := [.ite .gt 136 31 111 31, .ite .gt 137 31 57 0, .ite .gt 137 31 49 1, .ite .gt 137 31 51 2, .ite .gt 137 31 31 12, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968]
def T5 : List Node := B5
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 4, f k = s k
  input : ∀ k < 8, f (4 + k) = u k
  rows : Rows f T0 12
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 12 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 12 ∧ Rows f T1 37 := rows_append B0 T1 12 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 37 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 37 ∧ Rows f T2 62 := rows_append B1 T2 37 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 62 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 62 ∧ Rows f T3 87 := rows_append B2 T3 62 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 87 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 87 ∧ Rows f T4 112 := rows_append B3 T4 87 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 112 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 112 ∧ Rows f T5 137 := rows_append B4 T5 112 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 137 := (k4 E).2
theorem S0 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = (((1) : ℤ) : ℝ) / ((256 : ℕ) : ℝ) ∧ f 14 = -f 7 ∧ f 15 = f 8 * f 14 ∧ f 16 = f 13 * f 15 ∧ f 17 = Real.tanh (f 16) ∧ f 18 = f 12 + f 17 ∧ f 19 = f 12 - f 17 ∧ f 20 = (f 19)⁻¹ ∧ f 21 = f 18 * f 20 ∧ f 22 = f 21 * f 21 ∧ f 23 = f 22 * f 22 ∧ f 24 = f 23 * f 23 ∧ f 25 = f 24 * f 24 ∧ f 26 = f 25 * f 25 ∧ f 27 = f 26 * f 26 ∧ f 28 = f 27 * f 27 ∧ f 29 = f 10 * f 28 ∧ f 30 = f 11 - f 29 ∧ f 31 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 32 = sel (f 31 < f 30) (f 11) (f 29) ∧ f 33 = f 7 * f 8 ∧ f 34 = f 13 * f 33 ∧ f 35 = Real.tanh (f 34) ∧ f 36 = f 12 + f 35 ∧ True := (k0 E).1
theorem r12 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r13 (E : Eqs s u f) : f 13 = (((1) : ℤ) : ℝ) / ((256 : ℕ) : ℝ) := (S0 E).2.1
theorem r14 (E : Eqs s u f) : f 14 = -f 7 := (S0 E).2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 8 * f 14 := (S0 E).2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 13 * f 15 := (S0 E).2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = Real.tanh (f 16) := (S0 E).2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 12 + f 17 := (S0 E).2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 12 - f 17 := (S0 E).2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (f 19)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 18 * f 20 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 21 * f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 22 * f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 23 * f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 24 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 27 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 10 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 11 - f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 31 < f 30) (f 11) (f 29) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 7 * f 8 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 13 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = Real.tanh (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 12 + f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 37 = f 12 - f 35 ∧ f 38 = (f 37)⁻¹ ∧ f 39 = f 36 * f 38 ∧ f 40 = f 39 * f 39 ∧ f 41 = f 40 * f 40 ∧ f 42 = f 41 * f 41 ∧ f 43 = f 42 * f 42 ∧ f 44 = f 43 * f 43 ∧ f 45 = f 44 * f 44 ∧ f 46 = f 45 * f 45 ∧ f 47 = f 10 * f 46 ∧ f 48 = f 32 - f 47 ∧ f 49 = sel (f 31 < f 48) (f 47) (f 32) ∧ f 50 = f 49 - f 10 ∧ f 51 = f 5 * f 50 ∧ f 52 = f 0 * f 6 ∧ f 53 = f 51 - f 52 ∧ f 54 = (f 4)⁻¹ ∧ f 55 = f 53 * f 54 ∧ f 56 = f 9 * f 55 ∧ f 57 = f 0 + f 56 ∧ f 58 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 59 = (((-1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 60 = f 59 - f 0 ∧ f 61 = sel (f 31 < f 60) (f 12) (f 31) ∧ True := (k1 E).1
theorem r37 (E : Eqs s u f) : f 37 = f 12 - f 35 := (S1 E).1
theorem r38 (E : Eqs s u f) : f 38 = (f 37)⁻¹ := (S1 E).2.1
theorem r39 (E : Eqs s u f) : f 39 = f 36 * f 38 := (S1 E).2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 39 * f 39 := (S1 E).2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 40 * f 40 := (S1 E).2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 41 * f 41 := (S1 E).2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 42 * f 42 := (S1 E).2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 43 * f 43 := (S1 E).2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 44 * f 44 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 45 * f 45 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 10 * f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 32 - f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 31 < f 48) (f 47) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 49 - f 10 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 5 * f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 0 * f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 51 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (f 4)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 53 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 9 * f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 0 + f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((-1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 59 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 31 < f 60) (f 12) (f 31) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 62 = f 12 - f 61 ∧ f 63 = f 0 - f 58 ∧ f 64 = sel (f 31 < f 63) (f 31) (f 62) ∧ f 65 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 66 = f 65 - f 4 ∧ f 67 = sel (f 31 < f 66) (f 31) (f 64) ∧ f 68 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 69 = f 4 - f 68 ∧ f 70 = sel (f 31 < f 69) (f 31) (f 67) ∧ f 71 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 72 = f 71 - f 5 ∧ f 73 = sel (f 31 < f 72) (f 31) (f 70) ∧ f 74 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 75 = f 5 - f 74 ∧ f 76 = sel (f 31 < f 75) (f 31) (f 73) ∧ f 77 = -f 6 ∧ f 78 = sel (f 31 < f 77) (f 31) (f 76) ∧ f 79 = f 6 - f 68 ∧ f 80 = sel (f 31 < f 79) (f 31) (f 78) ∧ f 81 = sel (f 31 < f 14) (f 31) (f 80) ∧ f 82 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 83 = f 7 - f 82 ∧ f 84 = sel (f 31 < f 83) (f 31) (f 81) ∧ f 85 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 86 = f 85 - f 8 ∧ True := (k2 E).1
theorem r62 (E : Eqs s u f) : f 62 = f 12 - f 61 := (S2 E).1
theorem r63 (E : Eqs s u f) : f 63 = f 0 - f 58 := (S2 E).2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 31 < f 63) (f 31) (f 62) := (S2 E).2.2.1
theorem r65 (E : Eqs s u f) : f 65 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 65 - f 4 := (S2 E).2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 31 < f 66) (f 31) (f 64) := (S2 E).2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 4 - f 68 := (S2 E).2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 31 < f 69) (f 31) (f 67) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 71 - f 5 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 31 < f 72) (f 31) (f 70) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 5 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 31 < f 75) (f 31) (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = -f 6 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 31 < f 77) (f 31) (f 76) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 6 - f 68 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 31 < f 79) (f 31) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 31 < f 14) (f 31) (f 80) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 7 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 31 < f 83) (f 31) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 85 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 87 = sel (f 31 < f 86) (f 31) (f 84) ∧ f 88 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 89 = f 8 - f 88 ∧ f 90 = sel (f 31 < f 89) (f 31) (f 87) ∧ f 91 = f 65 - f 9 ∧ f 92 = sel (f 31 < f 91) (f 31) (f 90) ∧ f 93 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 94 = f 9 - f 93 ∧ f 95 = sel (f 31 < f 94) (f 31) (f 92) ∧ f 96 = f 85 - f 10 ∧ f 97 = sel (f 31 < f 96) (f 31) (f 95) ∧ f 98 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 99 = f 10 - f 98 ∧ f 100 = sel (f 31 < f 99) (f 31) (f 97) ∧ f 101 = f 85 - f 11 ∧ f 102 = sel (f 31 < f 101) (f 31) (f 100) ∧ f 103 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 104 = f 11 - f 103 ∧ f 105 = sel (f 31 < f 104) (f 31) (f 102) ∧ f 106 = (((12) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 107 = f 33 - f 106 ∧ f 108 = sel (f 31 < f 107) (f 31) (f 105) ∧ f 109 = f 6 * f 9 ∧ f 110 = f 109 - f 4 ∧ f 111 = sel (f 31 < f 110) (f 31) (f 108) ∧ True := (k3 E).1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 31 < f 86) (f 31) (f 84) := (S3 E).1
theorem r88 (E : Eqs s u f) : f 88 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r89 (E : Eqs s u f) : f 89 = f 8 - f 88 := (S3 E).2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 31 < f 89) (f 31) (f 87) := (S3 E).2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 65 - f 9 := (S3 E).2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 31 < f 91) (f 31) (f 90) := (S3 E).2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 9 - f 93 := (S3 E).2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 31 < f 94) (f 31) (f 92) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 85 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 31 < f 96) (f 31) (f 95) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 10 - f 98 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 31 < f 99) (f 31) (f 97) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 85 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 31 < f 101) (f 31) (f 100) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 11 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 31 < f 104) (f 31) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((12) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 33 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 31 < f 107) (f 31) (f 105) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 6 * f 9 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 109 - f 4 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 31 < f 110) (f 31) (f 108) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 112 = |f 0| ∧ f 113 = |f 3| ∧ f 114 = f 112 + f 113 ∧ f 115 = |f 4| ∧ f 116 = f 114 + f 115 ∧ f 117 = |f 5| ∧ f 118 = f 116 + f 117 ∧ f 119 = |f 6| ∧ f 120 = f 118 + f 119 ∧ f 121 = |f 7| ∧ f 122 = f 120 + f 121 ∧ f 123 = |f 8| ∧ f 124 = f 122 + f 123 ∧ f 125 = |f 9| ∧ f 126 = f 124 + f 125 ∧ f 127 = |f 10| ∧ f 128 = f 126 + f 127 ∧ f 129 = |f 11| ∧ f 130 = f 128 + f 129 ∧ f 131 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 132 = f 131 - f 130 ∧ f 133 = sel (f 31 < f 132) (f 12) (f 31) ∧ f 134 = -f 3 ∧ f 135 = sel (f 31 < f 134) (f 31) (f 133) ∧ f 136 = sel (f 31 < f 3) (f 31) (f 135) ∧ True := (k4 E).1
theorem r112 (E : Eqs s u f) : f 112 = |f 0| := (S4 E).1
theorem r113 (E : Eqs s u f) : f 113 = |f 3| := (S4 E).2.1
theorem r114 (E : Eqs s u f) : f 114 = f 112 + f 113 := (S4 E).2.2.1
theorem r115 (E : Eqs s u f) : f 115 = |f 4| := (S4 E).2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 114 + f 115 := (S4 E).2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = |f 5| := (S4 E).2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 116 + f 117 := (S4 E).2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = |f 6| := (S4 E).2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 118 + f 119 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = |f 7| := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 120 + f 121 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = |f 8| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 122 + f 123 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = |f 9| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 124 + f 125 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = |f 10| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 126 + f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = |f 11| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 128 + f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 131 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 31 < f 132) (f 12) (f 31) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = -f 3 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 31 < f 134) (f 31) (f 133) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 31 < f 3) (f 31) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 137 = sel (f 31 < f 136) (f 111) (f 31) ∧ f 138 = sel (f 31 < f 137) (f 57) (f 0) ∧ f 139 = sel (f 31 < f 137) (f 49) (f 1) ∧ f 140 = sel (f 31 < f 137) (f 51) (f 2) ∧ f 141 = sel (f 31 < f 137) (f 31) (f 12) ∧ f 142 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 143 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 144 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ True := a5 E
theorem r137 (E : Eqs s u f) : f 137 = sel (f 31 < f 136) (f 111) (f 31) := (S5 E).1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 31 < f 137) (f 57) (f 0) := (S5 E).2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 31 < f 137) (f 49) (f 1) := (S5 E).2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 31 < f 137) (f 51) (f 2) := (S5 E).2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 31 < f 137) (f 31) (f 12) := (S5 E).2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 0) := E.input 0 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 1) := E.input 1 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 2) := E.input 2 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 3) := E.input 3 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 4) := E.input 4 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 5) := E.input 5 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 6) := E.input 6 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 7) := E.input 7 (by decide)
theorem n12 (E : Eqs s u f) : f 12 = (1:ℝ) := lit_of (r12 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (1/256:ℝ) := lit_of (r13 E) (by norm_num)
theorem n31 (E : Eqs s u f) : f 31 = (0:ℝ) := lit_of (r31 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (1000:ℝ) := lit_of (r58 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (-1000:ℝ) := lit_of (r59 E) (by norm_num)
theorem n65 (E : Eqs s u f) : f 65 = (1/100000:ℝ) := lit_of (r65 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (100:ℝ) := lit_of (r68 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (1/200:ℝ) := lit_of (r71 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (2:ℝ) := lit_of (r74 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (3/2:ℝ) := lit_of (r82 E) (by norm_num)
theorem n85 (E : Eqs s u f) : f 85 = (1/10:ℝ) := lit_of (r85 E) (by norm_num)
theorem n88 (E : Eqs s u f) : f 88 = (20:ℝ) := lit_of (r88 E) (by norm_num)
theorem n93 (E : Eqs s u f) : f 93 = (10:ℝ) := lit_of (r93 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (10000:ℝ) := lit_of (r98 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (50000:ℝ) := lit_of (r103 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (12:ℝ) := lit_of (r106 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r131 E) (by norm_num)
theorem n142 (E : Eqs s u f) : f 142 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r142 E) (by norm_num)
theorem n143 (E : Eqs s u f) : f 143 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r143 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (3602879701896397/36028797018963968:ℝ) := lit_of (r144 E) (by norm_num)
def P61 (f : ℕ → ℝ) : Prop := (f 31 < f 60)
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_if (r61 E) (n12 E) (n31 E) Iff.rfl
def P62 (f : ℕ → ℝ) : Prop := ¬P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_not (r62 E) (n12 E) (b61 E)
def P64 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 63) ∧ P62 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n31 E) (b62 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 66) ∧ P64 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n31 E) (b64 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 69) ∧ P67 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n31 E) (b67 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 72) ∧ P70 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n31 E) (b70 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n31 E) (b73 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 77) ∧ P76 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n31 E) (b76 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 79) ∧ P78 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n31 E) (b78 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 14) ∧ P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n31 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n31 E) (b81 E)
def P87 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 86) ∧ P84 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and_not (r87 E) Iff.rfl (n31 E) (b84 E)
def P90 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 89) ∧ P87 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and_not (r90 E) Iff.rfl (n31 E) (b87 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 91) ∧ P90 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n31 E) (b90 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 94) ∧ P92 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n31 E) (b92 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 96) ∧ P95 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n31 E) (b95 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n31 E) (b97 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 101) ∧ P100 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n31 E) (b100 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 104) ∧ P102 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n31 E) (b102 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 107) ∧ P105 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n31 E) (b105 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 110) ∧ P108 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n31 E) (b108 E)
def P133 (f : ℕ → ℝ) : Prop := (f 31 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n12 E) (n31 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 134) ∧ P133 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n31 E) (b133 E)
def P136 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 3) ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and_not (r136 E) Iff.rfl (n31 E) (b135 E)
def P137 (f : ℕ → ℝ) : Prop := P136 f ∧ P111 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and (r137 E) ((gt_zero (n31 E) rfl).trans (says_pos (b136 E))) (b111 E) (n31 E)
def P141 (f : ℕ → ℝ) : Prop := ¬P137 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_unless (r141 E) (n31 E) (n12 E) ((gt_zero (n31 E) rfl).trans (says_pos (b137 E)))
theorem g0 (E : Eqs s u f) : ¬(f 31 < f 60) ↔ ((-1000:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r60 E) (n59 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 31 < f 63) ↔ ((s 0) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r63 E) (l0 E) (n58 E))))
theorem g2 (E : Eqs s u f) : ¬(f 31 < f 66) ↔ ((1/100000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r66 E) (n65 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 31 < f 69) ↔ ((u 0) ≤ (100:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r69 E) (l4 E) (n68 E))))
theorem g4 (E : Eqs s u f) : ¬(f 31 < f 72) ↔ ((1/200:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r72 E) (n71 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 31 < f 75) ↔ ((u 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r75 E) (l5 E) (n74 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 31 < f 77) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r77 E) (l6 E)).trans (e0 (u 2)))))
theorem g7 (E : Eqs s u f) : ¬(f 31 < f 79) ↔ ((u 2) ≤ (100:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r79 E) (l6 E) (n68 E))))
noncomputable def p14 (s u : ℕ → ℝ) : ℝ := (-(u 3))
theorem t14 (E : Eqs s u f) : f 14 = (p14 s u) := (neg_of (r14 E) (l7 E))
theorem g8 (E : Eqs s u f) : ¬(f 31 < f 14) ↔ ((0:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((t14 E).trans (e0 (u 3)))))
theorem g9 (E : Eqs s u f) : ¬(f 31 < f 83) ↔ ((u 3) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r83 E) (l7 E) (n82 E))))
theorem g10 (E : Eqs s u f) : ¬(f 31 < f 86) ↔ ((1/10:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r86 E) (n85 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 31 < f 89) ↔ ((u 4) ≤ (20:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r89 E) (l8 E) (n88 E))))
theorem g12 (E : Eqs s u f) : ¬(f 31 < f 91) ↔ ((1/100000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r91 E) (n65 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 31 < f 94) ↔ ((u 5) ≤ (10:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r94 E) (l9 E) (n93 E))))
theorem g14 (E : Eqs s u f) : ¬(f 31 < f 96) ↔ ((1/10:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r96 E) (n85 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 31 < f 99) ↔ ((u 6) ≤ (10000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r99 E) (l10 E) (n98 E))))
theorem g16 (E : Eqs s u f) : ¬(f 31 < f 101) ↔ ((1/10:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r101 E) (n85 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 31 < f 104) ↔ ((u 7) ≤ (50000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r104 E) (l11 E) (n103 E))))
theorem g18 (E : Eqs s u f) : ¬(f 31 < f 134) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r134 E) (l3 E)).trans (e0 (s 3)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g19 (E : Eqs s u f) : ¬(f 31 < f 3) ↔ ((s 3) ≤ (0:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((l3 E).trans (e1 (s 3)))))
noncomputable def p33 (s u : ℕ → ℝ) : ℝ := ((u 3) * (u 4))
theorem t33 (E : Eqs s u f) : f 33 = (p33 s u) := (mul_of (r33 E) (l7 E) (l8 E))
theorem g20 (E : Eqs s u f) : ¬(f 31 < f 107) ↔ (((u 3) * (u 4)) ≤ (12:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r107 E) (t33 E) (n106 E))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g21 (E : Eqs s u f) : ¬(f 31 < f 110) ↔ (((u 5) * (u 2)) ≤ (u 0)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((sub_of (r110 E) (mul_of (r109 E) (l6 E) (l9 E)) (l4 E)).trans (e2 (u 2) (u 5) (u 0)))))
theorem m112 (E : Eqs s u f) (h : Valid s u) : f 112 ≤ (1000:ℝ) := abs_le_of (r112 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m113 (E : Eqs s u f) (h : Valid s u) : f 113 ≤ (0:ℝ) := abs_le_of (r113 E) (l3 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m114 (E : Eqs s u f) (h : Valid s u) : f 114 ≤ (1000:ℝ) := add_bound (r114 E) (m112 E h) (m113 E h) (by norm_num)
theorem m115 (E : Eqs s u f) (h : Valid s u) : f 115 ≤ (100:ℝ) := abs_le_of (r115 E) (l4 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m116 (E : Eqs s u f) (h : Valid s u) : f 116 ≤ (1100:ℝ) := add_bound (r116 E) (m114 E h) (m115 E h) (by norm_num)
theorem m117 (E : Eqs s u f) (h : Valid s u) : f 117 ≤ (2:ℝ) := abs_le_of (r117 E) (l5 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m118 (E : Eqs s u f) (h : Valid s u) : f 118 ≤ (1102:ℝ) := add_bound (r118 E) (m116 E h) (m117 E h) (by norm_num)
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (100:ℝ) := abs_le_of (r119 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (1202:ℝ) := add_bound (r120 E) (m118 E h) (m119 E h) (by norm_num)
theorem m121 (E : Eqs s u f) (h : Valid s u) : f 121 ≤ (3/2:ℝ) := abs_le_of (r121 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m122 (E : Eqs s u f) (h : Valid s u) : f 122 ≤ (2407/2:ℝ) := add_bound (r122 E) (m120 E h) (m121 E h) (by norm_num)
theorem m123 (E : Eqs s u f) (h : Valid s u) : f 123 ≤ (20:ℝ) := abs_le_of (r123 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m124 (E : Eqs s u f) (h : Valid s u) : f 124 ≤ (2447/2:ℝ) := add_bound (r124 E) (m122 E h) (m123 E h) (by norm_num)
theorem m125 (E : Eqs s u f) (h : Valid s u) : f 125 ≤ (10:ℝ) := abs_le_of (r125 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m126 (E : Eqs s u f) (h : Valid s u) : f 126 ≤ (2467/2:ℝ) := add_bound (r126 E) (m124 E h) (m125 E h) (by norm_num)
theorem m127 (E : Eqs s u f) (h : Valid s u) : f 127 ≤ (10000:ℝ) := abs_le_of (r127 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m128 (E : Eqs s u f) (h : Valid s u) : f 128 ≤ (22467/2:ℝ) := add_bound (r128 E) (m126 E h) (m127 E h) (by norm_num)
theorem m129 (E : Eqs s u f) (h : Valid s u) : f 129 ≤ (50000:ℝ) := abs_le_of (r129 E) (l11 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (122467/2:ℝ) := add_bound (r130 E) (m128 E h) (m129 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P137 f) : Valid s u := by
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
  have q26 := q25.1
  have q27 := q25.2
  have q28 := q27.1
  have q29 := q27.2
  have q30 := q29.1
  have q31 := q29.2
  have q32 := q31.1
  have q33 := q31.2
  have q34 := q33.1
  have q35 := q33.2
  have q36 := q35.1
  have q37 := q35.2
  have q38 := q37.1
  have q39 := q37.2
  have q40 := q39.1
  have q41 := q39.2
  have q42 := q41.1
  have q43 := q41.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q40) (And.intro ((g3 E).1 q38) (And.intro ((g4 E).1 q36) (And.intro ((g5 E).1 q34) (And.intro ((g6 E).1 q32) ((g7 E).1 q30)))))))) (And.intro (And.intro ((g8 E).1 q28) (And.intro ((g9 E).1 q26) (And.intro ((g10 E).1 q24) (And.intro ((g11 E).1 q22) (And.intro ((g12 E).1 q20) (And.intro ((g13 E).1 q18) (And.intro ((g14 E).1 q16) ((g15 E).1 q14)))))))) (And.intro ((g16 E).1 q12) ((g17 E).1 q10)))) (And.intro ((g18 E).1 q4) (And.intro ((g19 E).1 q2) (And.intro ((g20 E).1 q8) ((g21 E).1 q6)))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P137 f := by
  have v64 : P64 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v67 : P67 f := And.intro ((g2 E).2 h.1.1.2.2.1) v64
  have v70 : P70 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v67
  have v73 : P73 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v70
  have v76 : P76 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v73
  have v78 : P78 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v76
  have v80 : P80 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v78
  have v81 : P81 f := And.intro ((g8 E).2 h.1.2.1.1) v80
  have v84 : P84 f := And.intro ((g9 E).2 h.1.2.1.2.1) v81
  have v87 : P87 f := And.intro ((g10 E).2 h.1.2.1.2.2.1) v84
  have v90 : P90 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) v87
  have v92 : P92 f := And.intro ((g12 E).2 h.1.2.1.2.2.2.2.1) v90
  have v95 : P95 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) v92
  have v97 : P97 f := And.intro ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1) v95
  have v100 : P100 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) v97
  have v102 : P102 f := And.intro ((g16 E).2 h.1.2.2.1) v100
  have v105 : P105 f := And.intro ((g17 E).2 h.1.2.2.2) v102
  have v108 : P108 f := And.intro ((g20 E).2 h.2.2.2.1) v105
  have v111 : P111 f := And.intro ((g21 E).2 h.2.2.2.2) v108
  have v135 : P135 f := And.intro ((g18 E).2 h.2.1) ((gt_zero (n31 E) rfl).2 (fits (r132 E) (n131 E) (m130 E h) (by norm_num)))
  have v136 : P136 f := And.intro ((g19 E).2 h.2.2.1) v135
  have v137 : P137 f := And.intro v136 v111
  exact v137
theorem valid (E : Eqs s u f) : f 31 < f 137 ↔ Valid s u :=
  ((gt_zero (n31 E) rfl).trans (says_pos (b137 E))).trans ⟨back E, forth E⟩
theorem e3 (x0 x1 : ℝ) : ((1/256:ℝ) * (x0 * (-x1))) = ((1/256:ℝ) * ((-x1) * x0)) := by field_identity
theorem t17 (E : Eqs s u f) : f 17 = (Real.tanh ((1/256:ℝ) * ((-(u 3)) * (u 4)))) := (tanh_of (r17 E) ((mul_of (r16 E) (n13 E) (mul_of (r15 E) (l8 E) (t14 E))).trans (e3 (u 4) (u 3))))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := (((1:ℝ) + (Real.tanh ((1/256:ℝ) * ((-(u 3)) * (u 4))))) * (((1:ℝ) - (Real.tanh ((1/256:ℝ) * ((-(u 3)) * (u 4)))))⁻¹))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (add_of (r18 E) (n12 E) (t17 E)) (rcp_of (r20 E) (sub_of (r19 E) (n12 E) (t17 E))))
noncomputable def p22 (s u : ℕ → ℝ) : ℝ := ((p21 s u) * (p21 s u))
theorem t22 (E : Eqs s u f) : f 22 = (p22 s u) := (mul_of (r22 E) (t21 E) (t21 E))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((p22 s u) * (p22 s u))
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (mul_of (r23 E) (t22 E) (t22 E))
noncomputable def p24 (s u : ℕ → ℝ) : ℝ := ((p23 s u) * (p23 s u))
theorem t24 (E : Eqs s u f) : f 24 = (p24 s u) := (mul_of (r24 E) (t23 E) (t23 E))
noncomputable def p25 (s u : ℕ → ℝ) : ℝ := ((p24 s u) * (p24 s u))
theorem t25 (E : Eqs s u f) : f 25 = (p25 s u) := (mul_of (r25 E) (t24 E) (t24 E))
noncomputable def p26 (s u : ℕ → ℝ) : ℝ := ((p25 s u) * (p25 s u))
theorem t26 (E : Eqs s u f) : f 26 = (p26 s u) := (mul_of (r26 E) (t25 E) (t25 E))
noncomputable def p27 (s u : ℕ → ℝ) : ℝ := ((p26 s u) * (p26 s u))
theorem t27 (E : Eqs s u f) : f 27 = (p27 s u) := (mul_of (r27 E) (t26 E) (t26 E))
theorem e4 (x0 x1 : ℝ) : (x0 * ((((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))))) * ((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))))) * (((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))))) * ((((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))) * (((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))))) * ((((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))) * (((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹))) * ((((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)) * (((1:ℝ) + x1) * (((1:ℝ) - x1)⁻¹)))))))))) = (x0 * ((((((((((1:ℝ) + x1) / ((1:ℝ) - x1)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2)) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c1 s u) := ((mul_of (r29 E) (l10 E) (mul_of (r28 E) (t27 E) (t27 E))).trans (e4 (u 6) (Real.tanh ((1/256:ℝ) * ((-(u 3)) * (u 4))))))
theorem t32 (E : Eqs s u f) : f 32 = (max (u 7) (c1 s u)) := ((max_sel (r32 E) (n31 E) (sub_of (r30 E) (l11 E) (t29 E)) (l11 E) (t29 E)))
theorem t35 (E : Eqs s u f) : f 35 = (Real.tanh ((1/256:ℝ) * ((u 3) * (u 4)))) := (tanh_of (r35 E) (mul_of (r34 E) (n13 E) (t33 E)))
noncomputable def p39 (s u : ℕ → ℝ) : ℝ := (((1:ℝ) + (Real.tanh ((1/256:ℝ) * ((u 3) * (u 4))))) * (((1:ℝ) - (Real.tanh ((1/256:ℝ) * ((u 3) * (u 4)))))⁻¹))
theorem t39 (E : Eqs s u f) : f 39 = (p39 s u) := (mul_of (r39 E) (add_of (r36 E) (n12 E) (t35 E)) (rcp_of (r38 E) (sub_of (r37 E) (n12 E) (t35 E))))
noncomputable def p40 (s u : ℕ → ℝ) : ℝ := ((p39 s u) * (p39 s u))
theorem t40 (E : Eqs s u f) : f 40 = (p40 s u) := (mul_of (r40 E) (t39 E) (t39 E))
noncomputable def p41 (s u : ℕ → ℝ) : ℝ := ((p40 s u) * (p40 s u))
theorem t41 (E : Eqs s u f) : f 41 = (p41 s u) := (mul_of (r41 E) (t40 E) (t40 E))
noncomputable def p42 (s u : ℕ → ℝ) : ℝ := ((p41 s u) * (p41 s u))
theorem t42 (E : Eqs s u f) : f 42 = (p42 s u) := (mul_of (r42 E) (t41 E) (t41 E))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((p42 s u) * (p42 s u))
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (mul_of (r43 E) (t42 E) (t42 E))
noncomputable def p44 (s u : ℕ → ℝ) : ℝ := ((p43 s u) * (p43 s u))
theorem t44 (E : Eqs s u f) : f 44 = (p44 s u) := (mul_of (r44 E) (t43 E) (t43 E))
noncomputable def p45 (s u : ℕ → ℝ) : ℝ := ((p44 s u) * (p44 s u))
theorem t45 (E : Eqs s u f) : f 45 = (p45 s u) := (mul_of (r45 E) (t44 E) (t44 E))
theorem t47 (E : Eqs s u f) : f 47 = (c0 s u) := ((mul_of (r47 E) (l10 E) (mul_of (r46 E) (t45 E) (t45 E))).trans (e4 (u 6) (Real.tanh ((1/256:ℝ) * ((u 3) * (u 4))))))
theorem t49 (E : Eqs s u f) : f 49 = (c2 s u) := ((min_sel (r49 E) (n31 E) (sub_of (r48 E) (t32 E) (t47 E)) (t47 E) (t32 E)))
theorem t51 (E : Eqs s u f) : f 51 = (c3 s u) := (mul_of (r51 E) (l5 E) (sub_of (r50 E) (t49 E) (l10 E)))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2 - (x0 * x3)) * (x4⁻¹)))) = (x0 + (x1 * ((x2 - (x3 * x0)) / x4))) := by field_identity
theorem t57 (E : Eqs s u f) : f 57 = (c4 s u) := ((add_of (r57 E) (l0 E) (mul_of (r56 E) (l9 E) (mul_of (r55 E) (sub_of (r53 E) (t51 E) (mul_of (r52 E) (l0 E) (l6 E))) (rcp_of (r54 E) (l4 E))))).trans (e5 (s 0) (u 5) (c3 s u) (u 2) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 138 = (c4 s u) := (pick_yes (r138 E) (valid E) h).trans (t57 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 138 = (s 0) := (pick_no (r138 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 3 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 139 = (c5 s u) := (pick_yes (r139 E) (valid E) h).trans (t49 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 139 = (s 1) := (pick_no (r139 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 3 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 140 = (c6 s u) := (pick_yes (r140 E) (valid E) h).trans (t51 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 140 = (s 2) := (pick_no (r140 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 3 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 141 = (0:ℝ) := (pick_yes (r141 E) (valid E) h).trans (n31 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 141 = (1:ℝ) := (pick_no (r141 E) (valid E) h).trans (n12 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 3 then 1 else s 3 := (w3 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 42162346390971959376965967075499300384403456 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem e6 (x0 : ℝ) (h0 : (-1:ℝ) < x0) (h1 : x0 < (1:ℝ)) : (0:ℝ) < ((1:ℝ) - x0) := by nlinarith [mul_nonneg (sub_nonneg.2 (le_of_lt h0)) (sub_nonneg.2 (le_of_lt h0)), mul_nonneg (sub_nonneg.2 (le_of_lt h0)) (sub_nonneg.2 (le_of_lt h1)), mul_nonneg (sub_nonneg.2 (le_of_lt h1)) (sub_nonneg.2 (le_of_lt h1)), sq_nonneg (x0 * x0)]
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 288230376151707648 k = true → prog.defR s u k := closed_sound (C := 288230376151707648) (K := []) (N := [4, 19, 37]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l4 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.1.2.2.1))) (And.intro (ne_of (sub_of (r19 (eqs s u)) (n12 (eqs s u)) (t17 (eqs s u))) (LT.lt.ne' (e6 (Real.tanh ((1/256:ℝ) * ((-(u 3)) * (u 4)))) (Real.neg_one_lt_tanh ((1/256:ℝ) * ((-(u 3)) * (u 4)))) (Real.tanh_lt_one ((1/256:ℝ) * ((-(u 3)) * (u 4))))))) (And.intro (ne_of (sub_of (r37 (eqs s u)) (n12 (eqs s u)) (t35 (eqs s u))) (LT.lt.ne' (e6 (Real.tanh ((1/256:ℝ) * ((u 3) * (u 4)))) (Real.neg_one_lt_tanh ((1/256:ℝ) * ((u 3) * (u 4)))) (Real.tanh_lt_one ((1/256:ℝ) * ((u 3) * (u 4))))))) trivial))) trivial
theorem V0 (h : Valid s u) : prog.defR s u 57 := dV h 57 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 126) (c := .gt) (a := 137) (b := 31) (x := 57) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 137 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 49 := dV h 49 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 127) (c := .gt) (a := 137) (b := 31) (x := 49) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 137 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 51 := dV h 51 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 128) (c := .gt) (a := 137) (b := 31) (x := 51) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 137 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 141 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 4 8 3 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 3 then 1 else s j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 4 8 3 Valid next := judged

#print axioms verdict
