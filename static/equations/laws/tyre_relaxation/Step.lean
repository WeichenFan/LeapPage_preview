import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract tyre_relaxation, SHA-256 024d355a64815fb976b08ebf3d88df1382afc65a67138d2be0836c4b25431ca0. `s j` are the states, `u k` the inputs:
(s 0) u_def
(s 1) saturated_slip
(s 2) Fx
(s 3) tau_wheel
(s 4) invalid
(u 0) R_w
(u 1) sigma_x
(u 2) C_long
(u 3) mu
(u 4) dt
(u 5) w_wheel
(u 6) vx
(u 7) Fz
-/

/-- v_slip -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 0) * (u 5)) - (u 6))
/-- F_max -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 3) * (u 7))
/-- next.u_def -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 4) * ((c0 s u) - (((abs (u 6)) * (s 0)) / (u 1)))))
/-- next.Fx -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((c1 s u) * (Real.tanh (((u 2) * (c2 s u)) / ((c1 s u) * (u 1)))))
/-- next.tau_wheel -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((-(u 0)) * (c3 s u))
/-- next.saturated_slip -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (sel (((((2:ℝ) * (u 3)) * (u 7)) * (u 1)) ≤ ((u 2) * (abs (c2 s u)))) (1:ℝ) (s 1))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-5:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (5:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1:ℝ)) ∧ ((1/50:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2:ℝ)) ∧ ((1/200:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (2:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((10:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1000000:ℝ)) ∧ ((1/20:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (2:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/2:ℝ)) ∧ ((-500:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (500:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((-100:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (100:ℝ)) ∧ ((1:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (100000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ)) ∧ (((u 4) * (abs (u 6))) ≤ (u 1))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c2 s u), (c5 s u), (c3 s u), (c4 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 8, [
    .bin .mul 5 10,
    .bin .sub 13 11,
    .una .abs 11,
    .bin .mul 0 15,
    .una .rcp 6,
    .bin .mul 16 17,
    .bin .sub 14 18,
    .bin .mul 9 19,
    .bin .add 0 20,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4014000000000000 (5) 1,
    .lit 0xc014000000000000 (-5) 1,
    .bin .sub 25 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 26 27 23 27,
    .bin .sub 23 28,
    .bin .sub 0 24,
    .ite .gt 30 27 27 29,
    .una .neg 1,
    .ite .gt 32 27 23 27,
    .bin .sub 23 33,
    .bin .sub 1 23,
    .ite .gt 35 27 27 34,
    .ite .gt 31 27 36 27,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 38 5,
    .ite .gt 39 27 23 27,
    .bin .sub 23 40,
    .bin .sub 5 22,
    .ite .gt 42 27 27 41,
    .ite .gt 37 27 43 27,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 45 6,
    .ite .gt 46 27 23 27,
    .bin .sub 23 47,
    .bin .sub 6 22,
    .ite .gt 49 27 27 48,
    .ite .gt 44 27 50 27,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 52 7,
    .ite .gt 53 27 23 27,
    .bin .sub 23 54,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 7 56,
    .ite .gt 57 27 27 55,
    .ite .gt 51 27 58 27,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 60 8,
    .ite .gt 61 27 23 27,
    .bin .sub 23 62,
    .bin .sub 8 22,
    .ite .gt 64 27 27 63,
    .ite .gt 59 27 65 27,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 67 9,
    .ite .gt 68 27 23 27,
    .bin .sub 23 69,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 9 71,
    .ite .gt 72 27 27 70,
    .ite .gt 66 27 73 27,
    .lit 0x407f400000000000 (500) 1,
    .lit 0xc07f400000000000 (-500) 1,
    .bin .sub 76 10,
    .ite .gt 77 27 23 27,
    .bin .sub 23 78,
    .bin .sub 10 75,
    .ite .gt 80 27 27 79,
    .ite .gt 74 27 81 27,
    .lit 0x4059000000000000 (100) 1,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 84 11,
    .ite .gt 85 27 23 27,
    .bin .sub 23 86,
    .bin .sub 11 83,
    .ite .gt 88 27 27 87,
    .ite .gt 82 27 89 27,
    .bin .sub 23 12,
    .ite .gt 91 27 23 27,
    .bin .sub 23 92,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 12 94,
    .ite .gt 95 27 27 93,
    .ite .gt 90 27 96 27,
    .bin .mul 9 15,
    .bin .sub 98 6,
    .ite .gt 99 27 27 97,
    .una .abs 0,
    .una .abs 1,
    .bin .add 101 102,
    .una .abs 4,
    .bin .add 103 104,
    .una .abs 5,
    .bin .add 105 106,
    .una .abs 6,
    .bin .add 107 108,
    .una .abs 7,
    .bin .add 109 110,
    .una .abs 8,
    .bin .add 111 112,
    .una .abs 9,
    .bin .add 113 114,
    .una .abs 10,
    .bin .add 115 116,
    .bin .add 15 117,
    .una .abs 12,
    .bin .add 118 119,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 121 120,
    .ite .gt 122 27 23 27,
    .una .neg 4,
    .ite .gt 124 27 27 123,
    .ite .gt 4 27 27 125,
    .ite .gt 126 27 100 27,
    .ite .gt 127 27 21 0,
    .bin .mul 8 22,
    .bin .mul 12 129,
    .bin .mul 6 130,
    .una .abs 21,
    .bin .mul 7 132,
    .bin .sub 131 133,
    .ite .gt 134 27 1 23,
    .ite .gt 127 27 135 1,
    .bin .mul 8 12,
    .bin .mul 7 21,
    .bin .mul 6 137,
    .una .rcp 139,
    .bin .mul 138 140,
    .una .tanh 141,
    .bin .mul 137 142,
    .ite .gt 127 27 143 2,
    .una .neg 5,
    .bin .mul 143 145,
    .ite .gt 127 27 146 3,
    .ite .gt 127 27 27 23,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [128, 136, 144, 147, 148], [⟨.ge, 0, 25⟩, ⟨.le, 0, 24⟩, ⟨.ge, 1, 27⟩, ⟨.le, 1, 23⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 27⟩, ⟨.ge, 5, 149⟩, ⟨.le, 5, 22⟩, ⟨.ge, 6, 150⟩, ⟨.le, 6, 22⟩, ⟨.ge, 7, 52⟩, ⟨.le, 7, 56⟩, ⟨.ge, 8, 151⟩, ⟨.le, 8, 22⟩, ⟨.ge, 9, 152⟩, ⟨.le, 9, 71⟩, ⟨.ge, 10, 76⟩, ⟨.le, 10, 75⟩, ⟨.ge, 11, 84⟩, ⟨.le, 11, 83⟩, ⟨.ge, 12, 23⟩, ⟨.le, 12, 94⟩]⟩

def B0 : List Node := [.bin .mul 5 10, .bin .sub 13 11, .una .abs 11, .bin .mul 0 15, .una .rcp 6, .bin .mul 16 17, .bin .sub 14 18, .bin .mul 9 19, .bin .add 0 20, .lit 0x4000000000000000 (2) 1, .lit 0x3ff0000000000000 (1) 1, .lit 0x4014000000000000 (5) 1, .lit 0xc014000000000000 (-5) 1, .bin .sub 25 0, .lit 0x0000000000000000 (0) 1, .ite .gt 26 27 23 27, .bin .sub 23 28, .bin .sub 0 24, .ite .gt 30 27 27 29, .una .neg 1, .ite .gt 32 27 23 27, .bin .sub 23 33, .bin .sub 1 23, .ite .gt 35 27 27 34, .ite .gt 31 27 36 27]
def B1 : List Node := [.lit 0x3f947ae147ae147b (1) 50, .bin .sub 38 5, .ite .gt 39 27 23 27, .bin .sub 23 40, .bin .sub 5 22, .ite .gt 42 27 27 41, .ite .gt 37 27 43 27, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 45 6, .ite .gt 46 27 23 27, .bin .sub 23 47, .bin .sub 6 22, .ite .gt 49 27 27 48, .ite .gt 44 27 50 27, .lit 0x4024000000000000 (10) 1, .bin .sub 52 7, .ite .gt 53 27 23 27, .bin .sub 23 54, .lit 0x412e848000000000 (1000000) 1, .bin .sub 7 56, .ite .gt 57 27 27 55, .ite .gt 51 27 58 27, .lit 0x3fa999999999999a (1) 20, .bin .sub 60 8, .ite .gt 61 27 23 27]
def B2 : List Node := [.bin .sub 23 62, .bin .sub 8 22, .ite .gt 64 27 27 63, .ite .gt 59 27 65 27, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 67 9, .ite .gt 68 27 23 27, .bin .sub 23 69, .lit 0x3fe0000000000000 (1) 2, .bin .sub 9 71, .ite .gt 72 27 27 70, .ite .gt 66 27 73 27, .lit 0x407f400000000000 (500) 1, .lit 0xc07f400000000000 (-500) 1, .bin .sub 76 10, .ite .gt 77 27 23 27, .bin .sub 23 78, .bin .sub 10 75, .ite .gt 80 27 27 79, .ite .gt 74 27 81 27, .lit 0x4059000000000000 (100) 1, .lit 0xc059000000000000 (-100) 1, .bin .sub 84 11, .ite .gt 85 27 23 27, .bin .sub 23 86]
def B3 : List Node := [.bin .sub 11 83, .ite .gt 88 27 27 87, .ite .gt 82 27 89 27, .bin .sub 23 12, .ite .gt 91 27 23 27, .bin .sub 23 92, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 12 94, .ite .gt 95 27 27 93, .ite .gt 90 27 96 27, .bin .mul 9 15, .bin .sub 98 6, .ite .gt 99 27 27 97, .una .abs 0, .una .abs 1, .bin .add 101 102, .una .abs 4, .bin .add 103 104, .una .abs 5, .bin .add 105 106, .una .abs 6, .bin .add 107 108, .una .abs 7, .bin .add 109 110, .una .abs 8]
def B4 : List Node := [.bin .add 111 112, .una .abs 9, .bin .add 113 114, .una .abs 10, .bin .add 115 116, .bin .add 15 117, .una .abs 12, .bin .add 118 119, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 121 120, .ite .gt 122 27 23 27, .una .neg 4, .ite .gt 124 27 27 123, .ite .gt 4 27 27 125, .ite .gt 126 27 100 27, .ite .gt 127 27 21 0, .bin .mul 8 22, .bin .mul 12 129, .bin .mul 6 130, .una .abs 21, .bin .mul 7 132, .bin .sub 131 133, .ite .gt 134 27 1 23, .ite .gt 127 27 135 1, .bin .mul 8 12]
def B5 : List Node := [.bin .mul 7 21, .bin .mul 6 137, .una .rcp 139, .bin .mul 138 140, .una .tanh 141, .bin .mul 137 142, .ite .gt 127 27 143 2, .una .neg 5, .bin .mul 143 145, .ite .gt 127 27 146 3, .ite .gt 127 27 27 23, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
def T5 : List Node := B5
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 5, f k = s k
  input : ∀ k < 8, f (5 + k) = u k
  rows : Rows f T0 13
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 13 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 13 ∧ Rows f T1 38 := rows_append B0 T1 13 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 38 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 38 ∧ Rows f T2 63 := rows_append B1 T2 38 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 63 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 63 ∧ Rows f T3 88 := rows_append B2 T3 63 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 88 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 88 ∧ Rows f T4 113 := rows_append B3 T4 88 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 113 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 113 ∧ Rows f T5 138 := rows_append B4 T5 113 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 138 := (k4 E).2
theorem S0 (E : Eqs s u f) : f 13 = f 5 * f 10 ∧ f 14 = f 13 - f 11 ∧ f 15 = |f 11| ∧ f 16 = f 0 * f 15 ∧ f 17 = (f 6)⁻¹ ∧ f 18 = f 16 * f 17 ∧ f 19 = f 14 - f 18 ∧ f 20 = f 9 * f 19 ∧ f 21 = f 0 + f 20 ∧ f 22 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 24 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 25 = (((-5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = f 25 - f 0 ∧ f 27 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 28 = sel (f 27 < f 26) (f 23) (f 27) ∧ f 29 = f 23 - f 28 ∧ f 30 = f 0 - f 24 ∧ f 31 = sel (f 27 < f 30) (f 27) (f 29) ∧ f 32 = -f 1 ∧ f 33 = sel (f 27 < f 32) (f 23) (f 27) ∧ f 34 = f 23 - f 33 ∧ f 35 = f 1 - f 23 ∧ f 36 = sel (f 27 < f 35) (f 27) (f 34) ∧ f 37 = sel (f 27 < f 31) (f 36) (f 27) ∧ True := (k0 E).1
theorem r13 (E : Eqs s u f) : f 13 = f 5 * f 10 := (S0 E).1
theorem r14 (E : Eqs s u f) : f 14 = f 13 - f 11 := (S0 E).2.1
theorem r15 (E : Eqs s u f) : f 15 = |f 11| := (S0 E).2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 0 * f 15 := (S0 E).2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (f 6)⁻¹ := (S0 E).2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 16 * f 17 := (S0 E).2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 14 - f 18 := (S0 E).2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 9 * f 19 := (S0 E).2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 0 + f 20 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((-5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 27 < f 26) (f 23) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 23 - f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 0 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 27 < f 30) (f 27) (f 29) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = -f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 27 < f 32) (f 23) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 23 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 1 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 27 < f 35) (f 27) (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 27 < f 31) (f 36) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 38 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 39 = f 38 - f 5 ∧ f 40 = sel (f 27 < f 39) (f 23) (f 27) ∧ f 41 = f 23 - f 40 ∧ f 42 = f 5 - f 22 ∧ f 43 = sel (f 27 < f 42) (f 27) (f 41) ∧ f 44 = sel (f 27 < f 37) (f 43) (f 27) ∧ f 45 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 46 = f 45 - f 6 ∧ f 47 = sel (f 27 < f 46) (f 23) (f 27) ∧ f 48 = f 23 - f 47 ∧ f 49 = f 6 - f 22 ∧ f 50 = sel (f 27 < f 49) (f 27) (f 48) ∧ f 51 = sel (f 27 < f 44) (f 50) (f 27) ∧ f 52 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 53 = f 52 - f 7 ∧ f 54 = sel (f 27 < f 53) (f 23) (f 27) ∧ f 55 = f 23 - f 54 ∧ f 56 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 57 = f 7 - f 56 ∧ f 58 = sel (f 27 < f 57) (f 27) (f 55) ∧ f 59 = sel (f 27 < f 51) (f 58) (f 27) ∧ f 60 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 61 = f 60 - f 8 ∧ f 62 = sel (f 27 < f 61) (f 23) (f 27) ∧ True := (k1 E).1
theorem r38 (E : Eqs s u f) : f 38 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S1 E).1
theorem r39 (E : Eqs s u f) : f 39 = f 38 - f 5 := (S1 E).2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 27 < f 39) (f 23) (f 27) := (S1 E).2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 23 - f 40 := (S1 E).2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 5 - f 22 := (S1 E).2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 27 < f 42) (f 27) (f 41) := (S1 E).2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 27 < f 37) (f 43) (f 27) := (S1 E).2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 45 - f 6 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 27 < f 46) (f 23) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 23 - f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 6 - f 22 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 27 < f 49) (f 27) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 27 < f 44) (f 50) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 52 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 27 < f 53) (f 23) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 23 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 7 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 27 < f 57) (f 27) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 27 < f 51) (f 58) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 60 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 27 < f 61) (f 23) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 63 = f 23 - f 62 ∧ f 64 = f 8 - f 22 ∧ f 65 = sel (f 27 < f 64) (f 27) (f 63) ∧ f 66 = sel (f 27 < f 59) (f 65) (f 27) ∧ f 67 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 68 = f 67 - f 9 ∧ f 69 = sel (f 27 < f 68) (f 23) (f 27) ∧ f 70 = f 23 - f 69 ∧ f 71 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 72 = f 9 - f 71 ∧ f 73 = sel (f 27 < f 72) (f 27) (f 70) ∧ f 74 = sel (f 27 < f 66) (f 73) (f 27) ∧ f 75 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 76 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = f 76 - f 10 ∧ f 78 = sel (f 27 < f 77) (f 23) (f 27) ∧ f 79 = f 23 - f 78 ∧ f 80 = f 10 - f 75 ∧ f 81 = sel (f 27 < f 80) (f 27) (f 79) ∧ f 82 = sel (f 27 < f 74) (f 81) (f 27) ∧ f 83 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 85 = f 84 - f 11 ∧ f 86 = sel (f 27 < f 85) (f 23) (f 27) ∧ f 87 = f 23 - f 86 ∧ True := (k2 E).1
theorem r63 (E : Eqs s u f) : f 63 = f 23 - f 62 := (S2 E).1
theorem r64 (E : Eqs s u f) : f 64 = f 8 - f 22 := (S2 E).2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 27 < f 64) (f 27) (f 63) := (S2 E).2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 27 < f 59) (f 65) (f 27) := (S2 E).2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 67 - f 9 := (S2 E).2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 27 < f 68) (f 23) (f 27) := (S2 E).2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 23 - f 69 := (S2 E).2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 9 - f 71 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 27 < f 72) (f 27) (f 70) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 27 < f 66) (f 73) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 76 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 27 < f 77) (f 23) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 23 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 10 - f 75 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 27 < f 80) (f 27) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 27 < f 74) (f 81) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 84 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 27 < f 85) (f 23) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 23 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 88 = f 11 - f 83 ∧ f 89 = sel (f 27 < f 88) (f 27) (f 87) ∧ f 90 = sel (f 27 < f 82) (f 89) (f 27) ∧ f 91 = f 23 - f 12 ∧ f 92 = sel (f 27 < f 91) (f 23) (f 27) ∧ f 93 = f 23 - f 92 ∧ f 94 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 95 = f 12 - f 94 ∧ f 96 = sel (f 27 < f 95) (f 27) (f 93) ∧ f 97 = sel (f 27 < f 90) (f 96) (f 27) ∧ f 98 = f 9 * f 15 ∧ f 99 = f 98 - f 6 ∧ f 100 = sel (f 27 < f 99) (f 27) (f 97) ∧ f 101 = |f 0| ∧ f 102 = |f 1| ∧ f 103 = f 101 + f 102 ∧ f 104 = |f 4| ∧ f 105 = f 103 + f 104 ∧ f 106 = |f 5| ∧ f 107 = f 105 + f 106 ∧ f 108 = |f 6| ∧ f 109 = f 107 + f 108 ∧ f 110 = |f 7| ∧ f 111 = f 109 + f 110 ∧ f 112 = |f 8| ∧ True := (k3 E).1
theorem r88 (E : Eqs s u f) : f 88 = f 11 - f 83 := (S3 E).1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 27 < f 88) (f 27) (f 87) := (S3 E).2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 27 < f 82) (f 89) (f 27) := (S3 E).2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 23 - f 12 := (S3 E).2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 27 < f 91) (f 23) (f 27) := (S3 E).2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 23 - f 92 := (S3 E).2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 12 - f 94 := (S3 E).2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 27 < f 95) (f 27) (f 93) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 27 < f 90) (f 96) (f 27) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 9 * f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 98 - f 6 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 27 < f 99) (f 27) (f 97) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = |f 0| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = |f 1| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 101 + f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = |f 4| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 103 + f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = |f 5| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 105 + f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = |f 6| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 107 + f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = |f 7| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 109 + f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = |f 8| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 113 = f 111 + f 112 ∧ f 114 = |f 9| ∧ f 115 = f 113 + f 114 ∧ f 116 = |f 10| ∧ f 117 = f 115 + f 116 ∧ f 118 = f 15 + f 117 ∧ f 119 = |f 12| ∧ f 120 = f 118 + f 119 ∧ f 121 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 122 = f 121 - f 120 ∧ f 123 = sel (f 27 < f 122) (f 23) (f 27) ∧ f 124 = -f 4 ∧ f 125 = sel (f 27 < f 124) (f 27) (f 123) ∧ f 126 = sel (f 27 < f 4) (f 27) (f 125) ∧ f 127 = sel (f 27 < f 126) (f 100) (f 27) ∧ f 128 = sel (f 27 < f 127) (f 21) (f 0) ∧ f 129 = f 8 * f 22 ∧ f 130 = f 12 * f 129 ∧ f 131 = f 6 * f 130 ∧ f 132 = |f 21| ∧ f 133 = f 7 * f 132 ∧ f 134 = f 131 - f 133 ∧ f 135 = sel (f 27 < f 134) (f 1) (f 23) ∧ f 136 = sel (f 27 < f 127) (f 135) (f 1) ∧ f 137 = f 8 * f 12 ∧ True := (k4 E).1
theorem r113 (E : Eqs s u f) : f 113 = f 111 + f 112 := (S4 E).1
theorem r114 (E : Eqs s u f) : f 114 = |f 9| := (S4 E).2.1
theorem r115 (E : Eqs s u f) : f 115 = f 113 + f 114 := (S4 E).2.2.1
theorem r116 (E : Eqs s u f) : f 116 = |f 10| := (S4 E).2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 115 + f 116 := (S4 E).2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 15 + f 117 := (S4 E).2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = |f 12| := (S4 E).2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 118 + f 119 := (S4 E).2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 121 - f 120 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 27 < f 122) (f 23) (f 27) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = -f 4 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 27 < f 124) (f 27) (f 123) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 27 < f 4) (f 27) (f 125) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 27 < f 126) (f 100) (f 27) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 27 < f 127) (f 21) (f 0) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 8 * f 22 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 12 * f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 6 * f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = |f 21| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 7 * f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 131 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 27 < f 134) (f 1) (f 23) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 27 < f 127) (f 135) (f 1) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 8 * f 12 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 138 = f 7 * f 21 ∧ f 139 = f 6 * f 137 ∧ f 140 = (f 139)⁻¹ ∧ f 141 = f 138 * f 140 ∧ f 142 = Real.tanh (f 141) ∧ f 143 = f 137 * f 142 ∧ f 144 = sel (f 27 < f 127) (f 143) (f 2) ∧ f 145 = -f 5 ∧ f 146 = f 143 * f 145 ∧ f 147 = sel (f 27 < f 127) (f 146) (f 3) ∧ f 148 = sel (f 27 < f 127) (f 27) (f 23) ∧ f 149 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 150 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 151 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 152 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a5 E
theorem r138 (E : Eqs s u f) : f 138 = f 7 * f 21 := (S5 E).1
theorem r139 (E : Eqs s u f) : f 139 = f 6 * f 137 := (S5 E).2.1
theorem r140 (E : Eqs s u f) : f 140 = (f 139)⁻¹ := (S5 E).2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 138 * f 140 := (S5 E).2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = Real.tanh (f 141) := (S5 E).2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 137 * f 142 := (S5 E).2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 27 < f 127) (f 143) (f 2) := (S5 E).2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = -f 5 := (S5 E).2.2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 143 * f 145 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 27 < f 127) (f 146) (f 3) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 27 < f 127) (f 27) (f 23) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 0) := E.input 0 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 1) := E.input 1 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 2) := E.input 2 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 3) := E.input 3 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 4) := E.input 4 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 5) := E.input 5 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 6) := E.input 6 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 7) := E.input 7 (by decide)
theorem n22 (E : Eqs s u f) : f 22 = (2:ℝ) := lit_of (r22 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (1:ℝ) := lit_of (r23 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (5:ℝ) := lit_of (r24 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (-5:ℝ) := lit_of (r25 E) (by norm_num)
theorem n27 (E : Eqs s u f) : f 27 = (0:ℝ) := lit_of (r27 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (1/50:ℝ) := lit_of (r38 E) (by norm_num)
theorem n45 (E : Eqs s u f) : f 45 = (1/200:ℝ) := lit_of (r45 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (10:ℝ) := lit_of (r52 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (1000000:ℝ) := lit_of (r56 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (1/20:ℝ) := lit_of (r60 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (1/100000:ℝ) := lit_of (r67 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (1/2:ℝ) := lit_of (r71 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (500:ℝ) := lit_of (r75 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (-500:ℝ) := lit_of (r76 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (100:ℝ) := lit_of (r83 E) (by norm_num)
theorem n84 (E : Eqs s u f) : f 84 = (-100:ℝ) := lit_of (r84 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (100000:ℝ) := lit_of (r94 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r121 E) (by norm_num)
theorem n149 (E : Eqs s u f) : f 149 = (5764607523034235/288230376151711744:ℝ) := lit_of (r149 E) (by norm_num)
theorem n150 (E : Eqs s u f) : f 150 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r150 E) (by norm_num)
theorem n151 (E : Eqs s u f) : f 151 = (3602879701896397/72057594037927936:ℝ) := lit_of (r151 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r152 E) (by norm_num)
def P28 (f : ℕ → ℝ) : Prop := (f 27 < f 26)
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_if (r28 E) (n23 E) (n27 E) Iff.rfl
def P29 (f : ℕ → ℝ) : Prop := ¬P28 f
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_not (r29 E) (n23 E) (b28 E)
def P31 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 30) ∧ P29 f
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_and_not (r31 E) Iff.rfl (n27 E) (b29 E)
def P33 (f : ℕ → ℝ) : Prop := (f 27 < f 32)
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_if (r33 E) (n23 E) (n27 E) Iff.rfl
def P34 (f : ℕ → ℝ) : Prop := ¬P33 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_not (r34 E) (n23 E) (b33 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 35) ∧ P34 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n27 E) (b34 E)
def P37 (f : ℕ → ℝ) : Prop := P31 f ∧ P36 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_and (r37 E) ((gt_zero (n27 E) rfl).trans (says_pos (b31 E))) (b36 E) (n27 E)
def P40 (f : ℕ → ℝ) : Prop := (f 27 < f 39)
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_if (r40 E) (n23 E) (n27 E) Iff.rfl
def P41 (f : ℕ → ℝ) : Prop := ¬P40 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_not (r41 E) (n23 E) (b40 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 42) ∧ P41 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n27 E) (b41 E)
def P44 (f : ℕ → ℝ) : Prop := P37 f ∧ P43 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and (r44 E) ((gt_zero (n27 E) rfl).trans (says_pos (b37 E))) (b43 E) (n27 E)
def P47 (f : ℕ → ℝ) : Prop := (f 27 < f 46)
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_if (r47 E) (n23 E) (n27 E) Iff.rfl
def P48 (f : ℕ → ℝ) : Prop := ¬P47 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_not (r48 E) (n23 E) (b47 E)
def P50 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 49) ∧ P48 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and_not (r50 E) Iff.rfl (n27 E) (b48 E)
def P51 (f : ℕ → ℝ) : Prop := P44 f ∧ P50 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and (r51 E) ((gt_zero (n27 E) rfl).trans (says_pos (b44 E))) (b50 E) (n27 E)
def P54 (f : ℕ → ℝ) : Prop := (f 27 < f 53)
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_if (r54 E) (n23 E) (n27 E) Iff.rfl
def P55 (f : ℕ → ℝ) : Prop := ¬P54 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_not (r55 E) (n23 E) (b54 E)
def P58 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 57) ∧ P55 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and_not (r58 E) Iff.rfl (n27 E) (b55 E)
def P59 (f : ℕ → ℝ) : Prop := P51 f ∧ P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and (r59 E) ((gt_zero (n27 E) rfl).trans (says_pos (b51 E))) (b58 E) (n27 E)
def P62 (f : ℕ → ℝ) : Prop := (f 27 < f 61)
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_if (r62 E) (n23 E) (n27 E) Iff.rfl
def P63 (f : ℕ → ℝ) : Prop := ¬P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_not (r63 E) (n23 E) (b62 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 64) ∧ P63 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n27 E) (b63 E)
def P66 (f : ℕ → ℝ) : Prop := P59 f ∧ P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and (r66 E) ((gt_zero (n27 E) rfl).trans (says_pos (b59 E))) (b65 E) (n27 E)
def P69 (f : ℕ → ℝ) : Prop := (f 27 < f 68)
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_if (r69 E) (n23 E) (n27 E) Iff.rfl
def P70 (f : ℕ → ℝ) : Prop := ¬P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_not (r70 E) (n23 E) (b69 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 72) ∧ P70 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n27 E) (b70 E)
def P74 (f : ℕ → ℝ) : Prop := P66 f ∧ P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and (r74 E) ((gt_zero (n27 E) rfl).trans (says_pos (b66 E))) (b73 E) (n27 E)
def P78 (f : ℕ → ℝ) : Prop := (f 27 < f 77)
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_if (r78 E) (n23 E) (n27 E) Iff.rfl
def P79 (f : ℕ → ℝ) : Prop := ¬P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_not (r79 E) (n23 E) (b78 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 80) ∧ P79 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n27 E) (b79 E)
def P82 (f : ℕ → ℝ) : Prop := P74 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n27 E) rfl).trans (says_pos (b74 E))) (b81 E) (n27 E)
def P86 (f : ℕ → ℝ) : Prop := (f 27 < f 85)
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_if (r86 E) (n23 E) (n27 E) Iff.rfl
def P87 (f : ℕ → ℝ) : Prop := ¬P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_not (r87 E) (n23 E) (b86 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 88) ∧ P87 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n27 E) (b87 E)
def P90 (f : ℕ → ℝ) : Prop := P82 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n27 E) rfl).trans (says_pos (b82 E))) (b89 E) (n27 E)
def P92 (f : ℕ → ℝ) : Prop := (f 27 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n23 E) (n27 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n23 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 95) ∧ P93 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and_not (r96 E) Iff.rfl (n27 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := P90 f ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and (r97 E) ((gt_zero (n27 E) rfl).trans (says_pos (b90 E))) (b96 E) (n27 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n27 E) (b97 E)
def P123 (f : ℕ → ℝ) : Prop := (f 27 < f 122)
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_if (r123 E) (n23 E) (n27 E) Iff.rfl
def P125 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 124) ∧ P123 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and_not (r125 E) Iff.rfl (n27 E) (b123 E)
def P126 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 4) ∧ P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and_not (r126 E) Iff.rfl (n27 E) (b125 E)
def P127 (f : ℕ → ℝ) : Prop := P126 f ∧ P100 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and (r127 E) ((gt_zero (n27 E) rfl).trans (says_pos (b126 E))) (b100 E) (n27 E)
def P148 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_unless (r148 E) (n27 E) (n23 E) ((gt_zero (n27 E) rfl).trans (says_pos (b127 E)))
theorem g0 (E : Eqs s u f) : ¬(f 27 < f 26) ↔ ((-5:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r26 E) (n25 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 27 < f 30) ↔ ((s 0) ≤ (5:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r30 E) (l0 E) (n24 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g2 (E : Eqs s u f) : ¬(f 27 < f 32) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((neg_of (r32 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 27 < f 35) ↔ ((s 1) ≤ (1:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r35 E) (l1 E) (n23 E))))
theorem g4 (E : Eqs s u f) : ¬(f 27 < f 39) ↔ ((1/50:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r39 E) (n38 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 27 < f 42) ↔ ((u 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r42 E) (l5 E) (n22 E))))
theorem g6 (E : Eqs s u f) : ¬(f 27 < f 46) ↔ ((1/200:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r46 E) (n45 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 27 < f 49) ↔ ((u 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r49 E) (l6 E) (n22 E))))
theorem g8 (E : Eqs s u f) : ¬(f 27 < f 53) ↔ ((10:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r53 E) (n52 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 27 < f 57) ↔ ((u 2) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r57 E) (l7 E) (n56 E))))
theorem g10 (E : Eqs s u f) : ¬(f 27 < f 61) ↔ ((1/20:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r61 E) (n60 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 27 < f 64) ↔ ((u 3) ≤ (2:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r64 E) (l8 E) (n22 E))))
theorem g12 (E : Eqs s u f) : ¬(f 27 < f 68) ↔ ((1/100000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r68 E) (n67 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 27 < f 72) ↔ ((u 4) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r72 E) (l9 E) (n71 E))))
theorem g14 (E : Eqs s u f) : ¬(f 27 < f 77) ↔ ((-500:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r77 E) (n76 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 27 < f 80) ↔ ((u 5) ≤ (500:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r80 E) (l10 E) (n75 E))))
theorem g16 (E : Eqs s u f) : ¬(f 27 < f 85) ↔ ((-100:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r85 E) (n84 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 27 < f 88) ↔ ((u 6) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r88 E) (l11 E) (n83 E))))
theorem g18 (E : Eqs s u f) : ¬(f 27 < f 91) ↔ ((1:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r91 E) (n23 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 27 < f 95) ↔ ((u 7) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r95 E) (l12 E) (n94 E))))
theorem g20 (E : Eqs s u f) : ¬(f 27 < f 124) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((neg_of (r124 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g21 (E : Eqs s u f) : ¬(f 27 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
theorem t15 (E : Eqs s u f) : f 15 = (abs (u 6)) := (abs_of (r15 E) (l11 E))
theorem g22 (E : Eqs s u f) : ¬(f 27 < f 99) ↔ (((u 4) * (abs (u 6))) ≤ (u 1)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r99 E) (mul_of (r98 E) (l9 E) (t15 E)) (l6 E))))
theorem m15 (E : Eqs s u f) (h : Valid s u) : f 15 ≤ (100:ℝ) := abs_le_of (r15 E) (l11 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m101 (E : Eqs s u f) (h : Valid s u) : f 101 ≤ (5:ℝ) := abs_le_of (r101 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m102 (E : Eqs s u f) (h : Valid s u) : f 102 ≤ (1:ℝ) := abs_le_of (r102 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m103 (E : Eqs s u f) (h : Valid s u) : f 103 ≤ (6:ℝ) := add_bound (r103 E) (m101 E h) (m102 E h) (by norm_num)
theorem m104 (E : Eqs s u f) (h : Valid s u) : f 104 ≤ (0:ℝ) := abs_le_of (r104 E) (l4 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m105 (E : Eqs s u f) (h : Valid s u) : f 105 ≤ (6:ℝ) := add_bound (r105 E) (m103 E h) (m104 E h) (by norm_num)
theorem m106 (E : Eqs s u f) (h : Valid s u) : f 106 ≤ (2:ℝ) := abs_le_of (r106 E) (l5 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m107 (E : Eqs s u f) (h : Valid s u) : f 107 ≤ (8:ℝ) := add_bound (r107 E) (m105 E h) (m106 E h) (by norm_num)
theorem m108 (E : Eqs s u f) (h : Valid s u) : f 108 ≤ (2:ℝ) := abs_le_of (r108 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m109 (E : Eqs s u f) (h : Valid s u) : f 109 ≤ (10:ℝ) := add_bound (r109 E) (m107 E h) (m108 E h) (by norm_num)
theorem m110 (E : Eqs s u f) (h : Valid s u) : f 110 ≤ (1000000:ℝ) := abs_le_of (r110 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m111 (E : Eqs s u f) (h : Valid s u) : f 111 ≤ (1000010:ℝ) := add_bound (r111 E) (m109 E h) (m110 E h) (by norm_num)
theorem m112 (E : Eqs s u f) (h : Valid s u) : f 112 ≤ (2:ℝ) := abs_le_of (r112 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m113 (E : Eqs s u f) (h : Valid s u) : f 113 ≤ (1000012:ℝ) := add_bound (r113 E) (m111 E h) (m112 E h) (by norm_num)
theorem m114 (E : Eqs s u f) (h : Valid s u) : f 114 ≤ (1/2:ℝ) := abs_le_of (r114 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m115 (E : Eqs s u f) (h : Valid s u) : f 115 ≤ (2000025/2:ℝ) := add_bound (r115 E) (m113 E h) (m114 E h) (by norm_num)
theorem m116 (E : Eqs s u f) (h : Valid s u) : f 116 ≤ (500:ℝ) := abs_le_of (r116 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m117 (E : Eqs s u f) (h : Valid s u) : f 117 ≤ (2001025/2:ℝ) := add_bound (r117 E) (m115 E h) (m116 E h) (by norm_num)
theorem m118 (E : Eqs s u f) (h : Valid s u) : f 118 ≤ (2001225/2:ℝ) := add_bound (r118 E) (m15 E h) (m117 E h) (by norm_num)
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (100000:ℝ) := abs_le_of (r119 E) (l12 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (2201225/2:ℝ) := add_bound (r120 E) (m118 E h) (m119 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P127 f) : Valid s u := by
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
  have q10 := q8.1
  have q11 := q8.2
  have q12 := q10.1
  have q13 := q10.2
  have q14 := q12.1
  have q15 := q12.2
  have q16 := q14.1
  have q17 := q14.2
  have q18 := q16.1
  have q19 := q16.2
  have q20 := q18.1
  have q21 := q18.2
  have q22 := q20.1
  have q23 := q20.2
  have q24 := q22.1
  have q25 := q22.2
  have q26 := q24.1
  have q27 := q24.2
  have q28 := q25.1
  have q29 := q25.2
  have q30 := q23.1
  have q31 := q23.2
  have q32 := q21.1
  have q33 := q21.2
  have q34 := q19.1
  have q35 := q19.2
  have q36 := q17.1
  have q37 := q17.2
  have q38 := q15.1
  have q39 := q15.2
  have q40 := q13.1
  have q41 := q13.2
  have q42 := q11.1
  have q43 := q11.2
  have q44 := q9.1
  have q45 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q27) (And.intro ((g1 E).1 q26) (And.intro ((g2 E).1 q29) (And.intro ((g3 E).1 q28) (And.intro ((g4 E).1 q31) (And.intro ((g5 E).1 q30) (And.intro ((g6 E).1 q33) ((g7 E).1 q32)))))))) (And.intro (And.intro ((g8 E).1 q35) (And.intro ((g9 E).1 q34) (And.intro ((g10 E).1 q37) (And.intro ((g11 E).1 q36) (And.intro ((g12 E).1 q39) (And.intro ((g13 E).1 q38) (And.intro ((g14 E).1 q41) ((g15 E).1 q40)))))))) (And.intro ((g16 E).1 q43) (And.intro ((g17 E).1 q42) (And.intro ((g18 E).1 q45) ((g19 E).1 q44)))))) (And.intro ((g20 E).1 q4) (And.intro ((g21 E).1 q2) ((g22 E).1 q6))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P127 f := by
  have v31 : P31 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v36 : P36 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v37 : P37 f := And.intro v31 v36
  have v43 : P43 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v44 : P44 f := And.intro v37 v43
  have v50 : P50 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v51 : P51 f := And.intro v44 v50
  have v58 : P58 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v59 : P59 f := And.intro v51 v58
  have v65 : P65 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v66 : P66 f := And.intro v59 v65
  have v73 : P73 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v74 : P74 f := And.intro v66 v73
  have v81 : P81 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v82 : P82 f := And.intro v74 v81
  have v89 : P89 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v90 : P90 f := And.intro v82 v89
  have v96 : P96 f := And.intro ((g19 E).2 h.1.2.2.2.2.2) ((g18 E).2 h.1.2.2.2.2.1)
  have v97 : P97 f := And.intro v90 v96
  have v100 : P100 f := And.intro ((g22 E).2 h.2.2.2) v97
  have v125 : P125 f := And.intro ((g20 E).2 h.2.1) ((gt_zero (n27 E) rfl).2 (fits (r122 E) (n121 E) (m120 E h) (by norm_num)))
  have v126 : P126 f := And.intro ((g21 E).2 h.2.2.1) v125
  have v127 : P127 f := And.intro v126 v100
  exact v127
theorem valid (E : Eqs s u f) : f 27 < f 127 ↔ Valid s u :=
  ((gt_zero (n27 E) rfl).trans (says_pos (b127 E))).trans ⟨back E, forth E⟩
theorem t14 (E : Eqs s u f) : f 14 = (c0 s u) := (sub_of (r14 E) (mul_of (r13 E) (l5 E) (l10 E)) (l11 E))
theorem e2 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * (x2 - ((x0 * x3) * (x4⁻¹))))) = (x0 + (x1 * (x2 - ((x3 * x0) / x4)))) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c2 s u) := ((add_of (r21 E) (l0 E) (mul_of (r20 E) (l9 E) (sub_of (r19 E) (t14 E) (mul_of (r18 E) (mul_of (r16 E) (l0 E) (t15 E)) (rcp_of (r17 E) (l6 E)))))).trans (e2 (s 0) (u 4) (c0 s u) (abs (u 6)) (u 1)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 128 = (c2 s u) := (pick_yes (r128 E) (valid E) h).trans (t21 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 128 = (s 0) := (pick_no (r128 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t132 (E : Eqs s u f) : f 132 = (abs (c2 s u)) := (abs_of (r132 E) (t21 E))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * (x1 * (x2 * (2:ℝ)))) - (x3 * x4)) = (((((2:ℝ) * x2) * x1) * x0) - (x3 * x4)) := by field_identity
theorem t135 (E : Eqs s u f) : f 135 = (c5 s u) := (unless_of (r135 E) ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((sub_of (r134 E) (mul_of (r131 E) (l6 E) (mul_of (r130 E) (l12 E) (mul_of (r129 E) (l8 E) (n22 E)))) (mul_of (r133 E) (l7 E) (t132 E))).trans (e3 (u 1) (u 7) (u 3) (u 2) (abs (c2 s u)))))) (l1 E) (n23 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 136 = (c5 s u) := (pick_yes (r136 E) (valid E) h).trans (t135 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 136 = (s 1) := (pick_no (r136 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t137 (E : Eqs s u f) : f 137 = (c1 s u) := (mul_of (r137 E) (l8 E) (l12 E))
theorem e4 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) * ((x2 * x3)⁻¹)) = ((x0 * x1) / (x3 * x2)) := by field_identity
theorem t142 (E : Eqs s u f) : f 142 = (Real.tanh (((u 2) * (c2 s u)) / ((c1 s u) * (u 1)))) := (tanh_of (r142 E) ((mul_of (r141 E) (mul_of (r138 E) (l7 E) (t21 E)) (rcp_of (r140 E) (mul_of (r139 E) (l6 E) (t137 E)))).trans (e4 (u 2) (c2 s u) (u 1) (c1 s u))))
theorem t143 (E : Eqs s u f) : f 143 = (c3 s u) := (mul_of (r143 E) (t137 E) (t142 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 144 = (c3 s u) := (pick_yes (r144 E) (valid E) h).trans (t143 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 144 = (s 2) := (pick_no (r144 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 : ℝ) : (x0 * (-x1)) = ((-x1) * x0) := by field_identity
theorem t146 (E : Eqs s u f) : f 146 = (c4 s u) := ((mul_of (r146 E) (t143 E) (neg_of (r145 E) (l5 E))).trans (e5 (c3 s u) (u 0)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 147 = (c4 s u) := (pick_yes (r147 E) (valid E) h).trans (t146 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 147 = (s 3) := (pick_no (r147 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 148 = (0:ℝ) := (pick_yes (r148 E) (valid E) h).trans (n27 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 148 = (1:ℝ) := (pick_no (r148 E) (valid E) h).trans (n23 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 11106647335963071741028205889393020833118674944 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 156017423539048759867176477259821134494294016 k = true → prog.defR s u k := closed_sound (C := 156017423539048759867176477259821134494294016) (K := []) (N := [6, 139]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l6 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) h.1.1.2.2.2.2.2.2.1))) (And.intro (ne_of (mul_of (r139 (eqs s u)) (l6 (eqs s u)) (t137 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) h.1.1.2.2.2.2.2.2.1) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1)))))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 21 := dV h 21 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 115) (c := .gt) (a := 127) (b := 27) (x := 21) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 127 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 135 := dV h 135 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 123) (c := .gt) (a := 127) (b := 27) (x := 135) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 127 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 143 := dV h 143 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 131) (c := .gt) (a := 127) (b := 27) (x := 143) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 127 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 146 := dV h 146 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 134) (c := .gt) (a := 127) (b := 27) (x := 146) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 127 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 148 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 5 8 4 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 4 then 1 else s j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 5 8 4 Valid next := judged

#print axioms verdict
