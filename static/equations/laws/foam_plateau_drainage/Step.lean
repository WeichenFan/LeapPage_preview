import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract foam_plateau_drainage, SHA-256 b3576fb823dea645080e67820f25cc98df4b64ea8fad93b7bcd82bf52bb21a6c. `s j` are the states, `u k` the inputs:
(s 0) m_foam
(s 1) m_drained
(s 2) quarter_drained
(s 3) eta_rel
(s 4) t_quarter
(s 5) f_drained
(s 6) invalid
(u 0) tau_zero
(u 1) c_int
(u 2) c_ent
(u 3) dt
(u 4) w_poly
(u 5) g_tilt
-/

/-- eta_r -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((1:ℝ) + ((u 1) * (u 4))) + ((u 2) * ((u 4) ^ 3)))
/-- tau_dr -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 0) * (c0 s u)) / (u 5))
/-- dm -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 3) * (s 0)) / ((c1 s u) + ((1/2:ℝ) * (u 3))))
/-- mf_next -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 0) - (c2 s u))
/-- md_next -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c2 s u))
/-- m_tot -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 0) + (s 1))
/-- f_dr -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((c4 s u) / (c5 s u))
/-- t_q -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((5753641449035617/20000000000000000:ℝ) * (c1 s u))
/-- next.m_foam -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.m_drained -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.eta_rel -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.t_quarter -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.f_drained -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.quarter_drained -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (sel (((c8 s u) + (c9 s u)) ≤ ((4:ℝ) * (c9 s u))) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (2:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((5:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (500:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (20000:ℝ)) ∧ ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (500000000000:ℝ)) ∧ ((1/100:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (200:ℝ)) ∧ ((0:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/500:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/10:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ ((u 3) ≤ (c1 s u)) ∧ ((c2 s u) ≤ ((s 0) - (1/1000:ℝ))) ∧ ((c2 s u) ≤ ((2:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c8 s u), (c9 s u), (c13 s u), (c10 s u), (c11 s u), (c12 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 6, [
    .bin .mul 0 10,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .mul 8 11,
    .bin .add 14 15,
    .bin .mul 11 11,
    .bin .mul 11 17,
    .bin .mul 9 18,
    .bin .add 16 19,
    .bin .mul 7 20,
    .una .rcp 12,
    .bin .mul 21 22,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 10 24,
    .bin .add 23 25,
    .una .rcp 26,
    .bin .mul 13 27,
    .bin .sub 0 28,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 30 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 31 32 14 32,
    .bin .sub 14 33,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 0 35,
    .ite .gt 36 32 32 34,
    .una .neg 1,
    .ite .gt 38 32 14 32,
    .bin .sub 14 39,
    .bin .sub 1 35,
    .ite .gt 41 32 32 40,
    .ite .gt 37 32 42 32,
    .una .neg 2,
    .ite .gt 44 32 14 32,
    .bin .sub 14 45,
    .bin .sub 2 14,
    .ite .gt 47 32 32 46,
    .ite .gt 43 32 48 32,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 50 7,
    .ite .gt 51 32 14 32,
    .bin .sub 14 52,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 7 54,
    .ite .gt 55 32 32 53,
    .ite .gt 49 32 56 32,
    .una .neg 8,
    .ite .gt 58 32 14 32,
    .bin .sub 14 59,
    .lit 0x40d3880000000000 (20000) 1,
    .bin .sub 8 61,
    .ite .gt 62 32 32 60,
    .ite .gt 57 32 63 32,
    .una .neg 9,
    .ite .gt 65 32 14 32,
    .bin .sub 14 66,
    .lit 0x425d1a94a2000000 (500000000000) 1,
    .bin .sub 9 68,
    .ite .gt 69 32 32 67,
    .ite .gt 64 32 70 32,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 72 10,
    .ite .gt 73 32 14 32,
    .bin .sub 14 74,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 10 76,
    .ite .gt 77 32 32 75,
    .ite .gt 71 32 78 32,
    .una .neg 11,
    .ite .gt 80 32 14 32,
    .bin .sub 14 81,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 11 83,
    .ite .gt 84 32 32 82,
    .ite .gt 79 32 85 32,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 87 12,
    .ite .gt 88 32 14 32,
    .bin .sub 14 89,
    .bin .sub 12 14,
    .ite .gt 91 32 32 90,
    .ite .gt 86 32 92 32,
    .bin .sub 10 23,
    .ite .gt 94 32 14 32,
    .bin .sub 14 95,
    .ite .gt 93 32 96 32,
    .bin .sub 0 30,
    .bin .sub 28 98,
    .ite .gt 99 32 14 32,
    .bin .sub 14 100,
    .ite .gt 97 32 101 32,
    .bin .sub 35 1,
    .bin .sub 28 103,
    .ite .gt 104 32 14 32,
    .bin .sub 14 105,
    .ite .gt 102 32 106 32,
    .una .abs 0,
    .una .abs 1,
    .bin .add 108 109,
    .una .abs 2,
    .bin .add 110 111,
    .una .abs 6,
    .bin .add 112 113,
    .una .abs 7,
    .bin .add 114 115,
    .una .abs 8,
    .bin .add 116 117,
    .una .abs 9,
    .bin .add 118 119,
    .una .abs 10,
    .bin .add 120 121,
    .una .abs 11,
    .bin .add 122 123,
    .una .abs 12,
    .bin .add 124 125,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 127 126,
    .ite .gt 128 32 14 32,
    .una .neg 6,
    .ite .gt 130 32 32 129,
    .ite .gt 6 32 32 131,
    .ite .gt 132 32 107 32,
    .ite .gt 133 32 29 0,
    .bin .add 1 28,
    .ite .gt 133 32 135 1,
    .bin .add 29 135,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 135 138,
    .bin .sub 137 139,
    .ite .gt 140 32 2 14,
    .ite .gt 133 32 141 2,
    .ite .gt 133 32 20 3,
    .lit 0x3fd269621134db91 (5753641449035617) 20000000000000000,
    .bin .mul 23 144,
    .ite .gt 133 32 145 4,
    .bin .add 0 1,
    .una .rcp 147,
    .bin .mul 135 148,
    .ite .gt 133 32 149 5,
    .ite .gt 133 32 32 14,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968],
  [134, 136, 142, 143, 146, 150, 151], [⟨.ge, 0, 152⟩, ⟨.le, 0, 35⟩, ⟨.ge, 1, 32⟩, ⟨.le, 1, 35⟩, ⟨.ge, 2, 32⟩, ⟨.le, 2, 14⟩, ⟨.ge, 6, 32⟩, ⟨.le, 6, 32⟩, ⟨.ge, 7, 50⟩, ⟨.le, 7, 54⟩, ⟨.ge, 8, 32⟩, ⟨.le, 8, 61⟩, ⟨.ge, 9, 32⟩, ⟨.le, 9, 68⟩, ⟨.ge, 10, 153⟩, ⟨.le, 10, 76⟩, ⟨.ge, 11, 32⟩, ⟨.le, 11, 154⟩, ⟨.ge, 12, 155⟩, ⟨.le, 12, 14⟩]⟩

def B0 : List Node := [.bin .mul 0 10, .lit 0x3ff0000000000000 (1) 1, .bin .mul 8 11, .bin .add 14 15, .bin .mul 11 11, .bin .mul 11 17, .bin .mul 9 18, .bin .add 16 19, .bin .mul 7 20, .una .rcp 12, .bin .mul 21 22, .lit 0x3fe0000000000000 (1) 2, .bin .mul 10 24, .bin .add 23 25, .una .rcp 26, .bin .mul 13 27, .bin .sub 0 28, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 30 0, .lit 0x0000000000000000 (0) 1, .ite .gt 31 32 14 32, .bin .sub 14 33, .lit 0x4000000000000000 (2) 1, .bin .sub 0 35, .ite .gt 36 32 32 34]
def B1 : List Node := [.una .neg 1, .ite .gt 38 32 14 32, .bin .sub 14 39, .bin .sub 1 35, .ite .gt 41 32 32 40, .ite .gt 37 32 42 32, .una .neg 2, .ite .gt 44 32 14 32, .bin .sub 14 45, .bin .sub 2 14, .ite .gt 47 32 32 46, .ite .gt 43 32 48 32, .lit 0x4014000000000000 (5) 1, .bin .sub 50 7, .ite .gt 51 32 14 32, .bin .sub 14 52, .lit 0x407f400000000000 (500) 1, .bin .sub 7 54, .ite .gt 55 32 32 53, .ite .gt 49 32 56 32, .una .neg 8, .ite .gt 58 32 14 32, .bin .sub 14 59, .lit 0x40d3880000000000 (20000) 1, .bin .sub 8 61]
def B2 : List Node := [.ite .gt 62 32 32 60, .ite .gt 57 32 63 32, .una .neg 9, .ite .gt 65 32 14 32, .bin .sub 14 66, .lit 0x425d1a94a2000000 (500000000000) 1, .bin .sub 9 68, .ite .gt 69 32 32 67, .ite .gt 64 32 70 32, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 72 10, .ite .gt 73 32 14 32, .bin .sub 14 74, .lit 0x4069000000000000 (200) 1, .bin .sub 10 76, .ite .gt 77 32 32 75, .ite .gt 71 32 78 32, .una .neg 11, .ite .gt 80 32 14 32, .bin .sub 14 81, .lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 11 83, .ite .gt 84 32 32 82, .ite .gt 79 32 85 32, .lit 0x3fb999999999999a (1) 10]
def B3 : List Node := [.bin .sub 87 12, .ite .gt 88 32 14 32, .bin .sub 14 89, .bin .sub 12 14, .ite .gt 91 32 32 90, .ite .gt 86 32 92 32, .bin .sub 10 23, .ite .gt 94 32 14 32, .bin .sub 14 95, .ite .gt 93 32 96 32, .bin .sub 0 30, .bin .sub 28 98, .ite .gt 99 32 14 32, .bin .sub 14 100, .ite .gt 97 32 101 32, .bin .sub 35 1, .bin .sub 28 103, .ite .gt 104 32 14 32, .bin .sub 14 105, .ite .gt 102 32 106 32, .una .abs 0, .una .abs 1, .bin .add 108 109, .una .abs 2, .bin .add 110 111]
def B4 : List Node := [.una .abs 6, .bin .add 112 113, .una .abs 7, .bin .add 114 115, .una .abs 8, .bin .add 116 117, .una .abs 9, .bin .add 118 119, .una .abs 10, .bin .add 120 121, .una .abs 11, .bin .add 122 123, .una .abs 12, .bin .add 124 125, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 127 126, .ite .gt 128 32 14 32, .una .neg 6, .ite .gt 130 32 32 129, .ite .gt 6 32 32 131, .ite .gt 132 32 107 32, .ite .gt 133 32 29 0, .bin .add 1 28, .ite .gt 133 32 135 1, .bin .add 29 135]
def B5 : List Node := [.lit 0x4010000000000000 (4) 1, .bin .mul 135 138, .bin .sub 137 139, .ite .gt 140 32 2 14, .ite .gt 133 32 141 2, .ite .gt 133 32 20 3, .lit 0x3fd269621134db91 (5753641449035617) 20000000000000000, .bin .mul 23 144, .ite .gt 133 32 145 4, .bin .add 0 1, .una .rcp 147, .bin .mul 135 148, .ite .gt 133 32 149 5, .ite .gt 133 32 32 14, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968]
def T5 : List Node := B5
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 7, f k = s k
  input : ∀ k < 6, f (7 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 13 = f 0 * f 10 ∧ f 14 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = f 8 * f 11 ∧ f 16 = f 14 + f 15 ∧ f 17 = f 11 * f 11 ∧ f 18 = f 11 * f 17 ∧ f 19 = f 9 * f 18 ∧ f 20 = f 16 + f 19 ∧ f 21 = f 7 * f 20 ∧ f 22 = (f 12)⁻¹ ∧ f 23 = f 21 * f 22 ∧ f 24 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 25 = f 10 * f 24 ∧ f 26 = f 23 + f 25 ∧ f 27 = (f 26)⁻¹ ∧ f 28 = f 13 * f 27 ∧ f 29 = f 0 - f 28 ∧ f 30 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 31 = f 30 - f 0 ∧ f 32 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 33 = sel (f 32 < f 31) (f 14) (f 32) ∧ f 34 = f 14 - f 33 ∧ f 35 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 36 = f 0 - f 35 ∧ f 37 = sel (f 32 < f 36) (f 32) (f 34) ∧ True := (k0 E).1
theorem r13 (E : Eqs s u f) : f 13 = f 0 * f 10 := (S0 E).1
theorem r14 (E : Eqs s u f) : f 14 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.1
theorem r15 (E : Eqs s u f) : f 15 = f 8 * f 11 := (S0 E).2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 14 + f 15 := (S0 E).2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 11 * f 11 := (S0 E).2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 11 * f 17 := (S0 E).2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 9 * f 18 := (S0 E).2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 16 + f 19 := (S0 E).2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 7 * f 20 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (f 12)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 21 * f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 10 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 23 + f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (f 26)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 13 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 0 - f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 30 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 32 < f 31) (f 14) (f 32) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 14 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 0 - f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 32 < f 36) (f 32) (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 38 = -f 1 ∧ f 39 = sel (f 32 < f 38) (f 14) (f 32) ∧ f 40 = f 14 - f 39 ∧ f 41 = f 1 - f 35 ∧ f 42 = sel (f 32 < f 41) (f 32) (f 40) ∧ f 43 = sel (f 32 < f 37) (f 42) (f 32) ∧ f 44 = -f 2 ∧ f 45 = sel (f 32 < f 44) (f 14) (f 32) ∧ f 46 = f 14 - f 45 ∧ f 47 = f 2 - f 14 ∧ f 48 = sel (f 32 < f 47) (f 32) (f 46) ∧ f 49 = sel (f 32 < f 43) (f 48) (f 32) ∧ f 50 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = f 50 - f 7 ∧ f 52 = sel (f 32 < f 51) (f 14) (f 32) ∧ f 53 = f 14 - f 52 ∧ f 54 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 55 = f 7 - f 54 ∧ f 56 = sel (f 32 < f 55) (f 32) (f 53) ∧ f 57 = sel (f 32 < f 49) (f 56) (f 32) ∧ f 58 = -f 8 ∧ f 59 = sel (f 32 < f 58) (f 14) (f 32) ∧ f 60 = f 14 - f 59 ∧ f 61 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 62 = f 8 - f 61 ∧ True := (k1 E).1
theorem r38 (E : Eqs s u f) : f 38 = -f 1 := (S1 E).1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 32 < f 38) (f 14) (f 32) := (S1 E).2.1
theorem r40 (E : Eqs s u f) : f 40 = f 14 - f 39 := (S1 E).2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 1 - f 35 := (S1 E).2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 32 < f 41) (f 32) (f 40) := (S1 E).2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 32 < f 37) (f 42) (f 32) := (S1 E).2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = -f 2 := (S1 E).2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 32 < f 44) (f 14) (f 32) := (S1 E).2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 14 - f 45 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 2 - f 14 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 32 < f 47) (f 32) (f 46) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 32 < f 43) (f 48) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 50 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 32 < f 51) (f 14) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 14 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 7 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 32 < f 55) (f 32) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 32 < f 49) (f 56) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = -f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 32 < f 58) (f 14) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 14 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 8 - f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 63 = sel (f 32 < f 62) (f 32) (f 60) ∧ f 64 = sel (f 32 < f 57) (f 63) (f 32) ∧ f 65 = -f 9 ∧ f 66 = sel (f 32 < f 65) (f 14) (f 32) ∧ f 67 = f 14 - f 66 ∧ f 68 = (((500000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 69 = f 9 - f 68 ∧ f 70 = sel (f 32 < f 69) (f 32) (f 67) ∧ f 71 = sel (f 32 < f 64) (f 70) (f 32) ∧ f 72 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 73 = f 72 - f 10 ∧ f 74 = sel (f 32 < f 73) (f 14) (f 32) ∧ f 75 = f 14 - f 74 ∧ f 76 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = f 10 - f 76 ∧ f 78 = sel (f 32 < f 77) (f 32) (f 75) ∧ f 79 = sel (f 32 < f 71) (f 78) (f 32) ∧ f 80 = -f 11 ∧ f 81 = sel (f 32 < f 80) (f 14) (f 32) ∧ f 82 = f 14 - f 81 ∧ f 83 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 84 = f 11 - f 83 ∧ f 85 = sel (f 32 < f 84) (f 32) (f 82) ∧ f 86 = sel (f 32 < f 79) (f 85) (f 32) ∧ f 87 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 32 < f 62) (f 32) (f 60) := (S2 E).1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 32 < f 57) (f 63) (f 32) := (S2 E).2.1
theorem r65 (E : Eqs s u f) : f 65 = -f 9 := (S2 E).2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 32 < f 65) (f 14) (f 32) := (S2 E).2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 14 - f 66 := (S2 E).2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = (((500000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 9 - f 68 := (S2 E).2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 32 < f 69) (f 32) (f 67) := (S2 E).2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 32 < f 64) (f 70) (f 32) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 72 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 32 < f 73) (f 14) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 14 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 10 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 32 < f 77) (f 32) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 32 < f 71) (f 78) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = -f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 32 < f 80) (f 14) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 14 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 11 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 32 < f 84) (f 32) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 32 < f 79) (f 85) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 88 = f 87 - f 12 ∧ f 89 = sel (f 32 < f 88) (f 14) (f 32) ∧ f 90 = f 14 - f 89 ∧ f 91 = f 12 - f 14 ∧ f 92 = sel (f 32 < f 91) (f 32) (f 90) ∧ f 93 = sel (f 32 < f 86) (f 92) (f 32) ∧ f 94 = f 10 - f 23 ∧ f 95 = sel (f 32 < f 94) (f 14) (f 32) ∧ f 96 = f 14 - f 95 ∧ f 97 = sel (f 32 < f 93) (f 96) (f 32) ∧ f 98 = f 0 - f 30 ∧ f 99 = f 28 - f 98 ∧ f 100 = sel (f 32 < f 99) (f 14) (f 32) ∧ f 101 = f 14 - f 100 ∧ f 102 = sel (f 32 < f 97) (f 101) (f 32) ∧ f 103 = f 35 - f 1 ∧ f 104 = f 28 - f 103 ∧ f 105 = sel (f 32 < f 104) (f 14) (f 32) ∧ f 106 = f 14 - f 105 ∧ f 107 = sel (f 32 < f 102) (f 106) (f 32) ∧ f 108 = |f 0| ∧ f 109 = |f 1| ∧ f 110 = f 108 + f 109 ∧ f 111 = |f 2| ∧ f 112 = f 110 + f 111 ∧ True := (k3 E).1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 12 := (S3 E).1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 32 < f 88) (f 14) (f 32) := (S3 E).2.1
theorem r90 (E : Eqs s u f) : f 90 = f 14 - f 89 := (S3 E).2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 12 - f 14 := (S3 E).2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 32 < f 91) (f 32) (f 90) := (S3 E).2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 32 < f 86) (f 92) (f 32) := (S3 E).2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 10 - f 23 := (S3 E).2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 32 < f 94) (f 14) (f 32) := (S3 E).2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 14 - f 95 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 32 < f 93) (f 96) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 0 - f 30 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 28 - f 98 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 32 < f 99) (f 14) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 14 - f 100 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 32 < f 97) (f 101) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 35 - f 1 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 28 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 32 < f 104) (f 14) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 14 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 32 < f 102) (f 106) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = |f 0| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = |f 1| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 108 + f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = |f 2| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 110 + f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 113 = |f 6| ∧ f 114 = f 112 + f 113 ∧ f 115 = |f 7| ∧ f 116 = f 114 + f 115 ∧ f 117 = |f 8| ∧ f 118 = f 116 + f 117 ∧ f 119 = |f 9| ∧ f 120 = f 118 + f 119 ∧ f 121 = |f 10| ∧ f 122 = f 120 + f 121 ∧ f 123 = |f 11| ∧ f 124 = f 122 + f 123 ∧ f 125 = |f 12| ∧ f 126 = f 124 + f 125 ∧ f 127 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 128 = f 127 - f 126 ∧ f 129 = sel (f 32 < f 128) (f 14) (f 32) ∧ f 130 = -f 6 ∧ f 131 = sel (f 32 < f 130) (f 32) (f 129) ∧ f 132 = sel (f 32 < f 6) (f 32) (f 131) ∧ f 133 = sel (f 32 < f 132) (f 107) (f 32) ∧ f 134 = sel (f 32 < f 133) (f 29) (f 0) ∧ f 135 = f 1 + f 28 ∧ f 136 = sel (f 32 < f 133) (f 135) (f 1) ∧ f 137 = f 29 + f 135 ∧ True := (k4 E).1
theorem r113 (E : Eqs s u f) : f 113 = |f 6| := (S4 E).1
theorem r114 (E : Eqs s u f) : f 114 = f 112 + f 113 := (S4 E).2.1
theorem r115 (E : Eqs s u f) : f 115 = |f 7| := (S4 E).2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 114 + f 115 := (S4 E).2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = |f 8| := (S4 E).2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 116 + f 117 := (S4 E).2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = |f 9| := (S4 E).2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 118 + f 119 := (S4 E).2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = |f 10| := (S4 E).2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 120 + f 121 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = |f 11| := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 122 + f 123 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = |f 12| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 124 + f 125 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 127 - f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 32 < f 128) (f 14) (f 32) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = -f 6 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 32 < f 130) (f 32) (f 129) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 32 < f 6) (f 32) (f 131) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 32 < f 132) (f 107) (f 32) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 32 < f 133) (f 29) (f 0) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 1 + f 28 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 32 < f 133) (f 135) (f 1) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 29 + f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 138 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 139 = f 135 * f 138 ∧ f 140 = f 137 - f 139 ∧ f 141 = sel (f 32 < f 140) (f 2) (f 14) ∧ f 142 = sel (f 32 < f 133) (f 141) (f 2) ∧ f 143 = sel (f 32 < f 133) (f 20) (f 3) ∧ f 144 = (((5753641449035617) : ℤ) : ℝ) / ((20000000000000000 : ℕ) : ℝ) ∧ f 145 = f 23 * f 144 ∧ f 146 = sel (f 32 < f 133) (f 145) (f 4) ∧ f 147 = f 0 + f 1 ∧ f 148 = (f 147)⁻¹ ∧ f 149 = f 135 * f 148 ∧ f 150 = sel (f 32 < f 133) (f 149) (f 5) ∧ f 151 = sel (f 32 < f 133) (f 32) (f 14) ∧ f 152 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 153 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 154 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 155 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ True := a5 E
theorem r138 (E : Eqs s u f) : f 138 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).1
theorem r139 (E : Eqs s u f) : f 139 = f 135 * f 138 := (S5 E).2.1
theorem r140 (E : Eqs s u f) : f 140 = f 137 - f 139 := (S5 E).2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 32 < f 140) (f 2) (f 14) := (S5 E).2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 32 < f 133) (f 141) (f 2) := (S5 E).2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 32 < f 133) (f 20) (f 3) := (S5 E).2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = (((5753641449035617) : ℤ) : ℝ) / ((20000000000000000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 23 * f 144 := (S5 E).2.2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 32 < f 133) (f 145) (f 4) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 0 + f 1 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = (f 147)⁻¹ := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 135 * f 148 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 32 < f 133) (f 149) (f 5) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 32 < f 133) (f 32) (f 14) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 0) := E.input 0 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 1) := E.input 1 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 2) := E.input 2 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 3) := E.input 3 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 4) := E.input 4 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 5) := E.input 5 (by decide)
theorem n14 (E : Eqs s u f) : f 14 = (1:ℝ) := lit_of (r14 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (1/2:ℝ) := lit_of (r24 E) (by norm_num)
theorem n30 (E : Eqs s u f) : f 30 = (1/1000:ℝ) := lit_of (r30 E) (by norm_num)
theorem n32 (E : Eqs s u f) : f 32 = (0:ℝ) := lit_of (r32 E) (by norm_num)
theorem n35 (E : Eqs s u f) : f 35 = (2:ℝ) := lit_of (r35 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (5:ℝ) := lit_of (r50 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (500:ℝ) := lit_of (r54 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (20000:ℝ) := lit_of (r61 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (500000000000:ℝ) := lit_of (r68 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (1/100:ℝ) := lit_of (r72 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (200:ℝ) := lit_of (r76 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (1/500:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (1/10:ℝ) := lit_of (r87 E) (by norm_num)
theorem n127 (E : Eqs s u f) : f 127 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r127 E) (by norm_num)
theorem n138 (E : Eqs s u f) : f 138 = (4:ℝ) := lit_of (r138 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (5753641449035617/20000000000000000:ℝ) := lit_of (r144 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r152 E) (by norm_num)
theorem n153 (E : Eqs s u f) : f 153 = (5764607523034235/576460752303423488:ℝ) := lit_of (r153 E) (by norm_num)
theorem n154 (E : Eqs s u f) : f 154 = (1152921504606847/576460752303423488:ℝ) := lit_of (r154 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (3602879701896397/36028797018963968:ℝ) := lit_of (r155 E) (by norm_num)
def P33 (f : ℕ → ℝ) : Prop := (f 32 < f 31)
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_if (r33 E) (n14 E) (n32 E) Iff.rfl
def P34 (f : ℕ → ℝ) : Prop := ¬P33 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_not (r34 E) (n14 E) (b33 E)
def P37 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 36) ∧ P34 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_and_not (r37 E) Iff.rfl (n32 E) (b34 E)
def P39 (f : ℕ → ℝ) : Prop := (f 32 < f 38)
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_if (r39 E) (n14 E) (n32 E) Iff.rfl
def P40 (f : ℕ → ℝ) : Prop := ¬P39 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_not (r40 E) (n14 E) (b39 E)
def P42 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 41) ∧ P40 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n32 E) (b40 E)
def P43 (f : ℕ → ℝ) : Prop := P37 f ∧ P42 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and (r43 E) ((gt_zero (n32 E) rfl).trans (says_pos (b37 E))) (b42 E) (n32 E)
def P45 (f : ℕ → ℝ) : Prop := (f 32 < f 44)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n14 E) (n32 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n14 E) (b45 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n32 E) (b46 E)
def P49 (f : ℕ → ℝ) : Prop := P43 f ∧ P48 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and (r49 E) ((gt_zero (n32 E) rfl).trans (says_pos (b43 E))) (b48 E) (n32 E)
def P52 (f : ℕ → ℝ) : Prop := (f 32 < f 51)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n14 E) (n32 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n14 E) (b52 E)
def P56 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 55) ∧ P53 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and_not (r56 E) Iff.rfl (n32 E) (b53 E)
def P57 (f : ℕ → ℝ) : Prop := P49 f ∧ P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and (r57 E) ((gt_zero (n32 E) rfl).trans (says_pos (b49 E))) (b56 E) (n32 E)
def P59 (f : ℕ → ℝ) : Prop := (f 32 < f 58)
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_if (r59 E) (n14 E) (n32 E) Iff.rfl
def P60 (f : ℕ → ℝ) : Prop := ¬P59 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_not (r60 E) (n14 E) (b59 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 62) ∧ P60 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n32 E) (b60 E)
def P64 (f : ℕ → ℝ) : Prop := P57 f ∧ P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and (r64 E) ((gt_zero (n32 E) rfl).trans (says_pos (b57 E))) (b63 E) (n32 E)
def P66 (f : ℕ → ℝ) : Prop := (f 32 < f 65)
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_if (r66 E) (n14 E) (n32 E) Iff.rfl
def P67 (f : ℕ → ℝ) : Prop := ¬P66 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_not (r67 E) (n14 E) (b66 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 69) ∧ P67 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n32 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := P64 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n32 E) rfl).trans (says_pos (b64 E))) (b70 E) (n32 E)
def P74 (f : ℕ → ℝ) : Prop := (f 32 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n14 E) (n32 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n14 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n32 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := P71 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n32 E) rfl).trans (says_pos (b71 E))) (b78 E) (n32 E)
def P81 (f : ℕ → ℝ) : Prop := (f 32 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n14 E) (n32 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n14 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n32 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := P79 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n32 E) rfl).trans (says_pos (b79 E))) (b85 E) (n32 E)
def P89 (f : ℕ → ℝ) : Prop := (f 32 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n14 E) (n32 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n14 E) (b89 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 91) ∧ P90 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n32 E) (b90 E)
def P93 (f : ℕ → ℝ) : Prop := P86 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n32 E) rfl).trans (says_pos (b86 E))) (b92 E) (n32 E)
def P95 (f : ℕ → ℝ) : Prop := (f 32 < f 94)
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_if (r95 E) (n14 E) (n32 E) Iff.rfl
def P96 (f : ℕ → ℝ) : Prop := ¬P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_not (r96 E) (n14 E) (b95 E)
def P97 (f : ℕ → ℝ) : Prop := P93 f ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and (r97 E) ((gt_zero (n32 E) rfl).trans (says_pos (b93 E))) (b96 E) (n32 E)
def P100 (f : ℕ → ℝ) : Prop := (f 32 < f 99)
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_if (r100 E) (n14 E) (n32 E) Iff.rfl
def P101 (f : ℕ → ℝ) : Prop := ¬P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_not (r101 E) (n14 E) (b100 E)
def P102 (f : ℕ → ℝ) : Prop := P97 f ∧ P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and (r102 E) ((gt_zero (n32 E) rfl).trans (says_pos (b97 E))) (b101 E) (n32 E)
def P105 (f : ℕ → ℝ) : Prop := (f 32 < f 104)
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_if (r105 E) (n14 E) (n32 E) Iff.rfl
def P106 (f : ℕ → ℝ) : Prop := ¬P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_not (r106 E) (n14 E) (b105 E)
def P107 (f : ℕ → ℝ) : Prop := P102 f ∧ P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and (r107 E) ((gt_zero (n32 E) rfl).trans (says_pos (b102 E))) (b106 E) (n32 E)
def P129 (f : ℕ → ℝ) : Prop := (f 32 < f 128)
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_if (r129 E) (n14 E) (n32 E) Iff.rfl
def P131 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 130) ∧ P129 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and_not (r131 E) Iff.rfl (n32 E) (b129 E)
def P132 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 6) ∧ P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and_not (r132 E) Iff.rfl (n32 E) (b131 E)
def P133 (f : ℕ → ℝ) : Prop := P132 f ∧ P107 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and (r133 E) ((gt_zero (n32 E) rfl).trans (says_pos (b132 E))) (b107 E) (n32 E)
def P151 (f : ℕ → ℝ) : Prop := ¬P133 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_unless (r151 E) (n32 E) (n14 E) ((gt_zero (n32 E) rfl).trans (says_pos (b133 E)))
theorem g0 (E : Eqs s u f) : ¬(f 32 < f 31) ↔ ((1/1000:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r31 E) (n30 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 32 < f 36) ↔ ((s 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r36 E) (l0 E) (n35 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g2 (E : Eqs s u f) : ¬(f 32 < f 38) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r38 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 32 < f 41) ↔ ((s 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r41 E) (l1 E) (n35 E))))
theorem g4 (E : Eqs s u f) : ¬(f 32 < f 44) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r44 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 32 < f 47) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r47 E) (l2 E) (n14 E))))
theorem g6 (E : Eqs s u f) : ¬(f 32 < f 51) ↔ ((5:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r51 E) (n50 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 32 < f 55) ↔ ((u 0) ≤ (500:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r55 E) (l7 E) (n54 E))))
theorem g8 (E : Eqs s u f) : ¬(f 32 < f 58) ↔ ((0:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r58 E) (l8 E)).trans (e0 (u 1)))))
theorem g9 (E : Eqs s u f) : ¬(f 32 < f 62) ↔ ((u 1) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r62 E) (l8 E) (n61 E))))
theorem g10 (E : Eqs s u f) : ¬(f 32 < f 65) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r65 E) (l9 E)).trans (e0 (u 2)))))
theorem g11 (E : Eqs s u f) : ¬(f 32 < f 69) ↔ ((u 2) ≤ (500000000000:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r69 E) (l9 E) (n68 E))))
theorem g12 (E : Eqs s u f) : ¬(f 32 < f 73) ↔ ((1/100:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r73 E) (n72 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 32 < f 77) ↔ ((u 3) ≤ (200:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r77 E) (l10 E) (n76 E))))
theorem g14 (E : Eqs s u f) : ¬(f 32 < f 80) ↔ ((0:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r80 E) (l11 E)).trans (e0 (u 4)))))
theorem g15 (E : Eqs s u f) : ¬(f 32 < f 84) ↔ ((u 4) ≤ (1/500:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r84 E) (l11 E) (n83 E))))
theorem g16 (E : Eqs s u f) : ¬(f 32 < f 88) ↔ ((1/10:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 32 < f 91) ↔ ((u 5) ≤ (1:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r91 E) (l12 E) (n14 E))))
theorem g18 (E : Eqs s u f) : ¬(f 32 < f 130) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r130 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g19 (E : Eqs s u f) : ¬(f 32 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 x2 : ℝ) : (((1:ℝ) + (x0 * x1)) + (x2 * (x1 * (x1 * x1)))) = (((1:ℝ) + (x0 * x1)) + (x2 * (x1 ^ 3))) := by field_identity
theorem t20 (E : Eqs s u f) : f 20 = (c0 s u) := ((add_of (r20 E) (add_of (r16 E) (n14 E) (mul_of (r15 E) (l8 E) (l11 E))) (mul_of (r19 E) (l9 E) (mul_of (r18 E) (l11 E) (mul_of (r17 E) (l11 E) (l11 E))))).trans (e2 (u 1) (u 4) (u 2)))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * x1) * (x2⁻¹)) = ((x0 * x1) / x2) := by field_identity
theorem t23 (E : Eqs s u f) : f 23 = (c1 s u) := ((mul_of (r23 E) (mul_of (r21 E) (l7 E) (t20 E)) (rcp_of (r22 E) (l12 E))).trans (e3 (u 0) (c0 s u) (u 5)))
theorem g20 (E : Eqs s u f) : ¬(f 32 < f 94) ↔ ((u 3) ≤ (c1 s u)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r94 E) (l10 E) (t23 E))))
theorem e4 (x0 x1 x2 : ℝ) : ((x0 * x1) * ((x2 + (x1 * (1/2:ℝ)))⁻¹)) = ((x1 * x0) / (x2 + ((1/2:ℝ) * x1))) := by field_identity
theorem t28 (E : Eqs s u f) : f 28 = (c2 s u) := ((mul_of (r28 E) (mul_of (r13 E) (l0 E) (l10 E)) (rcp_of (r27 E) (add_of (r26 E) (t23 E) (mul_of (r25 E) (l10 E) (n24 E))))).trans (e4 (s 0) (u 3) (c1 s u)))
theorem g21 (E : Eqs s u f) : ¬(f 32 < f 99) ↔ ((c2 s u) ≤ ((s 0) - (1/1000:ℝ))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r99 E) (t28 E) (sub_of (r98 E) (l0 E) (n30 E)))))
theorem g22 (E : Eqs s u f) : ¬(f 32 < f 104) ↔ ((c2 s u) ≤ ((2:ℝ) - (s 1))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r104 E) (t28 E) (sub_of (r103 E) (n35 E) (l1 E)))))
theorem m108 (E : Eqs s u f) (h : Valid s u) : f 108 ≤ (2:ℝ) := abs_le_of (r108 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m109 (E : Eqs s u f) (h : Valid s u) : f 109 ≤ (2:ℝ) := abs_le_of (r109 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m110 (E : Eqs s u f) (h : Valid s u) : f 110 ≤ (4:ℝ) := add_bound (r110 E) (m108 E h) (m109 E h) (by norm_num)
theorem m111 (E : Eqs s u f) (h : Valid s u) : f 111 ≤ (1:ℝ) := abs_le_of (r111 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m112 (E : Eqs s u f) (h : Valid s u) : f 112 ≤ (5:ℝ) := add_bound (r112 E) (m110 E h) (m111 E h) (by norm_num)
theorem m113 (E : Eqs s u f) (h : Valid s u) : f 113 ≤ (0:ℝ) := abs_le_of (r113 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m114 (E : Eqs s u f) (h : Valid s u) : f 114 ≤ (5:ℝ) := add_bound (r114 E) (m112 E h) (m113 E h) (by norm_num)
theorem m115 (E : Eqs s u f) (h : Valid s u) : f 115 ≤ (500:ℝ) := abs_le_of (r115 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m116 (E : Eqs s u f) (h : Valid s u) : f 116 ≤ (505:ℝ) := add_bound (r116 E) (m114 E h) (m115 E h) (by norm_num)
theorem m117 (E : Eqs s u f) (h : Valid s u) : f 117 ≤ (20000:ℝ) := abs_le_of (r117 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m118 (E : Eqs s u f) (h : Valid s u) : f 118 ≤ (20505:ℝ) := add_bound (r118 E) (m116 E h) (m117 E h) (by norm_num)
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (500000000000:ℝ) := abs_le_of (r119 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (500000020505:ℝ) := add_bound (r120 E) (m118 E h) (m119 E h) (by norm_num)
theorem m121 (E : Eqs s u f) (h : Valid s u) : f 121 ≤ (200:ℝ) := abs_le_of (r121 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m122 (E : Eqs s u f) (h : Valid s u) : f 122 ≤ (500000020705:ℝ) := add_bound (r122 E) (m120 E h) (m121 E h) (by norm_num)
theorem m123 (E : Eqs s u f) (h : Valid s u) : f 123 ≤ (1/500:ℝ) := abs_le_of (r123 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m124 (E : Eqs s u f) (h : Valid s u) : f 124 ≤ (250000010352501/500:ℝ) := add_bound (r124 E) (m122 E h) (m123 E h) (by norm_num)
theorem m125 (E : Eqs s u f) (h : Valid s u) : f 125 ≤ (1:ℝ) := abs_le_of (r125 E) (l12 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m126 (E : Eqs s u f) (h : Valid s u) : f 126 ≤ (250000010353001/500:ℝ) := add_bound (r126 E) (m124 E h) (m125 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P133 f) : Valid s u := by
  have q0 := q.1
  have q1 := q.2
  have q2 := q0.1
  have q3 := q0.2
  have q4 := q3.1
  have q5 := q3.2
  have q6 := q1.1
  have q7 := q1.2
  have q8 := q6.1
  have q9 := q6.2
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
  have q28 := q26.1
  have q29 := q26.2
  have q30 := q27.1
  have q31 := q27.2
  have q32 := q25.1
  have q33 := q25.2
  have q34 := q23.1
  have q35 := q23.2
  have q36 := q21.1
  have q37 := q21.2
  have q38 := q19.1
  have q39 := q19.2
  have q40 := q17.1
  have q41 := q17.2
  have q42 := q15.1
  have q43 := q15.2
  have q44 := q13.1
  have q45 := q13.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q29) (And.intro ((g1 E).1 q28) (And.intro ((g2 E).1 q31) (And.intro ((g3 E).1 q30) (And.intro ((g4 E).1 q33) (And.intro ((g5 E).1 q32) (And.intro ((g6 E).1 q35) ((g7 E).1 q34)))))))) (And.intro (And.intro ((g8 E).1 q37) (And.intro ((g9 E).1 q36) (And.intro ((g10 E).1 q39) (And.intro ((g11 E).1 q38) (And.intro ((g12 E).1 q41) (And.intro ((g13 E).1 q40) (And.intro ((g14 E).1 q43) ((g15 E).1 q42)))))))) (And.intro ((g16 E).1 q45) ((g17 E).1 q44)))) (And.intro ((g18 E).1 q4) (And.intro ((g19 E).1 q2) (And.intro ((g20 E).1 q11) (And.intro ((g21 E).1 q9) ((g22 E).1 q7))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P133 f := by
  have v37 : P37 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v42 : P42 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v43 : P43 f := And.intro v37 v42
  have v48 : P48 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v49 : P49 f := And.intro v43 v48
  have v56 : P56 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v57 : P57 f := And.intro v49 v56
  have v63 : P63 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v64 : P64 f := And.intro v57 v63
  have v70 : P70 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v71 : P71 f := And.intro v64 v70
  have v78 : P78 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v79 : P79 f := And.intro v71 v78
  have v85 : P85 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v86 : P86 f := And.intro v79 v85
  have v92 : P92 f := And.intro ((g17 E).2 h.1.2.2.2) ((g16 E).2 h.1.2.2.1)
  have v93 : P93 f := And.intro v86 v92
  have v97 : P97 f := And.intro v93 ((g20 E).2 h.2.2.2.1)
  have v102 : P102 f := And.intro v97 ((g21 E).2 h.2.2.2.2.1)
  have v107 : P107 f := And.intro v102 ((g22 E).2 h.2.2.2.2.2)
  have v131 : P131 f := And.intro ((g18 E).2 h.2.1) ((gt_zero (n32 E) rfl).2 (fits (r128 E) (n127 E) (m126 E h) (by norm_num)))
  have v132 : P132 f := And.intro ((g19 E).2 h.2.2.1) v131
  have v133 : P133 f := And.intro v132 v107
  exact v133
theorem valid (E : Eqs s u f) : f 32 < f 133 ↔ Valid s u :=
  ((gt_zero (n32 E) rfl).trans (says_pos (b133 E))).trans ⟨back E, forth E⟩
theorem t29 (E : Eqs s u f) : f 29 = (c3 s u) := (sub_of (r29 E) (l0 E) (t28 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 134 = (c8 s u) := (pick_yes (r134 E) (valid E) h).trans (t29 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 134 = (s 0) := (pick_no (r134 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t135 (E : Eqs s u f) : f 135 = (c4 s u) := (add_of (r135 E) (l1 E) (t28 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 136 = (c9 s u) := (pick_yes (r136 E) (valid E) h).trans (t135 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 136 = (s 1) := (pick_no (r136 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 x2 : ℝ) : ((x0 - x1) + (x2 + x1)) = (x0 + x2) := by field_identity
theorem t137 (E : Eqs s u f) : f 137 = (c5 s u) := ((add_of (r137 E) (t29 E) (t135 E)).trans (e5 (s 0) (c2 s u) (s 1)))
theorem e6 (x0 x1 x2 : ℝ) : ((x0 + x1) - ((x1 + x2) * (4:ℝ))) = (((x0 - x2) + (x1 + x2)) - ((4:ℝ) * (x1 + x2))) := by field_identity
theorem t141 (E : Eqs s u f) : f 141 = (c13 s u) := (unless_of (r141 E) ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((sub_of (r140 E) (t137 E) (mul_of (r139 E) (t135 E) (n138 E))).trans (e6 (s 0) (s 1) (c2 s u))))) (l2 E) (n14 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 142 = (c13 s u) := (pick_yes (r142 E) (valid E) h).trans (t141 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 142 = (s 2) := (pick_no (r142 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 143 = (c10 s u) := (pick_yes (r143 E) (valid E) h).trans (t20 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 143 = (s 3) := (pick_no (r143 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e7 (x0 : ℝ) : (x0 * (5753641449035617/20000000000000000:ℝ)) = ((5753641449035617/20000000000000000:ℝ) * x0) := by field_identity
theorem t145 (E : Eqs s u f) : f 145 = (c7 s u) := ((mul_of (r145 E) (t23 E) (n144 E)).trans (e7 (c1 s u)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 146 = (c11 s u) := (pick_yes (r146 E) (valid E) h).trans (t145 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 146 = (s 4) := (pick_no (r146 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t147 (E : Eqs s u f) : f 147 = (c5 s u) := (add_of (r147 E) (l0 E) (l1 E))
theorem e8 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t149 (E : Eqs s u f) : f 149 = (c6 s u) := ((mul_of (r149 E) (t135 E) (rcp_of (r148 E) (t147 E))).trans (e8 (c4 s u) (c5 s u)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 150 = (c12 s u) := (pick_yes (r150 E) (valid E) h).trans (t149 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 150 = (s 5) := (pick_no (r150 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 151 = (0:ℝ) := (pick_yes (r151 E) (valid E) h).trans (n32 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 151 = (1:ℝ) := (pick_no (r151 E) (valid E) h).trans (n14 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 85835927607323522942159231039740854972897550336 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1321188484584041780766021371805161625604841472 k = true → prog.defR s u k := closed_sound (C := 1321188484584041780766021371805161625604841472) (K := []) (N := [12, 26, 147]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l12 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.2.1))) (And.intro (ne_of (add_of (r26 (eqs s u)) (t23 (eqs s u)) (mul_of (r25 (eqs s u)) (l10 (eqs s u)) (n24 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.2.2.2.2.1) h.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.2.2.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ)))))) (And.intro (ne_of (t147 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c5 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.1.1) (le_trans (le_refl (0:ℝ)) h.1.1.2.2.1))))) trivial))) trivial
theorem d97 (s u : ℕ → ℝ) : prog.defR s u 97 := (defR_ite (k := 84) (c := .gt) (a := 93) (b := 32) (x := 96) (y := 32) wf (by decide +kernel) (by decide +kernel) (dU s u 93 (by decide +kernel) (by decide +kernel)) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 138649284399962590793013641216) (K := []) (N := [12]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l12 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b93 (eqs s u)))).1 t0).2.2)))) trivial) trivial 96 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem d102 (s u : ℕ → ℝ) : prog.defR s u 102 := (defR_ite (k := 89) (c := .gt) (a := 97) (b := 32) (x := 101) (y := 32) wf (by decide +kernel) (by decide +kernel) (d97 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 4753689750855860255618542592000) (K := []) (N := [12, 26]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l12 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b97 (eqs s u)))).1 t0).1.2.2)))) (And.intro (ne_of (add_of (r26 (eqs s u)) (t23 (eqs s u)) (mul_of (r25 (eqs s u)) (l10 (eqs s u)) (n24 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b97 (eqs s u)))).1 t0).1.1.1.2.2)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b97 (eqs s u)))).1 t0).2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b97 (eqs s u)))).1 t0).1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))) trivial)) trivial 101 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem d107 (s u : ℕ → ℝ) : prog.defR s u 107 := (defR_ite (k := 94) (c := .gt) (a := 102) (b := 32) (x := 106) (y := 32) wf (by decide +kernel) (by decide +kernel) (d102 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 152118072027387528179643576213504) (K := []) (N := [12, 26]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l12 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b102 (eqs s u)))).1 t0).1.1.2.2)))) (And.intro (ne_of (add_of (r26 (eqs s u)) (t23 (eqs s u)) (mul_of (r25 (eqs s u)) (l10 (eqs s u)) (n24 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b102 (eqs s u)))).1 t0).1.1.1.1.2.2)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b102 (eqs s u)))).1 t0).1.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b102 (eqs s u)))).1 t0).1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))) trivial)) trivial 106 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem d133 (s u : ℕ → ℝ) : prog.defR s u 133 := (defR_ite (k := 120) (c := .gt) (a := 132) (b := 32) (x := 107) (y := 32) wf (by decide +kernel) (by decide +kernel) (dU s u 132 (by decide +kernel) (by decide +kernel)) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (d107 s u)) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 29 := dV h 29 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 121) (c := .gt) (a := 133) (b := 32) (x := 29) (y := 0) wf (by decide +kernel) (by decide +kernel) (d133 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 135 := dV h 135 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 123) (c := .gt) (a := 133) (b := 32) (x := 135) (y := 1) wf (by decide +kernel) (by decide +kernel) (d133 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 141 := dV h 141 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 129) (c := .gt) (a := 133) (b := 32) (x := 141) (y := 2) wf (by decide +kernel) (by decide +kernel) (d133 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 20 := dV h 20 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 130) (c := .gt) (a := 133) (b := 32) (x := 20) (y := 3) wf (by decide +kernel) (by decide +kernel) (d133 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 145 := dV h 145 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 133) (c := .gt) (a := 133) (b := 32) (x := 145) (y := 4) wf (by decide +kernel) (by decide +kernel) (d133 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 149 := dV h 149 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 137) (c := .gt) (a := 133) (b := 32) (x := 149) (y := 5) wf (by decide +kernel) (by decide +kernel) (d133 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 32 := dV h 32 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 138) (c := .gt) (a := 133) (b := 32) (x := 32) (y := 14) wf (by decide +kernel) (by decide +kernel) (d133 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 14 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 6 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 6 6 Valid next := judged

#print axioms verdict
