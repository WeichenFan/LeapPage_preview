import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract heave_buoy, SHA-256 a7a122b857875e7bfa3d1dd77a56ea2564b3f4e4756253818285b3c68e36a689. `s j` are the states, `u k` the inputs:
(s 0) z
(s 1) v
(s 2) awash
(s 3) F_buoy
(s 4) draft
(s 5) invalid
(u 0) m_b
(u 1) m_add
(u 2) A_wp
(u 3) H_hull
(u 4) rho_w
(u 5) b_h
(u 6) dt
(u 7) eta
(u 8) F_ext
-/

/-- M_tot -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) + (u 1))
/-- sub_draft -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (min (max ((u 7) - (s 0)) (0:ℝ)) (u 3))
/-- Fb -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((((u 4) * (196133/20000:ℝ)) * (u 2)) * (c1 s u))
/-- F_net -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((c2 s u) - ((u 0) * (196133/20000:ℝ))) - ((u 5) * (s 1))) + (u 8))
/-- next.v -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 6) * ((c3 s u) / (c0 s u))))
/-- next.z -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 6) * (c4 s u)))
/-- next.F_buoy -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.draft -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- next.awash -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (sel ((u 3) ≤ ((u 7) - (c5 s u))) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-100:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (100:ℝ)) ∧ ((-50:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (50:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/10:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1000000:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1000000:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1000:ℝ)) ∧ ((1/20:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (50:ℝ)) ∧ ((500:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (2000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1000000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1:ℝ)) ∧ ((-20:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (20:ℝ)) ∧ ((-10000000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (10000000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (0:ℝ)) ∧ ((((u 5) * (u 6)) + ((((u 4) * (196133/20000:ℝ)) * (u 2)) * ((u 6) ^ 2))) ≤ ((u 0) + (u 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c5 s u), (c4 s u), (c8 s u), (c6 s u), (c7 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨6, 9, [
    .lit 0x40239d013a92a305 (196133) 20000,
    .bin .mul 10 15,
    .bin .mul 8 16,
    .bin .sub 13 0,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 18 19,
    .bin .sub 20 9,
    .ite .gt 21 19 9 20,
    .bin .mul 17 22,
    .bin .mul 6 15,
    .bin .sub 23 24,
    .bin .mul 1 11,
    .bin .sub 25 26,
    .bin .add 14 27,
    .bin .add 6 7,
    .una .rcp 29,
    .bin .mul 28 30,
    .bin .mul 12 31,
    .bin .add 1 32,
    .bin .mul 12 33,
    .bin .add 0 34,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 38 0,
    .ite .gt 39 19 36 19,
    .bin .sub 36 40,
    .bin .sub 0 37,
    .ite .gt 42 19 19 41,
    .lit 0x4049000000000000 (50) 1,
    .lit 0xc049000000000000 (-50) 1,
    .bin .sub 45 1,
    .ite .gt 46 19 36 19,
    .bin .sub 36 47,
    .bin .sub 1 44,
    .ite .gt 49 19 19 48,
    .ite .gt 43 19 50 19,
    .una .neg 2,
    .ite .gt 52 19 36 19,
    .bin .sub 36 53,
    .bin .sub 2 36,
    .ite .gt 55 19 19 54,
    .ite .gt 51 19 56 19,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 58 6,
    .ite .gt 59 19 36 19,
    .bin .sub 36 60,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 6 62,
    .ite .gt 63 19 19 61,
    .ite .gt 57 19 64 19,
    .una .neg 7,
    .ite .gt 66 19 36 19,
    .bin .sub 36 67,
    .bin .sub 7 62,
    .ite .gt 69 19 19 68,
    .ite .gt 65 19 70 19,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 72 8,
    .ite .gt 73 19 36 19,
    .bin .sub 36 74,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 8 76,
    .ite .gt 77 19 19 75,
    .ite .gt 71 19 78 19,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 80 9,
    .ite .gt 81 19 36 19,
    .bin .sub 36 82,
    .bin .sub 9 44,
    .ite .gt 84 19 19 83,
    .ite .gt 79 19 85 19,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 87 10,
    .ite .gt 88 19 36 19,
    .bin .sub 36 89,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 10 91,
    .ite .gt 92 19 19 90,
    .ite .gt 86 19 93 19,
    .una .neg 11,
    .ite .gt 95 19 36 19,
    .bin .sub 36 96,
    .bin .sub 11 62,
    .ite .gt 98 19 19 97,
    .ite .gt 94 19 99 19,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 101 12,
    .ite .gt 102 19 36 19,
    .bin .sub 36 103,
    .bin .sub 12 36,
    .ite .gt 105 19 19 104,
    .ite .gt 100 19 106 19,
    .lit 0x4034000000000000 (20) 1,
    .lit 0xc034000000000000 (-20) 1,
    .bin .sub 109 13,
    .ite .gt 110 19 36 19,
    .bin .sub 36 111,
    .bin .sub 13 108,
    .ite .gt 113 19 19 112,
    .ite .gt 107 19 114 19,
    .lit 0x416312d000000000 (10000000) 1,
    .lit 0xc16312d000000000 (-10000000) 1,
    .bin .sub 117 14,
    .ite .gt 118 19 36 19,
    .bin .sub 36 119,
    .bin .sub 14 116,
    .ite .gt 121 19 19 120,
    .ite .gt 115 19 122 19,
    .bin .mul 11 12,
    .bin .mul 12 12,
    .bin .mul 17 125,
    .bin .add 124 126,
    .bin .sub 127 29,
    .ite .gt 128 19 19 123,
    .una .abs 0,
    .una .abs 1,
    .bin .add 130 131,
    .una .abs 2,
    .bin .add 132 133,
    .una .abs 5,
    .bin .add 134 135,
    .una .abs 6,
    .bin .add 136 137,
    .una .abs 7,
    .bin .add 138 139,
    .una .abs 8,
    .bin .add 140 141,
    .una .abs 9,
    .bin .add 142 143,
    .una .abs 10,
    .bin .add 144 145,
    .una .abs 11,
    .bin .add 146 147,
    .una .abs 12,
    .bin .add 148 149,
    .una .abs 13,
    .bin .add 150 151,
    .una .abs 14,
    .bin .add 152 153,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 155 154,
    .ite .gt 156 19 36 19,
    .una .neg 5,
    .ite .gt 158 19 19 157,
    .ite .gt 5 19 19 159,
    .ite .gt 160 19 129 19,
    .ite .gt 161 19 35 0,
    .ite .gt 161 19 33 1,
    .bin .sub 13 35,
    .bin .sub 9 164,
    .ite .gt 165 19 2 36,
    .ite .gt 161 19 166 2,
    .ite .gt 161 19 23 3,
    .ite .gt 161 19 22 4,
    .ite .gt 161 19 19 36,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [162, 163, 167, 168, 169, 170], [⟨.ge, 0, 38⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 45⟩, ⟨.le, 1, 44⟩, ⟨.ge, 2, 19⟩, ⟨.le, 2, 36⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 19⟩, ⟨.ge, 6, 171⟩, ⟨.le, 6, 62⟩, ⟨.ge, 7, 19⟩, ⟨.le, 7, 62⟩, ⟨.ge, 8, 172⟩, ⟨.le, 8, 76⟩, ⟨.ge, 9, 173⟩, ⟨.le, 9, 44⟩, ⟨.ge, 10, 87⟩, ⟨.le, 10, 91⟩, ⟨.ge, 11, 19⟩, ⟨.le, 11, 62⟩, ⟨.ge, 12, 174⟩, ⟨.le, 12, 36⟩, ⟨.ge, 13, 109⟩, ⟨.le, 13, 108⟩, ⟨.ge, 14, 117⟩, ⟨.le, 14, 116⟩]⟩

def B0 : List Node := [.lit 0x40239d013a92a305 (196133) 20000, .bin .mul 10 15, .bin .mul 8 16, .bin .sub 13 0, .lit 0x0000000000000000 (0) 1, .bin .max 18 19, .bin .sub 20 9, .ite .gt 21 19 9 20, .bin .mul 17 22, .bin .mul 6 15, .bin .sub 23 24, .bin .mul 1 11, .bin .sub 25 26, .bin .add 14 27, .bin .add 6 7, .una .rcp 29, .bin .mul 28 30, .bin .mul 12 31, .bin .add 1 32, .bin .mul 12 33, .bin .add 0 34, .lit 0x3ff0000000000000 (1) 1, .lit 0x4059000000000000 (100) 1, .lit 0xc059000000000000 (-100) 1, .bin .sub 38 0]
def B1 : List Node := [.ite .gt 39 19 36 19, .bin .sub 36 40, .bin .sub 0 37, .ite .gt 42 19 19 41, .lit 0x4049000000000000 (50) 1, .lit 0xc049000000000000 (-50) 1, .bin .sub 45 1, .ite .gt 46 19 36 19, .bin .sub 36 47, .bin .sub 1 44, .ite .gt 49 19 19 48, .ite .gt 43 19 50 19, .una .neg 2, .ite .gt 52 19 36 19, .bin .sub 36 53, .bin .sub 2 36, .ite .gt 55 19 19 54, .ite .gt 51 19 56 19, .lit 0x3fb999999999999a (1) 10, .bin .sub 58 6, .ite .gt 59 19 36 19, .bin .sub 36 60, .lit 0x412e848000000000 (1000000) 1, .bin .sub 6 62, .ite .gt 63 19 19 61]
def B2 : List Node := [.ite .gt 57 19 64 19, .una .neg 7, .ite .gt 66 19 36 19, .bin .sub 36 67, .bin .sub 7 62, .ite .gt 69 19 19 68, .ite .gt 65 19 70 19, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 72 8, .ite .gt 73 19 36 19, .bin .sub 36 74, .lit 0x408f400000000000 (1000) 1, .bin .sub 8 76, .ite .gt 77 19 19 75, .ite .gt 71 19 78 19, .lit 0x3fa999999999999a (1) 20, .bin .sub 80 9, .ite .gt 81 19 36 19, .bin .sub 36 82, .bin .sub 9 44, .ite .gt 84 19 19 83, .ite .gt 79 19 85 19, .lit 0x407f400000000000 (500) 1, .bin .sub 87 10, .ite .gt 88 19 36 19]
def B3 : List Node := [.bin .sub 36 89, .lit 0x409f400000000000 (2000) 1, .bin .sub 10 91, .ite .gt 92 19 19 90, .ite .gt 86 19 93 19, .una .neg 11, .ite .gt 95 19 36 19, .bin .sub 36 96, .bin .sub 11 62, .ite .gt 98 19 19 97, .ite .gt 94 19 99 19, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 101 12, .ite .gt 102 19 36 19, .bin .sub 36 103, .bin .sub 12 36, .ite .gt 105 19 19 104, .ite .gt 100 19 106 19, .lit 0x4034000000000000 (20) 1, .lit 0xc034000000000000 (-20) 1, .bin .sub 109 13, .ite .gt 110 19 36 19, .bin .sub 36 111, .bin .sub 13 108, .ite .gt 113 19 19 112]
def B4 : List Node := [.ite .gt 107 19 114 19, .lit 0x416312d000000000 (10000000) 1, .lit 0xc16312d000000000 (-10000000) 1, .bin .sub 117 14, .ite .gt 118 19 36 19, .bin .sub 36 119, .bin .sub 14 116, .ite .gt 121 19 19 120, .ite .gt 115 19 122 19, .bin .mul 11 12, .bin .mul 12 12, .bin .mul 17 125, .bin .add 124 126, .bin .sub 127 29, .ite .gt 128 19 19 123, .una .abs 0, .una .abs 1, .bin .add 130 131, .una .abs 2, .bin .add 132 133, .una .abs 5, .bin .add 134 135, .una .abs 6, .bin .add 136 137, .una .abs 7]
def B5 : List Node := [.bin .add 138 139, .una .abs 8, .bin .add 140 141, .una .abs 9, .bin .add 142 143, .una .abs 10, .bin .add 144 145, .una .abs 11, .bin .add 146 147, .una .abs 12, .bin .add 148 149, .una .abs 13, .bin .add 150 151, .una .abs 14, .bin .add 152 153, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 155 154, .ite .gt 156 19 36 19, .una .neg 5, .ite .gt 158 19 19 157, .ite .gt 5 19 19 159, .ite .gt 160 19 129 19, .ite .gt 161 19 35 0, .ite .gt 161 19 33 1, .bin .sub 13 35]
def B6 : List Node := [.bin .sub 9 164, .ite .gt 165 19 2 36, .ite .gt 161 19 166 2, .ite .gt 161 19 23 3, .ite .gt 161 19 22 4, .ite .gt 161 19 19 36, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
def T6 : List Node := B6
def T5 : List Node := B5 ++ T6
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 6, f k = s k
  input : ∀ k < 9, f (6 + k) = u k
  rows : Rows f T0 15
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 15 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 15 ∧ Rows f T1 40 := rows_append B0 T1 15 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 40 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 40 ∧ Rows f T2 65 := rows_append B1 T2 40 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 65 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 65 ∧ Rows f T3 90 := rows_append B2 T3 65 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 90 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 90 ∧ Rows f T4 115 := rows_append B3 T4 90 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 115 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 115 ∧ Rows f T5 140 := rows_append B4 T5 115 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 140 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 140 ∧ Rows f T6 165 := rows_append B5 T6 140 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 165 := (k5 E).2
theorem S0 (E : Eqs s u f) : f 15 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 16 = f 10 * f 15 ∧ f 17 = f 8 * f 16 ∧ f 18 = f 13 - f 0 ∧ f 19 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = max (f 18) (f 19) ∧ f 21 = f 20 - f 9 ∧ f 22 = sel (f 19 < f 21) (f 9) (f 20) ∧ f 23 = f 17 * f 22 ∧ f 24 = f 6 * f 15 ∧ f 25 = f 23 - f 24 ∧ f 26 = f 1 * f 11 ∧ f 27 = f 25 - f 26 ∧ f 28 = f 14 + f 27 ∧ f 29 = f 6 + f 7 ∧ f 30 = (f 29)⁻¹ ∧ f 31 = f 28 * f 30 ∧ f 32 = f 12 * f 31 ∧ f 33 = f 1 + f 32 ∧ f 34 = f 12 * f 33 ∧ f 35 = f 0 + f 34 ∧ f 36 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 37 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 39 = f 38 - f 0 ∧ True := (k0 E).1
theorem r15 (E : Eqs s u f) : f 15 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 10 * f 15 := (S0 E).2.1
theorem r17 (E : Eqs s u f) : f 17 = f 8 * f 16 := (S0 E).2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 13 - f 0 := (S0 E).2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = max (f 18) (f 19) := (S0 E).2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 20 - f 9 := (S0 E).2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 19 < f 21) (f 9) (f 20) := (S0 E).2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 17 * f 22 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 6 * f 15 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 23 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 1 * f 11 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 25 - f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 14 + f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 6 + f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (f 29)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 28 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 12 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 1 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 12 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 0 + f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 38 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 40 = sel (f 19 < f 39) (f 36) (f 19) ∧ f 41 = f 36 - f 40 ∧ f 42 = f 0 - f 37 ∧ f 43 = sel (f 19 < f 42) (f 19) (f 41) ∧ f 44 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = (((-50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 46 = f 45 - f 1 ∧ f 47 = sel (f 19 < f 46) (f 36) (f 19) ∧ f 48 = f 36 - f 47 ∧ f 49 = f 1 - f 44 ∧ f 50 = sel (f 19 < f 49) (f 19) (f 48) ∧ f 51 = sel (f 19 < f 43) (f 50) (f 19) ∧ f 52 = -f 2 ∧ f 53 = sel (f 19 < f 52) (f 36) (f 19) ∧ f 54 = f 36 - f 53 ∧ f 55 = f 2 - f 36 ∧ f 56 = sel (f 19 < f 55) (f 19) (f 54) ∧ f 57 = sel (f 19 < f 51) (f 56) (f 19) ∧ f 58 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 59 = f 58 - f 6 ∧ f 60 = sel (f 19 < f 59) (f 36) (f 19) ∧ f 61 = f 36 - f 60 ∧ f 62 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = f 6 - f 62 ∧ f 64 = sel (f 19 < f 63) (f 19) (f 61) ∧ True := (k1 E).1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 19 < f 39) (f 36) (f 19) := (S1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 36 - f 40 := (S1 E).2.1
theorem r42 (E : Eqs s u f) : f 42 = f 0 - f 37 := (S1 E).2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 19 < f 42) (f 19) (f 41) := (S1 E).2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (((-50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 45 - f 1 := (S1 E).2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 19 < f 46) (f 36) (f 19) := (S1 E).2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 36 - f 47 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 1 - f 44 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 19 < f 49) (f 19) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 19 < f 43) (f 50) (f 19) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 19 < f 52) (f 36) (f 19) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 36 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 2 - f 36 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 19 < f 55) (f 19) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 19 < f 51) (f 56) (f 19) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 58 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 19 < f 59) (f 36) (f 19) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 36 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 6 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 19 < f 63) (f 19) (f 61) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 65 = sel (f 19 < f 57) (f 64) (f 19) ∧ f 66 = -f 7 ∧ f 67 = sel (f 19 < f 66) (f 36) (f 19) ∧ f 68 = f 36 - f 67 ∧ f 69 = f 7 - f 62 ∧ f 70 = sel (f 19 < f 69) (f 19) (f 68) ∧ f 71 = sel (f 19 < f 65) (f 70) (f 19) ∧ f 72 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 73 = f 72 - f 8 ∧ f 74 = sel (f 19 < f 73) (f 36) (f 19) ∧ f 75 = f 36 - f 74 ∧ f 76 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = f 8 - f 76 ∧ f 78 = sel (f 19 < f 77) (f 19) (f 75) ∧ f 79 = sel (f 19 < f 71) (f 78) (f 19) ∧ f 80 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 81 = f 80 - f 9 ∧ f 82 = sel (f 19 < f 81) (f 36) (f 19) ∧ f 83 = f 36 - f 82 ∧ f 84 = f 9 - f 44 ∧ f 85 = sel (f 19 < f 84) (f 19) (f 83) ∧ f 86 = sel (f 19 < f 79) (f 85) (f 19) ∧ f 87 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 88 = f 87 - f 10 ∧ f 89 = sel (f 19 < f 88) (f 36) (f 19) ∧ True := (k2 E).1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 19 < f 57) (f 64) (f 19) := (S2 E).1
theorem r66 (E : Eqs s u f) : f 66 = -f 7 := (S2 E).2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 19 < f 66) (f 36) (f 19) := (S2 E).2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 36 - f 67 := (S2 E).2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 7 - f 62 := (S2 E).2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 19 < f 69) (f 19) (f 68) := (S2 E).2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 19 < f 65) (f 70) (f 19) := (S2 E).2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 72 - f 8 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 19 < f 73) (f 36) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 36 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 8 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 19 < f 77) (f 19) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 19 < f 71) (f 78) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 80 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 19 < f 81) (f 36) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 36 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 9 - f 44 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 19 < f 84) (f 19) (f 83) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 19 < f 79) (f 85) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 19 < f 88) (f 36) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 90 = f 36 - f 89 ∧ f 91 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 10 - f 91 ∧ f 93 = sel (f 19 < f 92) (f 19) (f 90) ∧ f 94 = sel (f 19 < f 86) (f 93) (f 19) ∧ f 95 = -f 11 ∧ f 96 = sel (f 19 < f 95) (f 36) (f 19) ∧ f 97 = f 36 - f 96 ∧ f 98 = f 11 - f 62 ∧ f 99 = sel (f 19 < f 98) (f 19) (f 97) ∧ f 100 = sel (f 19 < f 94) (f 99) (f 19) ∧ f 101 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 102 = f 101 - f 12 ∧ f 103 = sel (f 19 < f 102) (f 36) (f 19) ∧ f 104 = f 36 - f 103 ∧ f 105 = f 12 - f 36 ∧ f 106 = sel (f 19 < f 105) (f 19) (f 104) ∧ f 107 = sel (f 19 < f 100) (f 106) (f 19) ∧ f 108 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 109 = (((-20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 110 = f 109 - f 13 ∧ f 111 = sel (f 19 < f 110) (f 36) (f 19) ∧ f 112 = f 36 - f 111 ∧ f 113 = f 13 - f 108 ∧ f 114 = sel (f 19 < f 113) (f 19) (f 112) ∧ True := (k3 E).1
theorem r90 (E : Eqs s u f) : f 90 = f 36 - f 89 := (S3 E).1
theorem r91 (E : Eqs s u f) : f 91 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r92 (E : Eqs s u f) : f 92 = f 10 - f 91 := (S3 E).2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 19 < f 92) (f 19) (f 90) := (S3 E).2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 19 < f 86) (f 93) (f 19) := (S3 E).2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = -f 11 := (S3 E).2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 19 < f 95) (f 36) (f 19) := (S3 E).2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 36 - f 96 := (S3 E).2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 11 - f 62 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 19 < f 98) (f 19) (f 97) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 19 < f 94) (f 99) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 101 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 19 < f 102) (f 36) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 36 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 12 - f 36 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 19 < f 105) (f 19) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 19 < f 100) (f 106) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((-20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 109 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 19 < f 110) (f 36) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 36 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 13 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 19 < f 113) (f 19) (f 112) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 115 = sel (f 19 < f 107) (f 114) (f 19) ∧ f 116 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 117 = (((-10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 118 = f 117 - f 14 ∧ f 119 = sel (f 19 < f 118) (f 36) (f 19) ∧ f 120 = f 36 - f 119 ∧ f 121 = f 14 - f 116 ∧ f 122 = sel (f 19 < f 121) (f 19) (f 120) ∧ f 123 = sel (f 19 < f 115) (f 122) (f 19) ∧ f 124 = f 11 * f 12 ∧ f 125 = f 12 * f 12 ∧ f 126 = f 17 * f 125 ∧ f 127 = f 124 + f 126 ∧ f 128 = f 127 - f 29 ∧ f 129 = sel (f 19 < f 128) (f 19) (f 123) ∧ f 130 = |f 0| ∧ f 131 = |f 1| ∧ f 132 = f 130 + f 131 ∧ f 133 = |f 2| ∧ f 134 = f 132 + f 133 ∧ f 135 = |f 5| ∧ f 136 = f 134 + f 135 ∧ f 137 = |f 6| ∧ f 138 = f 136 + f 137 ∧ f 139 = |f 7| ∧ True := (k4 E).1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 19 < f 107) (f 114) (f 19) := (S4 E).1
theorem r116 (E : Eqs s u f) : f 116 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.1
theorem r117 (E : Eqs s u f) : f 117 = (((-10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 117 - f 14 := (S4 E).2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 19 < f 118) (f 36) (f 19) := (S4 E).2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 36 - f 119 := (S4 E).2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 14 - f 116 := (S4 E).2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 19 < f 121) (f 19) (f 120) := (S4 E).2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 19 < f 115) (f 122) (f 19) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 11 * f 12 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 12 * f 12 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 17 * f 125 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 124 + f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 127 - f 29 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 19 < f 128) (f 19) (f 123) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = |f 0| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = |f 1| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 130 + f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = |f 2| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 132 + f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = |f 5| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 134 + f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = |f 6| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 136 + f 137 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = |f 7| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 140 = f 138 + f 139 ∧ f 141 = |f 8| ∧ f 142 = f 140 + f 141 ∧ f 143 = |f 9| ∧ f 144 = f 142 + f 143 ∧ f 145 = |f 10| ∧ f 146 = f 144 + f 145 ∧ f 147 = |f 11| ∧ f 148 = f 146 + f 147 ∧ f 149 = |f 12| ∧ f 150 = f 148 + f 149 ∧ f 151 = |f 13| ∧ f 152 = f 150 + f 151 ∧ f 153 = |f 14| ∧ f 154 = f 152 + f 153 ∧ f 155 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 156 = f 155 - f 154 ∧ f 157 = sel (f 19 < f 156) (f 36) (f 19) ∧ f 158 = -f 5 ∧ f 159 = sel (f 19 < f 158) (f 19) (f 157) ∧ f 160 = sel (f 19 < f 5) (f 19) (f 159) ∧ f 161 = sel (f 19 < f 160) (f 129) (f 19) ∧ f 162 = sel (f 19 < f 161) (f 35) (f 0) ∧ f 163 = sel (f 19 < f 161) (f 33) (f 1) ∧ f 164 = f 13 - f 35 ∧ True := (k5 E).1
theorem r140 (E : Eqs s u f) : f 140 = f 138 + f 139 := (S5 E).1
theorem r141 (E : Eqs s u f) : f 141 = |f 8| := (S5 E).2.1
theorem r142 (E : Eqs s u f) : f 142 = f 140 + f 141 := (S5 E).2.2.1
theorem r143 (E : Eqs s u f) : f 143 = |f 9| := (S5 E).2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 142 + f 143 := (S5 E).2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = |f 10| := (S5 E).2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 144 + f 145 := (S5 E).2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = |f 11| := (S5 E).2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 146 + f 147 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = |f 12| := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 148 + f 149 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = |f 13| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 150 + f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = |f 14| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 152 + f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 155 - f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 19 < f 156) (f 36) (f 19) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = -f 5 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 19 < f 158) (f 19) (f 157) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 19 < f 5) (f 19) (f 159) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 19 < f 160) (f 129) (f 19) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 19 < f 161) (f 35) (f 0) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 19 < f 161) (f 33) (f 1) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 13 - f 35 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 165 = f 9 - f 164 ∧ f 166 = sel (f 19 < f 165) (f 2) (f 36) ∧ f 167 = sel (f 19 < f 161) (f 166) (f 2) ∧ f 168 = sel (f 19 < f 161) (f 23) (f 3) ∧ f 169 = sel (f 19 < f 161) (f 22) (f 4) ∧ f 170 = sel (f 19 < f 161) (f 19) (f 36) ∧ f 171 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 172 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 173 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 174 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a6 E
theorem r165 (E : Eqs s u f) : f 165 = f 9 - f 164 := (S6 E).1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 19 < f 165) (f 2) (f 36) := (S6 E).2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 19 < f 161) (f 166) (f 2) := (S6 E).2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 19 < f 161) (f 23) (f 3) := (S6 E).2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 19 < f 161) (f 22) (f 4) := (S6 E).2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 19 < f 161) (f 19) (f 36) := (S6 E).2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 0) := E.input 0 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 1) := E.input 1 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 2) := E.input 2 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 3) := E.input 3 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 4) := E.input 4 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 5) := E.input 5 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 6) := E.input 6 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 7) := E.input 7 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 8) := E.input 8 (by decide)
theorem n15 (E : Eqs s u f) : f 15 = (196133/20000:ℝ) := lit_of (r15 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (0:ℝ) := lit_of (r19 E) (by norm_num)
theorem n36 (E : Eqs s u f) : f 36 = (1:ℝ) := lit_of (r36 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (100:ℝ) := lit_of (r37 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (-100:ℝ) := lit_of (r38 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (50:ℝ) := lit_of (r44 E) (by norm_num)
theorem n45 (E : Eqs s u f) : f 45 = (-50:ℝ) := lit_of (r45 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (1/10:ℝ) := lit_of (r58 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (1000000:ℝ) := lit_of (r62 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (1/10000:ℝ) := lit_of (r72 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (1000:ℝ) := lit_of (r76 E) (by norm_num)
theorem n80 (E : Eqs s u f) : f 80 = (1/20:ℝ) := lit_of (r80 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (500:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (2000:ℝ) := lit_of (r91 E) (by norm_num)
theorem n101 (E : Eqs s u f) : f 101 = (1/100000:ℝ) := lit_of (r101 E) (by norm_num)
theorem n108 (E : Eqs s u f) : f 108 = (20:ℝ) := lit_of (r108 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (-20:ℝ) := lit_of (r109 E) (by norm_num)
theorem n116 (E : Eqs s u f) : f 116 = (10000000:ℝ) := lit_of (r116 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (-10000000:ℝ) := lit_of (r117 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r155 E) (by norm_num)
theorem n171 (E : Eqs s u f) : f 171 = (3602879701896397/36028797018963968:ℝ) := lit_of (r171 E) (by norm_num)
theorem n172 (E : Eqs s u f) : f 172 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r172 E) (by norm_num)
theorem n173 (E : Eqs s u f) : f 173 = (3602879701896397/72057594037927936:ℝ) := lit_of (r173 E) (by norm_num)
theorem n174 (E : Eqs s u f) : f 174 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r174 E) (by norm_num)
def P40 (f : ℕ → ℝ) : Prop := (f 19 < f 39)
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_if (r40 E) (n36 E) (n19 E) Iff.rfl
def P41 (f : ℕ → ℝ) : Prop := ¬P40 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_not (r41 E) (n36 E) (b40 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 42) ∧ P41 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n19 E) (b41 E)
def P47 (f : ℕ → ℝ) : Prop := (f 19 < f 46)
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_if (r47 E) (n36 E) (n19 E) Iff.rfl
def P48 (f : ℕ → ℝ) : Prop := ¬P47 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_not (r48 E) (n36 E) (b47 E)
def P50 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 49) ∧ P48 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and_not (r50 E) Iff.rfl (n19 E) (b48 E)
def P51 (f : ℕ → ℝ) : Prop := P43 f ∧ P50 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and (r51 E) ((gt_zero (n19 E) rfl).trans (says_pos (b43 E))) (b50 E) (n19 E)
def P53 (f : ℕ → ℝ) : Prop := (f 19 < f 52)
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_if (r53 E) (n36 E) (n19 E) Iff.rfl
def P54 (f : ℕ → ℝ) : Prop := ¬P53 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_not (r54 E) (n36 E) (b53 E)
def P56 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 55) ∧ P54 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and_not (r56 E) Iff.rfl (n19 E) (b54 E)
def P57 (f : ℕ → ℝ) : Prop := P51 f ∧ P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and (r57 E) ((gt_zero (n19 E) rfl).trans (says_pos (b51 E))) (b56 E) (n19 E)
def P60 (f : ℕ → ℝ) : Prop := (f 19 < f 59)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n36 E) (n19 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n36 E) (b60 E)
def P64 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 63) ∧ P61 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n19 E) (b61 E)
def P65 (f : ℕ → ℝ) : Prop := P57 f ∧ P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and (r65 E) ((gt_zero (n19 E) rfl).trans (says_pos (b57 E))) (b64 E) (n19 E)
def P67 (f : ℕ → ℝ) : Prop := (f 19 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n36 E) (n19 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n36 E) (b67 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 69) ∧ P68 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n19 E) (b68 E)
def P71 (f : ℕ → ℝ) : Prop := P65 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n19 E) rfl).trans (says_pos (b65 E))) (b70 E) (n19 E)
def P74 (f : ℕ → ℝ) : Prop := (f 19 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n36 E) (n19 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n36 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n19 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := P71 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n19 E) rfl).trans (says_pos (b71 E))) (b78 E) (n19 E)
def P82 (f : ℕ → ℝ) : Prop := (f 19 < f 81)
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_if (r82 E) (n36 E) (n19 E) Iff.rfl
def P83 (f : ℕ → ℝ) : Prop := ¬P82 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_not (r83 E) (n36 E) (b82 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 84) ∧ P83 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n19 E) (b83 E)
def P86 (f : ℕ → ℝ) : Prop := P79 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n19 E) rfl).trans (says_pos (b79 E))) (b85 E) (n19 E)
def P89 (f : ℕ → ℝ) : Prop := (f 19 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n36 E) (n19 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n36 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 92) ∧ P90 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n19 E) (b90 E)
def P94 (f : ℕ → ℝ) : Prop := P86 f ∧ P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and (r94 E) ((gt_zero (n19 E) rfl).trans (says_pos (b86 E))) (b93 E) (n19 E)
def P96 (f : ℕ → ℝ) : Prop := (f 19 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n36 E) (n19 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n36 E) (b96 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 98) ∧ P97 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n19 E) (b97 E)
def P100 (f : ℕ → ℝ) : Prop := P94 f ∧ P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and (r100 E) ((gt_zero (n19 E) rfl).trans (says_pos (b94 E))) (b99 E) (n19 E)
def P103 (f : ℕ → ℝ) : Prop := (f 19 < f 102)
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_if (r103 E) (n36 E) (n19 E) Iff.rfl
def P104 (f : ℕ → ℝ) : Prop := ¬P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_not (r104 E) (n36 E) (b103 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 105) ∧ P104 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n19 E) (b104 E)
def P107 (f : ℕ → ℝ) : Prop := P100 f ∧ P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and (r107 E) ((gt_zero (n19 E) rfl).trans (says_pos (b100 E))) (b106 E) (n19 E)
def P111 (f : ℕ → ℝ) : Prop := (f 19 < f 110)
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_if (r111 E) (n36 E) (n19 E) Iff.rfl
def P112 (f : ℕ → ℝ) : Prop := ¬P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_not (r112 E) (n36 E) (b111 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 113) ∧ P112 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n19 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := P107 f ∧ P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n19 E) rfl).trans (says_pos (b107 E))) (b114 E) (n19 E)
def P119 (f : ℕ → ℝ) : Prop := (f 19 < f 118)
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_if (r119 E) (n36 E) (n19 E) Iff.rfl
def P120 (f : ℕ → ℝ) : Prop := ¬P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_not (r120 E) (n36 E) (b119 E)
def P122 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 121) ∧ P120 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and_not (r122 E) Iff.rfl (n19 E) (b120 E)
def P123 (f : ℕ → ℝ) : Prop := P115 f ∧ P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and (r123 E) ((gt_zero (n19 E) rfl).trans (says_pos (b115 E))) (b122 E) (n19 E)
def P129 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 128) ∧ P123 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_and_not (r129 E) Iff.rfl (n19 E) (b123 E)
def P157 (f : ℕ → ℝ) : Prop := (f 19 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n36 E) (n19 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 158) ∧ P157 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_and_not (r159 E) Iff.rfl (n19 E) (b157 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 5) ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n19 E) (b159 E)
def P161 (f : ℕ → ℝ) : Prop := P160 f ∧ P129 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n19 E) rfl).trans (says_pos (b160 E))) (b129 E) (n19 E)
def P170 (f : ℕ → ℝ) : Prop := ¬P161 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_unless (r170 E) (n19 E) (n36 E) ((gt_zero (n19 E) rfl).trans (says_pos (b161 E)))
theorem g0 (E : Eqs s u f) : ¬(f 19 < f 39) ↔ ((-100:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r39 E) (n38 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 19 < f 42) ↔ ((s 0) ≤ (100:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r42 E) (l0 E) (n37 E))))
theorem g2 (E : Eqs s u f) : ¬(f 19 < f 46) ↔ ((-50:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r46 E) (n45 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 19 < f 49) ↔ ((s 1) ≤ (50:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r49 E) (l1 E) (n44 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 19 < f 52) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r52 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 19 < f 55) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r55 E) (l2 E) (n36 E))))
theorem g6 (E : Eqs s u f) : ¬(f 19 < f 59) ↔ ((1/10:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r59 E) (n58 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 19 < f 63) ↔ ((u 0) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r63 E) (l6 E) (n62 E))))
theorem g8 (E : Eqs s u f) : ¬(f 19 < f 66) ↔ ((0:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r66 E) (l7 E)).trans (e0 (u 1)))))
theorem g9 (E : Eqs s u f) : ¬(f 19 < f 69) ↔ ((u 1) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r69 E) (l7 E) (n62 E))))
theorem g10 (E : Eqs s u f) : ¬(f 19 < f 73) ↔ ((1/10000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r73 E) (n72 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 19 < f 77) ↔ ((u 2) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r77 E) (l8 E) (n76 E))))
theorem g12 (E : Eqs s u f) : ¬(f 19 < f 81) ↔ ((1/20:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r81 E) (n80 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 19 < f 84) ↔ ((u 3) ≤ (50:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r84 E) (l9 E) (n44 E))))
theorem g14 (E : Eqs s u f) : ¬(f 19 < f 88) ↔ ((500:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 19 < f 92) ↔ ((u 4) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r92 E) (l10 E) (n91 E))))
theorem g16 (E : Eqs s u f) : ¬(f 19 < f 95) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r95 E) (l11 E)).trans (e0 (u 5)))))
theorem g17 (E : Eqs s u f) : ¬(f 19 < f 98) ↔ ((u 5) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r98 E) (l11 E) (n62 E))))
theorem g18 (E : Eqs s u f) : ¬(f 19 < f 102) ↔ ((1/100000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r102 E) (n101 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 19 < f 105) ↔ ((u 6) ≤ (1:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r105 E) (l12 E) (n36 E))))
theorem g20 (E : Eqs s u f) : ¬(f 19 < f 110) ↔ ((-20:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r110 E) (n109 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 19 < f 113) ↔ ((u 7) ≤ (20:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r113 E) (l13 E) (n108 E))))
theorem g22 (E : Eqs s u f) : ¬(f 19 < f 118) ↔ ((-10000000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r118 E) (n117 E) (l14 E))))
theorem g23 (E : Eqs s u f) : ¬(f 19 < f 121) ↔ ((u 8) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r121 E) (l14 E) (n116 E))))
theorem g24 (E : Eqs s u f) : ¬(f 19 < f 158) ↔ ((0:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r158 E) (l5 E)).trans (e0 (s 5)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 19 < f 5) ↔ ((s 5) ≤ (0:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((l5 E).trans (e1 (s 5)))))
noncomputable def p17 (s u : ℕ → ℝ) : ℝ := ((u 2) * ((u 4) * (196133/20000:ℝ)))
theorem t17 (E : Eqs s u f) : f 17 = (p17 s u) := (mul_of (r17 E) (l8 E) (mul_of (r16 E) (l10 E) (n15 E)))
theorem t29 (E : Eqs s u f) : f 29 = (c0 s u) := (add_of (r29 E) (l6 E) (l7 E))
theorem e2 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 * x1) + ((x2 * (x3 * (196133/20000:ℝ))) * (x1 * x1))) - (x4 + x5)) = (((x0 * x1) + (((x3 * (196133/20000:ℝ)) * x2) * (x1 ^ 2))) - (x4 + x5)) := by field_identity
theorem g26 (E : Eqs s u f) : ¬(f 19 < f 128) ↔ ((((u 5) * (u 6)) + ((((u 4) * (196133/20000:ℝ)) * (u 2)) * ((u 6) ^ 2))) ≤ ((u 0) + (u 1))) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((sub_of (r128 E) (add_of (r127 E) (mul_of (r124 E) (l11 E) (l12 E)) (mul_of (r126 E) (t17 E) (mul_of (r125 E) (l12 E) (l12 E)))) (t29 E)).trans (e2 (u 5) (u 6) (u 2) (u 4) (u 0) (u 1)))))
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (100:ℝ) := abs_le_of (r130 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m131 (E : Eqs s u f) (h : Valid s u) : f 131 ≤ (50:ℝ) := abs_le_of (r131 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m132 (E : Eqs s u f) (h : Valid s u) : f 132 ≤ (150:ℝ) := add_bound (r132 E) (m130 E h) (m131 E h) (by norm_num)
theorem m133 (E : Eqs s u f) (h : Valid s u) : f 133 ≤ (1:ℝ) := abs_le_of (r133 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m134 (E : Eqs s u f) (h : Valid s u) : f 134 ≤ (151:ℝ) := add_bound (r134 E) (m132 E h) (m133 E h) (by norm_num)
theorem m135 (E : Eqs s u f) (h : Valid s u) : f 135 ≤ (0:ℝ) := abs_le_of (r135 E) (l5 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m136 (E : Eqs s u f) (h : Valid s u) : f 136 ≤ (151:ℝ) := add_bound (r136 E) (m134 E h) (m135 E h) (by norm_num)
theorem m137 (E : Eqs s u f) (h : Valid s u) : f 137 ≤ (1000000:ℝ) := abs_le_of (r137 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m138 (E : Eqs s u f) (h : Valid s u) : f 138 ≤ (1000151:ℝ) := add_bound (r138 E) (m136 E h) (m137 E h) (by norm_num)
theorem m139 (E : Eqs s u f) (h : Valid s u) : f 139 ≤ (1000000:ℝ) := abs_le_of (r139 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m140 (E : Eqs s u f) (h : Valid s u) : f 140 ≤ (2000151:ℝ) := add_bound (r140 E) (m138 E h) (m139 E h) (by norm_num)
theorem m141 (E : Eqs s u f) (h : Valid s u) : f 141 ≤ (1000:ℝ) := abs_le_of (r141 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m142 (E : Eqs s u f) (h : Valid s u) : f 142 ≤ (2001151:ℝ) := add_bound (r142 E) (m140 E h) (m141 E h) (by norm_num)
theorem m143 (E : Eqs s u f) (h : Valid s u) : f 143 ≤ (50:ℝ) := abs_le_of (r143 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m144 (E : Eqs s u f) (h : Valid s u) : f 144 ≤ (2001201:ℝ) := add_bound (r144 E) (m142 E h) (m143 E h) (by norm_num)
theorem m145 (E : Eqs s u f) (h : Valid s u) : f 145 ≤ (2000:ℝ) := abs_le_of (r145 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m146 (E : Eqs s u f) (h : Valid s u) : f 146 ≤ (2003201:ℝ) := add_bound (r146 E) (m144 E h) (m145 E h) (by norm_num)
theorem m147 (E : Eqs s u f) (h : Valid s u) : f 147 ≤ (1000000:ℝ) := abs_le_of (r147 E) (l11 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m148 (E : Eqs s u f) (h : Valid s u) : f 148 ≤ (3003201:ℝ) := add_bound (r148 E) (m146 E h) (m147 E h) (by norm_num)
theorem m149 (E : Eqs s u f) (h : Valid s u) : f 149 ≤ (1:ℝ) := abs_le_of (r149 E) (l12 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m150 (E : Eqs s u f) (h : Valid s u) : f 150 ≤ (3003202:ℝ) := add_bound (r150 E) (m148 E h) (m149 E h) (by norm_num)
theorem m151 (E : Eqs s u f) (h : Valid s u) : f 151 ≤ (20:ℝ) := abs_le_of (r151 E) (l13 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m152 (E : Eqs s u f) (h : Valid s u) : f 152 ≤ (3003222:ℝ) := add_bound (r152 E) (m150 E h) (m151 E h) (by norm_num)
theorem m153 (E : Eqs s u f) (h : Valid s u) : f 153 ≤ (10000000:ℝ) := abs_le_of (r153 E) (l14 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m154 (E : Eqs s u f) (h : Valid s u) : f 154 ≤ (13003222:ℝ) := add_bound (r154 E) (m152 E h) (m153 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P161 f) : Valid s u := by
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
  have q28 := q26.1
  have q29 := q26.2
  have q30 := q28.1
  have q31 := q28.2
  have q32 := q29.1
  have q33 := q29.2
  have q34 := q27.1
  have q35 := q27.2
  have q36 := q25.1
  have q37 := q25.2
  have q38 := q23.1
  have q39 := q23.2
  have q40 := q21.1
  have q41 := q21.2
  have q42 := q19.1
  have q43 := q19.2
  have q44 := q17.1
  have q45 := q17.2
  have q46 := q15.1
  have q47 := q15.2
  have q48 := q13.1
  have q49 := q13.2
  have q50 := q11.1
  have q51 := q11.2
  have q52 := q9.1
  have q53 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q31) (And.intro ((g1 E).1 q30) (And.intro ((g2 E).1 q33) (And.intro ((g3 E).1 q32) (And.intro ((g4 E).1 q35) (And.intro ((g5 E).1 q34) (And.intro ((g6 E).1 q37) ((g7 E).1 q36)))))))) (And.intro (And.intro ((g8 E).1 q39) (And.intro ((g9 E).1 q38) (And.intro ((g10 E).1 q41) (And.intro ((g11 E).1 q40) (And.intro ((g12 E).1 q43) (And.intro ((g13 E).1 q42) (And.intro ((g14 E).1 q45) ((g15 E).1 q44)))))))) (And.intro ((g16 E).1 q47) (And.intro ((g17 E).1 q46) (And.intro ((g18 E).1 q49) (And.intro ((g19 E).1 q48) (And.intro ((g20 E).1 q51) (And.intro ((g21 E).1 q50) (And.intro ((g22 E).1 q53) ((g23 E).1 q52)))))))))) (And.intro ((g24 E).1 q4) (And.intro ((g25 E).1 q2) ((g26 E).1 q6))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P161 f := by
  have v43 : P43 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v50 : P50 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v51 : P51 f := And.intro v43 v50
  have v56 : P56 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v57 : P57 f := And.intro v51 v56
  have v64 : P64 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v65 : P65 f := And.intro v57 v64
  have v70 : P70 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v71 : P71 f := And.intro v65 v70
  have v78 : P78 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v79 : P79 f := And.intro v71 v78
  have v85 : P85 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v86 : P86 f := And.intro v79 v85
  have v93 : P93 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v94 : P94 f := And.intro v86 v93
  have v99 : P99 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v100 : P100 f := And.intro v94 v99
  have v106 : P106 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v107 : P107 f := And.intro v100 v106
  have v114 : P114 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v115 : P115 f := And.intro v107 v114
  have v122 : P122 f := And.intro ((g23 E).2 h.1.2.2.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.2.2.2.2.2.2.1)
  have v123 : P123 f := And.intro v115 v122
  have v129 : P129 f := And.intro ((g26 E).2 h.2.2.2) v123
  have v159 : P159 f := And.intro ((g24 E).2 h.2.1) ((gt_zero (n19 E) rfl).2 (fits (r156 E) (n155 E) (m154 E h) (by norm_num)))
  have v160 : P160 f := And.intro ((g25 E).2 h.2.2.1) v159
  have v161 : P161 f := And.intro v160 v129
  exact v161
theorem valid (E : Eqs s u f) : f 19 < f 161 ↔ Valid s u :=
  ((gt_zero (n19 E) rfl).trans (says_pos (b161 E))).trans ⟨back E, forth E⟩
theorem t20 (E : Eqs s u f) : f 20 = (max ((u 7) - (s 0)) (0:ℝ)) := (max_of (r20 E) (sub_of (r18 E) (l13 E) (l0 E)) (n19 E))
theorem t22 (E : Eqs s u f) : f 22 = (c1 s u) := ((min_sel (r22 E) (n19 E) (sub_of (r21 E) (t20 E) (l9 E)) (l9 E) (t20 E)))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * (x1 * (196133/20000:ℝ))) * x2) = (((x1 * (196133/20000:ℝ)) * x0) * x2) := by field_identity
theorem t23 (E : Eqs s u f) : f 23 = (c2 s u) := ((mul_of (r23 E) (t17 E) (t22 E)).trans (e3 (u 2) (u 4) (c1 s u)))
theorem e4 (x0 x1 x2 x3 x4 : ℝ) : (x0 + ((x1 - (x2 * (196133/20000:ℝ))) - (x3 * x4))) = (((x1 - (x2 * (196133/20000:ℝ))) - (x4 * x3)) + x0) := by field_identity
theorem t28 (E : Eqs s u f) : f 28 = (c3 s u) := ((add_of (r28 E) (l14 E) (sub_of (r27 E) (sub_of (r25 E) (t23 E) (mul_of (r24 E) (l6 E) (n15 E))) (mul_of (r26 E) (l1 E) (l11 E)))).trans (e4 (u 8) (c2 s u) (u 0) (s 1) (u 5)))
theorem e5 (x0 x1 x2 x3 : ℝ) : (x0 + (x1 * (x2 * (x3⁻¹)))) = (x0 + (x1 * (x2 / x3))) := by field_identity
theorem t33 (E : Eqs s u f) : f 33 = (c4 s u) := ((add_of (r33 E) (l1 E) (mul_of (r32 E) (l12 E) (mul_of (r31 E) (t28 E) (rcp_of (r30 E) (t29 E))))).trans (e5 (s 1) (u 6) (c3 s u) (c0 s u)))
theorem t35 (E : Eqs s u f) : f 35 = (c5 s u) := (add_of (r35 E) (l0 E) (mul_of (r34 E) (l12 E) (t33 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 162 = (c5 s u) := (pick_yes (r162 E) (valid E) h).trans (t35 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 162 = (s 0) := (pick_no (r162 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 5 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 163 = (c4 s u) := (pick_yes (r163 E) (valid E) h).trans (t33 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 163 = (s 1) := (pick_no (r163 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 5 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t166 (E : Eqs s u f) : f 166 = (c8 s u) := (unless_of (r166 E) ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r165 E) (l9 E) (sub_of (r164 E) (l13 E) (t35 E))))) (l2 E) (n36 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 167 = (c8 s u) := (pick_yes (r167 E) (valid E) h).trans (t166 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 167 = (s 2) := (pick_no (r167 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 5 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 168 = (c6 s u) := (pick_yes (r168 E) (valid E) h).trans (t23 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 168 = (s 3) := (pick_no (r168 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 5 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 169 = (c7 s u) := (pick_yes (r169 E) (valid E) h).trans (t22 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 169 = (s 4) := (pick_no (r169 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 5 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 170 = (0:ℝ) := (pick_yes (r170 E) (valid E) h).trans (n19 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 170 = (1:ℝ) := (pick_no (r170 E) (valid E) h).trans (n36 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 5 then 1 else s 5 := (w5 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 47522187239451639288311016020602658667132234921639936 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 163688183381061126838812701264223698201601883734016 k = true → prog.defR s u k := closed_sound (C := 163688183381061126838812701264223698201601883734016) (K := []) (N := [29]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t29 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg (le_trans (le_refl (0:ℝ)) h.1.2.2.1) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1))) (mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (by norm_num : (0:ℝ) < (196133/20000:ℝ))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.1.2.2.1)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) 2))) h.2.2.2)))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 35 := dV h 35 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 147) (c := .gt) (a := 161) (b := 19) (x := 35) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 161 (by decide +kernel) (by decide +kernel)) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 33 := dV h 33 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 148) (c := .gt) (a := 161) (b := 19) (x := 33) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 161 (by decide +kernel) (by decide +kernel)) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 166 := dV h 166 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 152) (c := .gt) (a := 161) (b := 19) (x := 166) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 161 (by decide +kernel) (by decide +kernel)) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 168 (by decide +kernel) (by decide +kernel))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 169 (by decide +kernel) (by decide +kernel))
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := (dU s u 170 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 6 9 5 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 5 then 1 else s j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 6 9 5 Valid next := judged

#print axioms verdict
