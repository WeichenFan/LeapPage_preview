import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract supercap_bus, SHA-256 a13494aede495983f0877e86bae6f292d40c92d2d0f55c9e17079397cbc3e537. `s j` are the states, `u k` the inputs:
(s 0) q_cap
(s 1) T
(s 2) overvolt
(s 3) v_term
(s 4) P_loss
(s 5) invalid
(u 0) C_cap
(u 1) R_esr
(u 2) G_leak
(u 3) V_max
(u 4) C_th
(u 5) G_th
(u 6) Ta
(u 7) dt
(u 8) I_bus
-/

/-- v_cap -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((s 0) / (u 0))
/-- I_leak -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 2) * (c0 s u))
/-- P_diss -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 1) * ((u 8) ^ 2)) + ((u 2) * ((c0 s u) ^ 2)))
/-- Q_cool -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 5) * ((s 1) - (u 6)))
/-- next.q_cap -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * ((u 8) - (c1 s u))))
/-- next.T -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (((c2 s u) - (c3 s u)) / (u 4))))
/-- next.v_term -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((c0 s u) + ((u 1) * (u 8)))
/-- next.P_loss -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.overvolt -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (sel (((u 0) * (u 3)) < (c4 s u)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1000000:ℝ)) ∧ ((200:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (500:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/100:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (100000:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (100:ℝ)) ∧ ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (10:ℝ)) ∧ ((1:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1000:ℝ)) ∧ ((1:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1000000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1000:ℝ)) ∧ ((200:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (400:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (10:ℝ)) ∧ ((-1000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (0:ℝ)) ∧ (((u 7) * (u 2)) ≤ (u 0)) ∧ (((u 7) * (u 5)) ≤ (u 4)) ∧ ((0:ℝ) ≤ (((s 0) * ((u 0) - ((u 7) * (u 2)))) + (((u 7) * (u 0)) * (u 8))))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c4 s u), (c5 s u), (c8 s u), (c6 s u), (c7 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨6, 9, [
    .una .rcp 6,
    .bin .mul 0 15,
    .bin .mul 8 16,
    .bin .sub 14 17,
    .bin .mul 13 18,
    .bin .add 0 19,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 23 22 21 22,
    .bin .sub 21 24,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 0 26,
    .ite .gt 27 22 22 25,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 29 1,
    .ite .gt 30 22 21 22,
    .bin .sub 21 31,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 1 33,
    .ite .gt 34 22 22 32,
    .ite .gt 28 22 35 22,
    .una .neg 2,
    .ite .gt 37 22 21 22,
    .bin .sub 21 38,
    .bin .sub 2 21,
    .ite .gt 40 22 22 39,
    .ite .gt 36 22 41 22,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 43 6,
    .ite .gt 44 22 21 22,
    .bin .sub 21 45,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 6 47,
    .ite .gt 48 22 22 46,
    .ite .gt 42 22 49 22,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 51 7,
    .ite .gt 52 22 21 22,
    .bin .sub 21 53,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 7 55,
    .ite .gt 56 22 22 54,
    .ite .gt 50 22 57 22,
    .una .neg 8,
    .ite .gt 59 22 21 22,
    .bin .sub 21 60,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 62,
    .ite .gt 63 22 22 61,
    .ite .gt 58 22 64 22,
    .bin .sub 21 9,
    .ite .gt 66 22 21 22,
    .bin .sub 21 67,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 9 69,
    .ite .gt 70 22 22 68,
    .ite .gt 65 22 71 22,
    .bin .sub 21 10,
    .ite .gt 73 22 21 22,
    .bin .sub 21 74,
    .bin .sub 10 26,
    .ite .gt 76 22 22 75,
    .ite .gt 72 22 77 22,
    .una .neg 11,
    .ite .gt 79 22 21 22,
    .bin .sub 21 80,
    .bin .sub 11 69,
    .ite .gt 82 22 22 81,
    .ite .gt 78 22 83 22,
    .bin .sub 29 12,
    .ite .gt 85 22 21 22,
    .bin .sub 21 86,
    .lit 0x4079000000000000 (400) 1,
    .bin .sub 12 88,
    .ite .gt 89 22 22 87,
    .ite .gt 84 22 90 22,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 92 13,
    .ite .gt 93 22 21 22,
    .bin .sub 21 94,
    .bin .sub 13 62,
    .ite .gt 96 22 22 95,
    .ite .gt 91 22 97 22,
    .lit 0xc08f400000000000 (-1000) 1,
    .bin .sub 99 14,
    .ite .gt 100 22 21 22,
    .bin .sub 21 101,
    .bin .sub 14 69,
    .ite .gt 103 22 22 102,
    .ite .gt 98 22 104 22,
    .bin .mul 8 13,
    .bin .sub 106 6,
    .ite .gt 107 22 22 105,
    .bin .mul 11 13,
    .bin .sub 109 10,
    .ite .gt 110 22 22 108,
    .bin .sub 6 106,
    .bin .mul 0 112,
    .bin .mul 6 13,
    .bin .mul 14 114,
    .bin .add 113 115,
    .una .neg 116,
    .ite .gt 117 22 22 111,
    .una .abs 0,
    .una .abs 1,
    .bin .add 119 120,
    .una .abs 2,
    .bin .add 121 122,
    .una .abs 5,
    .bin .add 123 124,
    .una .abs 6,
    .bin .add 125 126,
    .una .abs 7,
    .bin .add 127 128,
    .una .abs 8,
    .bin .add 129 130,
    .una .abs 9,
    .bin .add 131 132,
    .una .abs 10,
    .bin .add 133 134,
    .una .abs 11,
    .bin .add 135 136,
    .una .abs 12,
    .bin .add 137 138,
    .una .abs 13,
    .bin .add 139 140,
    .una .abs 14,
    .bin .add 141 142,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 144 143,
    .ite .gt 145 22 21 22,
    .una .neg 5,
    .ite .gt 147 22 22 146,
    .ite .gt 5 22 22 148,
    .ite .gt 149 22 118 22,
    .ite .gt 150 22 20 0,
    .bin .mul 14 14,
    .bin .mul 7 152,
    .bin .mul 16 16,
    .bin .mul 8 154,
    .bin .add 153 155,
    .bin .sub 1 12,
    .bin .mul 11 157,
    .bin .sub 156 158,
    .una .rcp 10,
    .bin .mul 159 160,
    .bin .mul 13 161,
    .bin .add 1 162,
    .ite .gt 150 22 163 1,
    .bin .mul 6 9,
    .bin .sub 20 165,
    .ite .gt 166 22 21 2,
    .ite .gt 150 22 167 2,
    .bin .mul 7 14,
    .bin .add 16 169,
    .ite .gt 150 22 170 3,
    .ite .gt 150 22 156 4,
    .ite .gt 150 22 22 21,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696],
  [151, 164, 168, 171, 172, 173], [⟨.ge, 0, 22⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 29⟩, ⟨.le, 1, 33⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 21⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 22⟩, ⟨.ge, 6, 174⟩, ⟨.le, 6, 47⟩, ⟨.ge, 7, 175⟩, ⟨.le, 7, 55⟩, ⟨.ge, 8, 22⟩, ⟨.le, 8, 62⟩, ⟨.ge, 9, 21⟩, ⟨.le, 9, 69⟩, ⟨.ge, 10, 21⟩, ⟨.le, 10, 26⟩, ⟨.ge, 11, 22⟩, ⟨.le, 11, 69⟩, ⟨.ge, 12, 29⟩, ⟨.le, 12, 88⟩, ⟨.ge, 13, 176⟩, ⟨.le, 13, 62⟩, ⟨.ge, 14, 99⟩, ⟨.le, 14, 69⟩]⟩

def B0 : List Node := [.una .rcp 6, .bin .mul 0 15, .bin .mul 8 16, .bin .sub 14 17, .bin .mul 13 18, .bin .add 0 19, .lit 0x3ff0000000000000 (1) 1, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 23 22 21 22, .bin .sub 21 24, .lit 0x412e848000000000 (1000000) 1, .bin .sub 0 26, .ite .gt 27 22 22 25, .lit 0x4069000000000000 (200) 1, .bin .sub 29 1, .ite .gt 30 22 21 22, .bin .sub 21 31, .lit 0x407f400000000000 (500) 1, .bin .sub 1 33, .ite .gt 34 22 22 32, .ite .gt 28 22 35 22, .una .neg 2, .ite .gt 37 22 21 22, .bin .sub 21 38]
def B1 : List Node := [.bin .sub 2 21, .ite .gt 40 22 22 39, .ite .gt 36 22 41 22, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 43 6, .ite .gt 44 22 21 22, .bin .sub 21 45, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 6 47, .ite .gt 48 22 22 46, .ite .gt 42 22 49 22, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 51 7, .ite .gt 52 22 21 22, .bin .sub 21 53, .lit 0x4059000000000000 (100) 1, .bin .sub 7 55, .ite .gt 56 22 22 54, .ite .gt 50 22 57 22, .una .neg 8, .ite .gt 59 22 21 22, .bin .sub 21 60, .lit 0x4024000000000000 (10) 1, .bin .sub 8 62, .ite .gt 63 22 22 61]
def B2 : List Node := [.ite .gt 58 22 64 22, .bin .sub 21 9, .ite .gt 66 22 21 22, .bin .sub 21 67, .lit 0x408f400000000000 (1000) 1, .bin .sub 9 69, .ite .gt 70 22 22 68, .ite .gt 65 22 71 22, .bin .sub 21 10, .ite .gt 73 22 21 22, .bin .sub 21 74, .bin .sub 10 26, .ite .gt 76 22 22 75, .ite .gt 72 22 77 22, .una .neg 11, .ite .gt 79 22 21 22, .bin .sub 21 80, .bin .sub 11 69, .ite .gt 82 22 22 81, .ite .gt 78 22 83 22, .bin .sub 29 12, .ite .gt 85 22 21 22, .bin .sub 21 86, .lit 0x4079000000000000 (400) 1, .bin .sub 12 88]
def B3 : List Node := [.ite .gt 89 22 22 87, .ite .gt 84 22 90 22, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 92 13, .ite .gt 93 22 21 22, .bin .sub 21 94, .bin .sub 13 62, .ite .gt 96 22 22 95, .ite .gt 91 22 97 22, .lit 0xc08f400000000000 (-1000) 1, .bin .sub 99 14, .ite .gt 100 22 21 22, .bin .sub 21 101, .bin .sub 14 69, .ite .gt 103 22 22 102, .ite .gt 98 22 104 22, .bin .mul 8 13, .bin .sub 106 6, .ite .gt 107 22 22 105, .bin .mul 11 13, .bin .sub 109 10, .ite .gt 110 22 22 108, .bin .sub 6 106, .bin .mul 0 112, .bin .mul 6 13]
def B4 : List Node := [.bin .mul 14 114, .bin .add 113 115, .una .neg 116, .ite .gt 117 22 22 111, .una .abs 0, .una .abs 1, .bin .add 119 120, .una .abs 2, .bin .add 121 122, .una .abs 5, .bin .add 123 124, .una .abs 6, .bin .add 125 126, .una .abs 7, .bin .add 127 128, .una .abs 8, .bin .add 129 130, .una .abs 9, .bin .add 131 132, .una .abs 10, .bin .add 133 134, .una .abs 11, .bin .add 135 136, .una .abs 12, .bin .add 137 138]
def B5 : List Node := [.una .abs 13, .bin .add 139 140, .una .abs 14, .bin .add 141 142, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 144 143, .ite .gt 145 22 21 22, .una .neg 5, .ite .gt 147 22 22 146, .ite .gt 5 22 22 148, .ite .gt 149 22 118 22, .ite .gt 150 22 20 0, .bin .mul 14 14, .bin .mul 7 152, .bin .mul 16 16, .bin .mul 8 154, .bin .add 153 155, .bin .sub 1 12, .bin .mul 11 157, .bin .sub 156 158, .una .rcp 10, .bin .mul 159 160, .bin .mul 13 161, .bin .add 1 162, .ite .gt 150 22 163 1]
def B6 : List Node := [.bin .mul 6 9, .bin .sub 20 165, .ite .gt 166 22 21 2, .ite .gt 150 22 167 2, .bin .mul 7 14, .bin .add 16 169, .ite .gt 150 22 170 3, .ite .gt 150 22 156 4, .ite .gt 150 22 22 21, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696]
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
theorem S0 (E : Eqs s u f) : f 15 = (f 6)⁻¹ ∧ f 16 = f 0 * f 15 ∧ f 17 = f 8 * f 16 ∧ f 18 = f 14 - f 17 ∧ f 19 = f 13 * f 18 ∧ f 20 = f 0 + f 19 ∧ f 21 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 22 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = -f 0 ∧ f 24 = sel (f 22 < f 23) (f 21) (f 22) ∧ f 25 = f 21 - f 24 ∧ f 26 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 0 - f 26 ∧ f 28 = sel (f 22 < f 27) (f 22) (f 25) ∧ f 29 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 30 = f 29 - f 1 ∧ f 31 = sel (f 22 < f 30) (f 21) (f 22) ∧ f 32 = f 21 - f 31 ∧ f 33 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 34 = f 1 - f 33 ∧ f 35 = sel (f 22 < f 34) (f 22) (f 32) ∧ f 36 = sel (f 22 < f 28) (f 35) (f 22) ∧ f 37 = -f 2 ∧ f 38 = sel (f 22 < f 37) (f 21) (f 22) ∧ f 39 = f 21 - f 38 ∧ True := (k0 E).1
theorem r15 (E : Eqs s u f) : f 15 = (f 6)⁻¹ := (S0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 0 * f 15 := (S0 E).2.1
theorem r17 (E : Eqs s u f) : f 17 = f 8 * f 16 := (S0 E).2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 14 - f 17 := (S0 E).2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 13 * f 18 := (S0 E).2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 0 + f 19 := (S0 E).2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = -f 0 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 22 < f 23) (f 21) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 21 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 0 - f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 22 < f 27) (f 22) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 29 - f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 22 < f 30) (f 21) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 21 - f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 1 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 22 < f 34) (f 22) (f 32) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 22 < f 28) (f 35) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = -f 2 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 22 < f 37) (f 21) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 21 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 40 = f 2 - f 21 ∧ f 41 = sel (f 22 < f 40) (f 22) (f 39) ∧ f 42 = sel (f 22 < f 36) (f 41) (f 22) ∧ f 43 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 44 = f 43 - f 6 ∧ f 45 = sel (f 22 < f 44) (f 21) (f 22) ∧ f 46 = f 21 - f 45 ∧ f 47 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 48 = f 6 - f 47 ∧ f 49 = sel (f 22 < f 48) (f 22) (f 46) ∧ f 50 = sel (f 22 < f 42) (f 49) (f 22) ∧ f 51 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 52 = f 51 - f 7 ∧ f 53 = sel (f 22 < f 52) (f 21) (f 22) ∧ f 54 = f 21 - f 53 ∧ f 55 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 56 = f 7 - f 55 ∧ f 57 = sel (f 22 < f 56) (f 22) (f 54) ∧ f 58 = sel (f 22 < f 50) (f 57) (f 22) ∧ f 59 = -f 8 ∧ f 60 = sel (f 22 < f 59) (f 21) (f 22) ∧ f 61 = f 21 - f 60 ∧ f 62 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = f 8 - f 62 ∧ f 64 = sel (f 22 < f 63) (f 22) (f 61) ∧ True := (k1 E).1
theorem r40 (E : Eqs s u f) : f 40 = f 2 - f 21 := (S1 E).1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 22 < f 40) (f 22) (f 39) := (S1 E).2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 22 < f 36) (f 41) (f 22) := (S1 E).2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S1 E).2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 43 - f 6 := (S1 E).2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 22 < f 44) (f 21) (f 22) := (S1 E).2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 21 - f 45 := (S1 E).2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 6 - f 47 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 22 < f 48) (f 22) (f 46) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 22 < f 42) (f 49) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 51 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 22 < f 52) (f 21) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 21 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 7 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 22 < f 56) (f 22) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 22 < f 50) (f 57) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = -f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 22 < f 59) (f 21) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 21 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 8 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 22 < f 63) (f 22) (f 61) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 65 = sel (f 22 < f 58) (f 64) (f 22) ∧ f 66 = f 21 - f 9 ∧ f 67 = sel (f 22 < f 66) (f 21) (f 22) ∧ f 68 = f 21 - f 67 ∧ f 69 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 70 = f 9 - f 69 ∧ f 71 = sel (f 22 < f 70) (f 22) (f 68) ∧ f 72 = sel (f 22 < f 65) (f 71) (f 22) ∧ f 73 = f 21 - f 10 ∧ f 74 = sel (f 22 < f 73) (f 21) (f 22) ∧ f 75 = f 21 - f 74 ∧ f 76 = f 10 - f 26 ∧ f 77 = sel (f 22 < f 76) (f 22) (f 75) ∧ f 78 = sel (f 22 < f 72) (f 77) (f 22) ∧ f 79 = -f 11 ∧ f 80 = sel (f 22 < f 79) (f 21) (f 22) ∧ f 81 = f 21 - f 80 ∧ f 82 = f 11 - f 69 ∧ f 83 = sel (f 22 < f 82) (f 22) (f 81) ∧ f 84 = sel (f 22 < f 78) (f 83) (f 22) ∧ f 85 = f 29 - f 12 ∧ f 86 = sel (f 22 < f 85) (f 21) (f 22) ∧ f 87 = f 21 - f 86 ∧ f 88 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 89 = f 12 - f 88 ∧ True := (k2 E).1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 22 < f 58) (f 64) (f 22) := (S2 E).1
theorem r66 (E : Eqs s u f) : f 66 = f 21 - f 9 := (S2 E).2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 22 < f 66) (f 21) (f 22) := (S2 E).2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 21 - f 67 := (S2 E).2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 9 - f 69 := (S2 E).2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 22 < f 70) (f 22) (f 68) := (S2 E).2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 22 < f 65) (f 71) (f 22) := (S2 E).2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 21 - f 10 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 22 < f 73) (f 21) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 21 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 10 - f 26 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 22 < f 76) (f 22) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 22 < f 72) (f 77) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = -f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 22 < f 79) (f 21) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 21 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 11 - f 69 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 22 < f 82) (f 22) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 22 < f 78) (f 83) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 29 - f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 22 < f 85) (f 21) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 21 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 12 - f 88 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 90 = sel (f 22 < f 89) (f 22) (f 87) ∧ f 91 = sel (f 22 < f 84) (f 90) (f 22) ∧ f 92 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 93 = f 92 - f 13 ∧ f 94 = sel (f 22 < f 93) (f 21) (f 22) ∧ f 95 = f 21 - f 94 ∧ f 96 = f 13 - f 62 ∧ f 97 = sel (f 22 < f 96) (f 22) (f 95) ∧ f 98 = sel (f 22 < f 91) (f 97) (f 22) ∧ f 99 = (((-1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 100 = f 99 - f 14 ∧ f 101 = sel (f 22 < f 100) (f 21) (f 22) ∧ f 102 = f 21 - f 101 ∧ f 103 = f 14 - f 69 ∧ f 104 = sel (f 22 < f 103) (f 22) (f 102) ∧ f 105 = sel (f 22 < f 98) (f 104) (f 22) ∧ f 106 = f 8 * f 13 ∧ f 107 = f 106 - f 6 ∧ f 108 = sel (f 22 < f 107) (f 22) (f 105) ∧ f 109 = f 11 * f 13 ∧ f 110 = f 109 - f 10 ∧ f 111 = sel (f 22 < f 110) (f 22) (f 108) ∧ f 112 = f 6 - f 106 ∧ f 113 = f 0 * f 112 ∧ f 114 = f 6 * f 13 ∧ True := (k3 E).1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 22 < f 89) (f 22) (f 87) := (S3 E).1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 22 < f 84) (f 90) (f 22) := (S3 E).2.1
theorem r92 (E : Eqs s u f) : f 92 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 92 - f 13 := (S3 E).2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 22 < f 93) (f 21) (f 22) := (S3 E).2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 21 - f 94 := (S3 E).2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 13 - f 62 := (S3 E).2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 22 < f 96) (f 22) (f 95) := (S3 E).2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 22 < f 91) (f 97) (f 22) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((-1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 99 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 22 < f 100) (f 21) (f 22) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 21 - f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 14 - f 69 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 22 < f 103) (f 22) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 22 < f 98) (f 104) (f 22) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 8 * f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 106 - f 6 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 22 < f 107) (f 22) (f 105) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 11 * f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 109 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 22 < f 110) (f 22) (f 108) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 6 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 0 * f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 6 * f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 115 = f 14 * f 114 ∧ f 116 = f 113 + f 115 ∧ f 117 = -f 116 ∧ f 118 = sel (f 22 < f 117) (f 22) (f 111) ∧ f 119 = |f 0| ∧ f 120 = |f 1| ∧ f 121 = f 119 + f 120 ∧ f 122 = |f 2| ∧ f 123 = f 121 + f 122 ∧ f 124 = |f 5| ∧ f 125 = f 123 + f 124 ∧ f 126 = |f 6| ∧ f 127 = f 125 + f 126 ∧ f 128 = |f 7| ∧ f 129 = f 127 + f 128 ∧ f 130 = |f 8| ∧ f 131 = f 129 + f 130 ∧ f 132 = |f 9| ∧ f 133 = f 131 + f 132 ∧ f 134 = |f 10| ∧ f 135 = f 133 + f 134 ∧ f 136 = |f 11| ∧ f 137 = f 135 + f 136 ∧ f 138 = |f 12| ∧ f 139 = f 137 + f 138 ∧ True := (k4 E).1
theorem r115 (E : Eqs s u f) : f 115 = f 14 * f 114 := (S4 E).1
theorem r116 (E : Eqs s u f) : f 116 = f 113 + f 115 := (S4 E).2.1
theorem r117 (E : Eqs s u f) : f 117 = -f 116 := (S4 E).2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 22 < f 117) (f 22) (f 111) := (S4 E).2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = |f 0| := (S4 E).2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = |f 1| := (S4 E).2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 119 + f 120 := (S4 E).2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = |f 2| := (S4 E).2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 121 + f 122 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = |f 5| := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 123 + f 124 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = |f 6| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 125 + f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = |f 7| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 127 + f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = |f 8| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 129 + f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = |f 9| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 131 + f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = |f 10| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 133 + f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = |f 11| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 135 + f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = |f 12| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 137 + f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 140 = |f 13| ∧ f 141 = f 139 + f 140 ∧ f 142 = |f 14| ∧ f 143 = f 141 + f 142 ∧ f 144 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 145 = f 144 - f 143 ∧ f 146 = sel (f 22 < f 145) (f 21) (f 22) ∧ f 147 = -f 5 ∧ f 148 = sel (f 22 < f 147) (f 22) (f 146) ∧ f 149 = sel (f 22 < f 5) (f 22) (f 148) ∧ f 150 = sel (f 22 < f 149) (f 118) (f 22) ∧ f 151 = sel (f 22 < f 150) (f 20) (f 0) ∧ f 152 = f 14 * f 14 ∧ f 153 = f 7 * f 152 ∧ f 154 = f 16 * f 16 ∧ f 155 = f 8 * f 154 ∧ f 156 = f 153 + f 155 ∧ f 157 = f 1 - f 12 ∧ f 158 = f 11 * f 157 ∧ f 159 = f 156 - f 158 ∧ f 160 = (f 10)⁻¹ ∧ f 161 = f 159 * f 160 ∧ f 162 = f 13 * f 161 ∧ f 163 = f 1 + f 162 ∧ f 164 = sel (f 22 < f 150) (f 163) (f 1) ∧ True := (k5 E).1
theorem r140 (E : Eqs s u f) : f 140 = |f 13| := (S5 E).1
theorem r141 (E : Eqs s u f) : f 141 = f 139 + f 140 := (S5 E).2.1
theorem r142 (E : Eqs s u f) : f 142 = |f 14| := (S5 E).2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 141 + f 142 := (S5 E).2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 144 - f 143 := (S5 E).2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 22 < f 145) (f 21) (f 22) := (S5 E).2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = -f 5 := (S5 E).2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 22 < f 147) (f 22) (f 146) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 22 < f 5) (f 22) (f 148) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 22 < f 149) (f 118) (f 22) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 22 < f 150) (f 20) (f 0) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 14 * f 14 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 7 * f 152 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 16 * f 16 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 8 * f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 153 + f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 1 - f 12 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 11 * f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 156 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = (f 10)⁻¹ := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 159 * f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 13 * f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 1 + f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 22 < f 150) (f 163) (f 1) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 165 = f 6 * f 9 ∧ f 166 = f 20 - f 165 ∧ f 167 = sel (f 22 < f 166) (f 21) (f 2) ∧ f 168 = sel (f 22 < f 150) (f 167) (f 2) ∧ f 169 = f 7 * f 14 ∧ f 170 = f 16 + f 169 ∧ f 171 = sel (f 22 < f 150) (f 170) (f 3) ∧ f 172 = sel (f 22 < f 150) (f 156) (f 4) ∧ f 173 = sel (f 22 < f 150) (f 22) (f 21) ∧ f 174 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 175 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 176 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ True := a6 E
theorem r165 (E : Eqs s u f) : f 165 = f 6 * f 9 := (S6 E).1
theorem r166 (E : Eqs s u f) : f 166 = f 20 - f 165 := (S6 E).2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 22 < f 166) (f 21) (f 2) := (S6 E).2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 22 < f 150) (f 167) (f 2) := (S6 E).2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 7 * f 14 := (S6 E).2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 16 + f 169 := (S6 E).2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 22 < f 150) (f 170) (f 3) := (S6 E).2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 22 < f 150) (f 156) (f 4) := (S6 E).2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 22 < f 150) (f 22) (f 21) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n21 (E : Eqs s u f) : f 21 = (1:ℝ) := lit_of (r21 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (0:ℝ) := lit_of (r22 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (1000000:ℝ) := lit_of (r26 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (200:ℝ) := lit_of (r29 E) (by norm_num)
theorem n33 (E : Eqs s u f) : f 33 = (500:ℝ) := lit_of (r33 E) (by norm_num)
theorem n43 (E : Eqs s u f) : f 43 = (1/100:ℝ) := lit_of (r43 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (100000:ℝ) := lit_of (r47 E) (by norm_num)
theorem n51 (E : Eqs s u f) : f 51 = (1/100000:ℝ) := lit_of (r51 E) (by norm_num)
theorem n55 (E : Eqs s u f) : f 55 = (100:ℝ) := lit_of (r55 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (10:ℝ) := lit_of (r62 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (1000:ℝ) := lit_of (r69 E) (by norm_num)
theorem n88 (E : Eqs s u f) : f 88 = (400:ℝ) := lit_of (r88 E) (by norm_num)
theorem n92 (E : Eqs s u f) : f 92 = (1/1000000:ℝ) := lit_of (r92 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (-1000:ℝ) := lit_of (r99 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r144 E) (by norm_num)
theorem n174 (E : Eqs s u f) : f 174 = (5764607523034235/576460752303423488:ℝ) := lit_of (r174 E) (by norm_num)
theorem n175 (E : Eqs s u f) : f 175 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r175 E) (by norm_num)
theorem n176 (E : Eqs s u f) : f 176 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r176 E) (by norm_num)
def P24 (f : ℕ → ℝ) : Prop := (f 22 < f 23)
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_if (r24 E) (n21 E) (n22 E) Iff.rfl
def P25 (f : ℕ → ℝ) : Prop := ¬P24 f
theorem b25 (E : Eqs s u f) : Says (f 25) (P25 f) := says_not (r25 E) (n21 E) (b24 E)
def P28 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 27) ∧ P25 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n22 E) (b25 E)
def P31 (f : ℕ → ℝ) : Prop := (f 22 < f 30)
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_if (r31 E) (n21 E) (n22 E) Iff.rfl
def P32 (f : ℕ → ℝ) : Prop := ¬P31 f
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_not (r32 E) (n21 E) (b31 E)
def P35 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 34) ∧ P32 f
theorem b35 (E : Eqs s u f) : Says (f 35) (P35 f) := says_and_not (r35 E) Iff.rfl (n22 E) (b32 E)
def P36 (f : ℕ → ℝ) : Prop := P28 f ∧ P35 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and (r36 E) ((gt_zero (n22 E) rfl).trans (says_pos (b28 E))) (b35 E) (n22 E)
def P38 (f : ℕ → ℝ) : Prop := (f 22 < f 37)
theorem b38 (E : Eqs s u f) : Says (f 38) (P38 f) := says_if (r38 E) (n21 E) (n22 E) Iff.rfl
def P39 (f : ℕ → ℝ) : Prop := ¬P38 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_not (r39 E) (n21 E) (b38 E)
def P41 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 40) ∧ P39 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n22 E) (b39 E)
def P42 (f : ℕ → ℝ) : Prop := P36 f ∧ P41 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and (r42 E) ((gt_zero (n22 E) rfl).trans (says_pos (b36 E))) (b41 E) (n22 E)
def P45 (f : ℕ → ℝ) : Prop := (f 22 < f 44)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n21 E) (n22 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n21 E) (b45 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 48) ∧ P46 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n22 E) (b46 E)
def P50 (f : ℕ → ℝ) : Prop := P42 f ∧ P49 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and (r50 E) ((gt_zero (n22 E) rfl).trans (says_pos (b42 E))) (b49 E) (n22 E)
def P53 (f : ℕ → ℝ) : Prop := (f 22 < f 52)
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_if (r53 E) (n21 E) (n22 E) Iff.rfl
def P54 (f : ℕ → ℝ) : Prop := ¬P53 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_not (r54 E) (n21 E) (b53 E)
def P57 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 56) ∧ P54 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n22 E) (b54 E)
def P58 (f : ℕ → ℝ) : Prop := P50 f ∧ P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and (r58 E) ((gt_zero (n22 E) rfl).trans (says_pos (b50 E))) (b57 E) (n22 E)
def P60 (f : ℕ → ℝ) : Prop := (f 22 < f 59)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n21 E) (n22 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n21 E) (b60 E)
def P64 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 63) ∧ P61 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n22 E) (b61 E)
def P65 (f : ℕ → ℝ) : Prop := P58 f ∧ P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and (r65 E) ((gt_zero (n22 E) rfl).trans (says_pos (b58 E))) (b64 E) (n22 E)
def P67 (f : ℕ → ℝ) : Prop := (f 22 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n21 E) (n22 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n21 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 70) ∧ P68 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and_not (r71 E) Iff.rfl (n22 E) (b68 E)
def P72 (f : ℕ → ℝ) : Prop := P65 f ∧ P71 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and (r72 E) ((gt_zero (n22 E) rfl).trans (says_pos (b65 E))) (b71 E) (n22 E)
def P74 (f : ℕ → ℝ) : Prop := (f 22 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n21 E) (n22 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n21 E) (b74 E)
def P77 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 76) ∧ P75 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and_not (r77 E) Iff.rfl (n22 E) (b75 E)
def P78 (f : ℕ → ℝ) : Prop := P72 f ∧ P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and (r78 E) ((gt_zero (n22 E) rfl).trans (says_pos (b72 E))) (b77 E) (n22 E)
def P80 (f : ℕ → ℝ) : Prop := (f 22 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n21 E) (n22 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n21 E) (b80 E)
def P83 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 82) ∧ P81 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_and_not (r83 E) Iff.rfl (n22 E) (b81 E)
def P84 (f : ℕ → ℝ) : Prop := P78 f ∧ P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and (r84 E) ((gt_zero (n22 E) rfl).trans (says_pos (b78 E))) (b83 E) (n22 E)
def P86 (f : ℕ → ℝ) : Prop := (f 22 < f 85)
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_if (r86 E) (n21 E) (n22 E) Iff.rfl
def P87 (f : ℕ → ℝ) : Prop := ¬P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_not (r87 E) (n21 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 89) ∧ P87 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and_not (r90 E) Iff.rfl (n22 E) (b87 E)
def P91 (f : ℕ → ℝ) : Prop := P84 f ∧ P90 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and (r91 E) ((gt_zero (n22 E) rfl).trans (says_pos (b84 E))) (b90 E) (n22 E)
def P94 (f : ℕ → ℝ) : Prop := (f 22 < f 93)
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_if (r94 E) (n21 E) (n22 E) Iff.rfl
def P95 (f : ℕ → ℝ) : Prop := ¬P94 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_not (r95 E) (n21 E) (b94 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 96) ∧ P95 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n22 E) (b95 E)
def P98 (f : ℕ → ℝ) : Prop := P91 f ∧ P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and (r98 E) ((gt_zero (n22 E) rfl).trans (says_pos (b91 E))) (b97 E) (n22 E)
def P101 (f : ℕ → ℝ) : Prop := (f 22 < f 100)
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_if (r101 E) (n21 E) (n22 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_not (r102 E) (n21 E) (b101 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 103) ∧ P102 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n22 E) (b102 E)
def P105 (f : ℕ → ℝ) : Prop := P98 f ∧ P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and (r105 E) ((gt_zero (n22 E) rfl).trans (says_pos (b98 E))) (b104 E) (n22 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 107) ∧ P105 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n22 E) (b105 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 110) ∧ P108 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n22 E) (b108 E)
def P118 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 117) ∧ P111 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and_not (r118 E) Iff.rfl (n22 E) (b111 E)
def P146 (f : ℕ → ℝ) : Prop := (f 22 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n21 E) (n22 E) Iff.rfl
def P148 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 147) ∧ P146 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and_not (r148 E) Iff.rfl (n22 E) (b146 E)
def P149 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 5) ∧ P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and_not (r149 E) Iff.rfl (n22 E) (b148 E)
def P150 (f : ℕ → ℝ) : Prop := P149 f ∧ P118 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n22 E) rfl).trans (says_pos (b149 E))) (b118 E) (n22 E)
def P173 (f : ℕ → ℝ) : Prop := ¬P150 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_unless (r173 E) (n22 E) (n21 E) ((gt_zero (n22 E) rfl).trans (says_pos (b150 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 22 < f 23) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r23 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 22 < f 27) ↔ ((s 0) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r27 E) (l0 E) (n26 E))))
theorem g2 (E : Eqs s u f) : ¬(f 22 < f 30) ↔ ((200:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r30 E) (n29 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 22 < f 34) ↔ ((s 1) ≤ (500:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r34 E) (l1 E) (n33 E))))
theorem g4 (E : Eqs s u f) : ¬(f 22 < f 37) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r37 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 22 < f 40) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r40 E) (l2 E) (n21 E))))
theorem g6 (E : Eqs s u f) : ¬(f 22 < f 44) ↔ ((1/100:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r44 E) (n43 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 22 < f 48) ↔ ((u 0) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r48 E) (l6 E) (n47 E))))
theorem g8 (E : Eqs s u f) : ¬(f 22 < f 52) ↔ ((1/100000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r52 E) (n51 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 22 < f 56) ↔ ((u 1) ≤ (100:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r56 E) (l7 E) (n55 E))))
theorem g10 (E : Eqs s u f) : ¬(f 22 < f 59) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r59 E) (l8 E)).trans (e0 (u 2)))))
theorem g11 (E : Eqs s u f) : ¬(f 22 < f 63) ↔ ((u 2) ≤ (10:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r63 E) (l8 E) (n62 E))))
theorem g12 (E : Eqs s u f) : ¬(f 22 < f 66) ↔ ((1:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r66 E) (n21 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 22 < f 70) ↔ ((u 3) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r70 E) (l9 E) (n69 E))))
theorem g14 (E : Eqs s u f) : ¬(f 22 < f 73) ↔ ((1:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r73 E) (n21 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 22 < f 76) ↔ ((u 4) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r76 E) (l10 E) (n26 E))))
theorem g16 (E : Eqs s u f) : ¬(f 22 < f 79) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r79 E) (l11 E)).trans (e0 (u 5)))))
theorem g17 (E : Eqs s u f) : ¬(f 22 < f 82) ↔ ((u 5) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r82 E) (l11 E) (n69 E))))
theorem g18 (E : Eqs s u f) : ¬(f 22 < f 85) ↔ ((200:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r85 E) (n29 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 22 < f 89) ↔ ((u 6) ≤ (400:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r89 E) (l12 E) (n88 E))))
theorem g20 (E : Eqs s u f) : ¬(f 22 < f 93) ↔ ((1/1000000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r93 E) (n92 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 22 < f 96) ↔ ((u 7) ≤ (10:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r96 E) (l13 E) (n62 E))))
theorem g22 (E : Eqs s u f) : ¬(f 22 < f 100) ↔ ((-1000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r100 E) (n99 E) (l14 E))))
theorem g23 (E : Eqs s u f) : ¬(f 22 < f 103) ↔ ((u 8) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r103 E) (l14 E) (n69 E))))
theorem g24 (E : Eqs s u f) : ¬(f 22 < f 147) ↔ ((0:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r147 E) (l5 E)).trans (e0 (s 5)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 22 < f 5) ↔ ((s 5) ≤ (0:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((l5 E).trans (e1 (s 5)))))
noncomputable def p106 (s u : ℕ → ℝ) : ℝ := ((u 2) * (u 7))
theorem t106 (E : Eqs s u f) : f 106 = (p106 s u) := (mul_of (r106 E) (l8 E) (l13 E))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g26 (E : Eqs s u f) : ¬(f 22 < f 107) ↔ (((u 7) * (u 2)) ≤ (u 0)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((sub_of (r107 E) (t106 E) (l6 E)).trans (e2 (u 2) (u 7) (u 0)))))
theorem g27 (E : Eqs s u f) : ¬(f 22 < f 110) ↔ (((u 7) * (u 5)) ≤ (u 4)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((sub_of (r110 E) (mul_of (r109 E) (l11 E) (l13 E)) (l10 E)).trans (e2 (u 5) (u 7) (u 4)))))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : (-((x0 * (x1 - (x2 * x3))) + (x4 * (x1 * x3)))) = ((0:ℝ) - ((x0 * (x1 - (x3 * x2))) + ((x3 * x1) * x4))) := by field_identity
theorem g28 (E : Eqs s u f) : ¬(f 22 < f 117) ↔ ((0:ℝ) ≤ (((s 0) * ((u 0) - ((u 7) * (u 2)))) + (((u 7) * (u 0)) * (u 8)))) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r117 E) (add_of (r116 E) (mul_of (r113 E) (l0 E) (sub_of (r112 E) (l6 E) (t106 E))) (mul_of (r115 E) (l14 E) (mul_of (r114 E) (l6 E) (l13 E))))).trans (e3 (s 0) (u 0) (u 2) (u 7) (u 8)))))
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (1000000:ℝ) := abs_le_of (r119 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (500:ℝ) := abs_le_of (r120 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m121 (E : Eqs s u f) (h : Valid s u) : f 121 ≤ (1000500:ℝ) := add_bound (r121 E) (m119 E h) (m120 E h) (by norm_num)
theorem m122 (E : Eqs s u f) (h : Valid s u) : f 122 ≤ (1:ℝ) := abs_le_of (r122 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m123 (E : Eqs s u f) (h : Valid s u) : f 123 ≤ (1000501:ℝ) := add_bound (r123 E) (m121 E h) (m122 E h) (by norm_num)
theorem m124 (E : Eqs s u f) (h : Valid s u) : f 124 ≤ (0:ℝ) := abs_le_of (r124 E) (l5 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m125 (E : Eqs s u f) (h : Valid s u) : f 125 ≤ (1000501:ℝ) := add_bound (r125 E) (m123 E h) (m124 E h) (by norm_num)
theorem m126 (E : Eqs s u f) (h : Valid s u) : f 126 ≤ (100000:ℝ) := abs_le_of (r126 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m127 (E : Eqs s u f) (h : Valid s u) : f 127 ≤ (1100501:ℝ) := add_bound (r127 E) (m125 E h) (m126 E h) (by norm_num)
theorem m128 (E : Eqs s u f) (h : Valid s u) : f 128 ≤ (100:ℝ) := abs_le_of (r128 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m129 (E : Eqs s u f) (h : Valid s u) : f 129 ≤ (1100601:ℝ) := add_bound (r129 E) (m127 E h) (m128 E h) (by norm_num)
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (10:ℝ) := abs_le_of (r130 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m131 (E : Eqs s u f) (h : Valid s u) : f 131 ≤ (1100611:ℝ) := add_bound (r131 E) (m129 E h) (m130 E h) (by norm_num)
theorem m132 (E : Eqs s u f) (h : Valid s u) : f 132 ≤ (1000:ℝ) := abs_le_of (r132 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m133 (E : Eqs s u f) (h : Valid s u) : f 133 ≤ (1101611:ℝ) := add_bound (r133 E) (m131 E h) (m132 E h) (by norm_num)
theorem m134 (E : Eqs s u f) (h : Valid s u) : f 134 ≤ (1000000:ℝ) := abs_le_of (r134 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m135 (E : Eqs s u f) (h : Valid s u) : f 135 ≤ (2101611:ℝ) := add_bound (r135 E) (m133 E h) (m134 E h) (by norm_num)
theorem m136 (E : Eqs s u f) (h : Valid s u) : f 136 ≤ (1000:ℝ) := abs_le_of (r136 E) (l11 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m137 (E : Eqs s u f) (h : Valid s u) : f 137 ≤ (2102611:ℝ) := add_bound (r137 E) (m135 E h) (m136 E h) (by norm_num)
theorem m138 (E : Eqs s u f) (h : Valid s u) : f 138 ≤ (400:ℝ) := abs_le_of (r138 E) (l12 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m139 (E : Eqs s u f) (h : Valid s u) : f 139 ≤ (2103011:ℝ) := add_bound (r139 E) (m137 E h) (m138 E h) (by norm_num)
theorem m140 (E : Eqs s u f) (h : Valid s u) : f 140 ≤ (10:ℝ) := abs_le_of (r140 E) (l13 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m141 (E : Eqs s u f) (h : Valid s u) : f 141 ≤ (2103021:ℝ) := add_bound (r141 E) (m139 E h) (m140 E h) (by norm_num)
theorem m142 (E : Eqs s u f) (h : Valid s u) : f 142 ≤ (1000:ℝ) := abs_le_of (r142 E) (l14 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m143 (E : Eqs s u f) (h : Valid s u) : f 143 ≤ (2104021:ℝ) := add_bound (r143 E) (m141 E h) (m142 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P150 f) : Valid s u := by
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
  have q32 := q30.1
  have q33 := q30.2
  have q34 := q32.1
  have q35 := q32.2
  have q36 := q33.1
  have q37 := q33.2
  have q38 := q31.1
  have q39 := q31.2
  have q40 := q29.1
  have q41 := q29.2
  have q42 := q27.1
  have q43 := q27.2
  have q44 := q25.1
  have q45 := q25.2
  have q46 := q23.1
  have q47 := q23.2
  have q48 := q21.1
  have q49 := q21.2
  have q50 := q19.1
  have q51 := q19.2
  have q52 := q17.1
  have q53 := q17.2
  have q54 := q15.1
  have q55 := q15.2
  have q56 := q13.1
  have q57 := q13.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q35) (And.intro ((g1 E).1 q34) (And.intro ((g2 E).1 q37) (And.intro ((g3 E).1 q36) (And.intro ((g4 E).1 q39) (And.intro ((g5 E).1 q38) (And.intro ((g6 E).1 q41) ((g7 E).1 q40)))))))) (And.intro (And.intro ((g8 E).1 q43) (And.intro ((g9 E).1 q42) (And.intro ((g10 E).1 q45) (And.intro ((g11 E).1 q44) (And.intro ((g12 E).1 q47) (And.intro ((g13 E).1 q46) (And.intro ((g14 E).1 q49) ((g15 E).1 q48)))))))) (And.intro ((g16 E).1 q51) (And.intro ((g17 E).1 q50) (And.intro ((g18 E).1 q53) (And.intro ((g19 E).1 q52) (And.intro ((g20 E).1 q55) (And.intro ((g21 E).1 q54) (And.intro ((g22 E).1 q57) ((g23 E).1 q56)))))))))) (And.intro ((g24 E).1 q4) (And.intro ((g25 E).1 q2) (And.intro ((g26 E).1 q10) (And.intro ((g27 E).1 q8) ((g28 E).1 q6))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P150 f := by
  have v28 : P28 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v35 : P35 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v36 : P36 f := And.intro v28 v35
  have v41 : P41 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v42 : P42 f := And.intro v36 v41
  have v49 : P49 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v50 : P50 f := And.intro v42 v49
  have v57 : P57 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v58 : P58 f := And.intro v50 v57
  have v64 : P64 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v65 : P65 f := And.intro v58 v64
  have v71 : P71 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v72 : P72 f := And.intro v65 v71
  have v77 : P77 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v78 : P78 f := And.intro v72 v77
  have v83 : P83 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v84 : P84 f := And.intro v78 v83
  have v90 : P90 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v91 : P91 f := And.intro v84 v90
  have v97 : P97 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v98 : P98 f := And.intro v91 v97
  have v104 : P104 f := And.intro ((g23 E).2 h.1.2.2.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.2.2.2.2.2.2.1)
  have v105 : P105 f := And.intro v98 v104
  have v108 : P108 f := And.intro ((g26 E).2 h.2.2.2.1) v105
  have v111 : P111 f := And.intro ((g27 E).2 h.2.2.2.2.1) v108
  have v118 : P118 f := And.intro ((g28 E).2 h.2.2.2.2.2) v111
  have v148 : P148 f := And.intro ((g24 E).2 h.2.1) ((gt_zero (n22 E) rfl).2 (fits (r145 E) (n144 E) (m143 E h) (by norm_num)))
  have v149 : P149 f := And.intro ((g25 E).2 h.2.2.1) v148
  have v150 : P150 f := And.intro v149 v118
  exact v150
theorem valid (E : Eqs s u f) : f 22 < f 150 ↔ Valid s u :=
  ((gt_zero (n22 E) rfl).trans (says_pos (b150 E))).trans ⟨back E, forth E⟩
theorem e4 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t16 (E : Eqs s u f) : f 16 = (c0 s u) := ((mul_of (r16 E) (l0 E) (rcp_of (r15 E) (l6 E))).trans (e4 (s 0) (u 0)))
theorem t17 (E : Eqs s u f) : f 17 = (c1 s u) := (mul_of (r17 E) (l8 E) (t16 E))
theorem t20 (E : Eqs s u f) : f 20 = (c4 s u) := (add_of (r20 E) (l0 E) (mul_of (r19 E) (l13 E) (sub_of (r18 E) (l14 E) (t17 E))))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 151 = (c4 s u) := (pick_yes (r151 E) (valid E) h).trans (t20 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 151 = (s 0) := (pick_no (r151 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 5 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 * x1)) + (x2 * (x3 * x3))) = ((x0 * (x1 ^ 2)) + (x2 * (x3 ^ 2))) := by field_identity
theorem t156 (E : Eqs s u f) : f 156 = (c2 s u) := ((add_of (r156 E) (mul_of (r153 E) (l7 E) (mul_of (r152 E) (l14 E) (l14 E))) (mul_of (r155 E) (l8 E) (mul_of (r154 E) (t16 E) (t16 E)))).trans (e5 (u 1) (u 8) (u 2) (c0 s u)))
theorem t158 (E : Eqs s u f) : f 158 = (c3 s u) := (mul_of (r158 E) (l11 E) (sub_of (r157 E) (l1 E) (l12 E)))
theorem e6 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2 - x3) * (x4⁻¹)))) = (x0 + (x1 * ((x2 - x3) / x4))) := by field_identity
theorem t163 (E : Eqs s u f) : f 163 = (c5 s u) := ((add_of (r163 E) (l1 E) (mul_of (r162 E) (l13 E) (mul_of (r161 E) (sub_of (r159 E) (t156 E) (t158 E)) (rcp_of (r160 E) (l10 E))))).trans (e6 (s 1) (u 7) (c2 s u) (c3 s u) (u 4)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 164 = (c5 s u) := (pick_yes (r164 E) (valid E) h).trans (t163 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 164 = (s 1) := (pick_no (r164 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 5 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t167 (E : Eqs s u f) : f 167 = (c8 s u) := (ite_of (r167 E) ((gt_zero (n22 E) rfl).trans (lt_iff (sub_of (r166 E) (t20 E) (mul_of (r165 E) (l6 E) (l9 E))))) (n21 E) (l2 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 168 = (c8 s u) := (pick_yes (r168 E) (valid E) h).trans (t167 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 168 = (s 2) := (pick_no (r168 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 5 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t170 (E : Eqs s u f) : f 170 = (c6 s u) := (add_of (r170 E) (t16 E) (mul_of (r169 E) (l7 E) (l14 E)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 171 = (c6 s u) := (pick_yes (r171 E) (valid E) h).trans (t170 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 171 = (s 3) := (pick_no (r171 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 5 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 172 = (c7 s u) := (pick_yes (r172 E) (valid E) h).trans (t156 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 172 = (s 4) := (pick_no (r172 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 5 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 173 = (0:ℝ) := (pick_yes (r173 E) (valid E) h).trans (n22 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 173 = (1:ℝ) := (pick_no (r173 E) (valid E) h).trans (n21 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 5 then 1 else s 5 := (w5 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 180384946130511058748404257990990356317078098515329024 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 2595621198908912758890220029760240844928390673694720 k = true → prog.defR s u k := closed_sound (C := 2595621198908912758890220029760240844928390673694720) (K := []) (N := [6, 10]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l6 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.1.2.2.2.2.2.2.1))) (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.1.2.2.2.2.2.2.1))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 20 := dV h 20 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 136) (c := .gt) (a := 150) (b := 22) (x := 20) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 150 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 163 := dV h 163 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 149) (c := .gt) (a := 150) (b := 22) (x := 163) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 150 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 167 := dV h 167 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 153) (c := .gt) (a := 150) (b := 22) (x := 167) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 150 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 170 := dV h 170 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 156) (c := .gt) (a := 150) (b := 22) (x := 170) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 150 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 156 := dV h 156 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 157) (c := .gt) (a := 150) (b := 22) (x := 156) (y := 4) wf (by decide +kernel) (by decide +kernel) (dU s u 150 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := (dU s u 173 (by decide +kernel) (by decide +kernel))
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
