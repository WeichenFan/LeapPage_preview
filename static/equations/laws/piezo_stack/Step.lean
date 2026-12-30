import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract piezo_stack, SHA-256 343ffc7f759560210658647c85a9ef1febcaafff9a752ef15da2ba71abd5ac69. `s j` are the states, `u k` the inputs:
(s 0) x
(s 1) v
(s 2) q
(s 3) overvolt
(s 4) V_term
(s 5) F_piezo
(s 6) invalid
(u 0) m_eff
(u 1) k_E
(u 2) C_S
(u 3) Theta
(u 4) b_m
(u 5) G_shunt
(u 6) V_max
(u 7) dt
(u 8) I_in
(u 9) F_ext
-/

/-- Vp0 -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((s 2) - ((u 3) * (s 0))) / (u 2))
/-- I_shunt -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c0 s u))
/-- q_new -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 7) * ((u 8) - (c1 s u))))
/-- Vp1 -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((c2 s u) - ((u 3) * (s 0))) / (u 2))
/-- F_int -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((-(u 1)) * (s 0)) + ((u 3) * (c3 s u)))
/-- F_tot -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((c4 s u) - ((u 4) * (s 1))) + (u 9))
/-- next.q -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.v -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * ((c5 s u) / (u 0))))
/-- next.x -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * (c7 s u)))
/-- next.V_term -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((c6 s u) - ((u 3) * (c8 s u))) / (u 2))
/-- next.F_piezo -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.overvolt -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (sel ((u 6) < (abs (c9 s u))) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1/200:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/200:ℝ)) ∧ ((-20:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (20:ℝ)) ∧ ((-1:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (100:ℝ)) ∧ ((1000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1000000000:ℝ)) ∧ ((1/10000000000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/10:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (100000:ℝ)) ∧ ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (100:ℝ)) ∧ ((5:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (2000:ℝ)) ∧ ((1/100000000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/100:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((-100:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (100:ℝ)) ∧ ((-100000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (100000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ ((((2:ℝ) * (u 7)) * (u 5)) ≤ (u 2)) ∧ (((((2:ℝ) * (u 4)) * (u 7)) + (((2:ℝ) * ((u 1) + (((u 3) ^ 2) / (u 2)))) * ((u 7) ^ 2))) ≤ (u 0))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c8 s u), (c7 s u), (c6 s u), (c11 s u), (c9 s u), (c10 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 10, [
    .una .neg 8,
    .bin .mul 0 17,
    .bin .mul 0 10,
    .bin .sub 2 19,
    .una .rcp 9,
    .bin .mul 20 21,
    .bin .mul 12 22,
    .bin .sub 15 23,
    .bin .mul 14 24,
    .bin .add 2 25,
    .bin .sub 26 19,
    .bin .mul 21 27,
    .bin .mul 10 28,
    .bin .add 18 29,
    .bin .mul 1 11,
    .bin .sub 30 31,
    .bin .add 16 32,
    .una .rcp 7,
    .bin .mul 33 34,
    .bin .mul 14 35,
    .bin .add 1 36,
    .bin .mul 14 37,
    .bin .add 0 38,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3f747ae147ae147b (1) 200,
    .lit 0xbf747ae147ae147b (-1) 200,
    .bin .sub 42 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 43 44 40 44,
    .bin .sub 40 45,
    .bin .sub 0 41,
    .ite .gt 47 44 44 46,
    .lit 0x4034000000000000 (20) 1,
    .lit 0xc034000000000000 (-20) 1,
    .bin .sub 50 1,
    .ite .gt 51 44 40 44,
    .bin .sub 40 52,
    .bin .sub 1 49,
    .ite .gt 54 44 44 53,
    .ite .gt 48 44 55 44,
    .lit 0xbff0000000000000 (-1) 1,
    .bin .sub 57 2,
    .ite .gt 58 44 40 44,
    .bin .sub 40 59,
    .bin .sub 2 40,
    .ite .gt 61 44 44 60,
    .ite .gt 56 44 62 44,
    .una .neg 3,
    .ite .gt 64 44 40 44,
    .bin .sub 40 65,
    .bin .sub 3 40,
    .ite .gt 67 44 44 66,
    .ite .gt 63 44 68 44,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 70 7,
    .ite .gt 71 44 40 44,
    .bin .sub 40 72,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 7 74,
    .ite .gt 75 44 44 73,
    .ite .gt 69 44 76 44,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 78 8,
    .ite .gt 79 44 40 44,
    .bin .sub 40 80,
    .lit 0x41cdcd6500000000 (1000000000) 1,
    .bin .sub 8 82,
    .ite .gt 83 44 44 81,
    .ite .gt 77 44 84 44,
    .lit 0x3ddb7cdfd9d7bdbb (1) 10000000000,
    .bin .sub 86 9,
    .ite .gt 87 44 40 44,
    .bin .sub 40 88,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 9 90,
    .ite .gt 91 44 44 89,
    .ite .gt 85 44 92 44,
    .bin .sub 70 10,
    .ite .gt 94 44 40 44,
    .bin .sub 40 95,
    .bin .sub 10 78,
    .ite .gt 97 44 44 96,
    .ite .gt 93 44 98 44,
    .una .neg 11,
    .ite .gt 100 44 40 44,
    .bin .sub 40 101,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 11 103,
    .ite .gt 104 44 44 102,
    .ite .gt 99 44 105 44,
    .una .neg 12,
    .ite .gt 107 44 40 44,
    .bin .sub 40 108,
    .bin .sub 12 74,
    .ite .gt 110 44 44 109,
    .ite .gt 106 44 111 44,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 113 13,
    .ite .gt 114 44 40 44,
    .bin .sub 40 115,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 13 117,
    .ite .gt 118 44 44 116,
    .ite .gt 112 44 119 44,
    .lit 0x3e45798ee2308c3a (1) 100000000,
    .bin .sub 121 14,
    .ite .gt 122 44 40 44,
    .bin .sub 40 123,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 14 125,
    .ite .gt 126 44 44 124,
    .ite .gt 120 44 127 44,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 129 15,
    .ite .gt 130 44 40 44,
    .bin .sub 40 131,
    .bin .sub 15 74,
    .ite .gt 133 44 44 132,
    .ite .gt 128 44 134 44,
    .lit 0xc0f86a0000000000 (-100000) 1,
    .bin .sub 136 16,
    .ite .gt 137 44 40 44,
    .bin .sub 40 138,
    .bin .sub 16 103,
    .ite .gt 140 44 44 139,
    .ite .gt 135 44 141 44,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 14 143,
    .bin .mul 12 144,
    .bin .sub 145 9,
    .ite .gt 146 44 44 142,
    .bin .mul 11 143,
    .bin .mul 14 148,
    .bin .mul 10 10,
    .bin .mul 21 150,
    .bin .add 8 151,
    .bin .mul 143 152,
    .bin .mul 14 14,
    .bin .mul 153 154,
    .bin .add 149 155,
    .bin .sub 156 7,
    .ite .gt 157 44 40 44,
    .bin .sub 40 158,
    .ite .gt 147 44 159 44,
    .una .abs 0,
    .una .abs 1,
    .bin .add 161 162,
    .una .abs 2,
    .bin .add 163 164,
    .una .abs 3,
    .bin .add 165 166,
    .una .abs 6,
    .bin .add 167 168,
    .una .abs 7,
    .bin .add 169 170,
    .una .abs 8,
    .bin .add 171 172,
    .una .abs 9,
    .bin .add 173 174,
    .una .abs 10,
    .bin .add 175 176,
    .una .abs 11,
    .bin .add 177 178,
    .una .abs 12,
    .bin .add 179 180,
    .una .abs 13,
    .bin .add 181 182,
    .una .abs 14,
    .bin .add 183 184,
    .una .abs 15,
    .bin .add 185 186,
    .una .abs 16,
    .bin .add 187 188,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 190 189,
    .ite .gt 191 44 40 44,
    .una .neg 6,
    .ite .gt 193 44 44 192,
    .ite .gt 6 44 44 194,
    .ite .gt 195 44 160 44,
    .ite .gt 196 44 39 0,
    .ite .gt 196 44 37 1,
    .ite .gt 196 44 26 2,
    .bin .mul 10 39,
    .bin .sub 26 200,
    .bin .mul 21 201,
    .una .abs 202,
    .bin .sub 203 13,
    .ite .gt 204 44 40 3,
    .ite .gt 196 44 205 3,
    .ite .gt 196 44 202 4,
    .ite .gt 196 44 30 5,
    .ite .gt 196 44 44 40,
    .lit 0xbf747ae147ae147b (-5764607523034235) 1152921504606846976,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3ddb7cdfd9d7bdbb (7737125245533627) 77371252455336267181195264,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488],
  [197, 198, 199, 206, 207, 208, 209], [⟨.ge, 0, 210⟩, ⟨.le, 0, 211⟩, ⟨.ge, 1, 50⟩, ⟨.le, 1, 49⟩, ⟨.ge, 2, 57⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 44⟩, ⟨.le, 3, 40⟩, ⟨.ge, 6, 44⟩, ⟨.le, 6, 44⟩, ⟨.ge, 7, 212⟩, ⟨.le, 7, 74⟩, ⟨.ge, 8, 78⟩, ⟨.le, 8, 82⟩, ⟨.ge, 9, 213⟩, ⟨.le, 9, 214⟩, ⟨.ge, 10, 212⟩, ⟨.le, 10, 78⟩, ⟨.ge, 11, 44⟩, ⟨.le, 11, 103⟩, ⟨.ge, 12, 44⟩, ⟨.le, 12, 74⟩, ⟨.ge, 13, 113⟩, ⟨.le, 13, 117⟩, ⟨.ge, 14, 215⟩, ⟨.le, 14, 216⟩, ⟨.ge, 15, 129⟩, ⟨.le, 15, 74⟩, ⟨.ge, 16, 136⟩, ⟨.le, 16, 103⟩]⟩

def B0 : List Node := [.una .neg 8, .bin .mul 0 17, .bin .mul 0 10, .bin .sub 2 19, .una .rcp 9, .bin .mul 20 21, .bin .mul 12 22, .bin .sub 15 23, .bin .mul 14 24, .bin .add 2 25, .bin .sub 26 19, .bin .mul 21 27, .bin .mul 10 28, .bin .add 18 29, .bin .mul 1 11, .bin .sub 30 31, .bin .add 16 32, .una .rcp 7, .bin .mul 33 34, .bin .mul 14 35, .bin .add 1 36, .bin .mul 14 37, .bin .add 0 38, .lit 0x3ff0000000000000 (1) 1, .lit 0x3f747ae147ae147b (1) 200]
def B1 : List Node := [.lit 0xbf747ae147ae147b (-1) 200, .bin .sub 42 0, .lit 0x0000000000000000 (0) 1, .ite .gt 43 44 40 44, .bin .sub 40 45, .bin .sub 0 41, .ite .gt 47 44 44 46, .lit 0x4034000000000000 (20) 1, .lit 0xc034000000000000 (-20) 1, .bin .sub 50 1, .ite .gt 51 44 40 44, .bin .sub 40 52, .bin .sub 1 49, .ite .gt 54 44 44 53, .ite .gt 48 44 55 44, .lit 0xbff0000000000000 (-1) 1, .bin .sub 57 2, .ite .gt 58 44 40 44, .bin .sub 40 59, .bin .sub 2 40, .ite .gt 61 44 44 60, .ite .gt 56 44 62 44, .una .neg 3, .ite .gt 64 44 40 44, .bin .sub 40 65]
def B2 : List Node := [.bin .sub 3 40, .ite .gt 67 44 44 66, .ite .gt 63 44 68 44, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 70 7, .ite .gt 71 44 40 44, .bin .sub 40 72, .lit 0x4059000000000000 (100) 1, .bin .sub 7 74, .ite .gt 75 44 44 73, .ite .gt 69 44 76 44, .lit 0x408f400000000000 (1000) 1, .bin .sub 78 8, .ite .gt 79 44 40 44, .bin .sub 40 80, .lit 0x41cdcd6500000000 (1000000000) 1, .bin .sub 8 82, .ite .gt 83 44 44 81, .ite .gt 77 44 84 44, .lit 0x3ddb7cdfd9d7bdbb (1) 10000000000, .bin .sub 86 9, .ite .gt 87 44 40 44, .bin .sub 40 88, .lit 0x3fb999999999999a (1) 10, .bin .sub 9 90]
def B3 : List Node := [.ite .gt 91 44 44 89, .ite .gt 85 44 92 44, .bin .sub 70 10, .ite .gt 94 44 40 44, .bin .sub 40 95, .bin .sub 10 78, .ite .gt 97 44 44 96, .ite .gt 93 44 98 44, .una .neg 11, .ite .gt 100 44 40 44, .bin .sub 40 101, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 11 103, .ite .gt 104 44 44 102, .ite .gt 99 44 105 44, .una .neg 12, .ite .gt 107 44 40 44, .bin .sub 40 108, .bin .sub 12 74, .ite .gt 110 44 44 109, .ite .gt 106 44 111 44, .lit 0x4014000000000000 (5) 1, .bin .sub 113 13, .ite .gt 114 44 40 44, .bin .sub 40 115]
def B4 : List Node := [.lit 0x409f400000000000 (2000) 1, .bin .sub 13 117, .ite .gt 118 44 44 116, .ite .gt 112 44 119 44, .lit 0x3e45798ee2308c3a (1) 100000000, .bin .sub 121 14, .ite .gt 122 44 40 44, .bin .sub 40 123, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 14 125, .ite .gt 126 44 44 124, .ite .gt 120 44 127 44, .lit 0xc059000000000000 (-100) 1, .bin .sub 129 15, .ite .gt 130 44 40 44, .bin .sub 40 131, .bin .sub 15 74, .ite .gt 133 44 44 132, .ite .gt 128 44 134 44, .lit 0xc0f86a0000000000 (-100000) 1, .bin .sub 136 16, .ite .gt 137 44 40 44, .bin .sub 40 138, .bin .sub 16 103, .ite .gt 140 44 44 139]
def B5 : List Node := [.ite .gt 135 44 141 44, .lit 0x4000000000000000 (2) 1, .bin .mul 14 143, .bin .mul 12 144, .bin .sub 145 9, .ite .gt 146 44 44 142, .bin .mul 11 143, .bin .mul 14 148, .bin .mul 10 10, .bin .mul 21 150, .bin .add 8 151, .bin .mul 143 152, .bin .mul 14 14, .bin .mul 153 154, .bin .add 149 155, .bin .sub 156 7, .ite .gt 157 44 40 44, .bin .sub 40 158, .ite .gt 147 44 159 44, .una .abs 0, .una .abs 1, .bin .add 161 162, .una .abs 2, .bin .add 163 164, .una .abs 3]
def B6 : List Node := [.bin .add 165 166, .una .abs 6, .bin .add 167 168, .una .abs 7, .bin .add 169 170, .una .abs 8, .bin .add 171 172, .una .abs 9, .bin .add 173 174, .una .abs 10, .bin .add 175 176, .una .abs 11, .bin .add 177 178, .una .abs 12, .bin .add 179 180, .una .abs 13, .bin .add 181 182, .una .abs 14, .bin .add 183 184, .una .abs 15, .bin .add 185 186, .una .abs 16, .bin .add 187 188, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 190 189]
def B7 : List Node := [.ite .gt 191 44 40 44, .una .neg 6, .ite .gt 193 44 44 192, .ite .gt 6 44 44 194, .ite .gt 195 44 160 44, .ite .gt 196 44 39 0, .ite .gt 196 44 37 1, .ite .gt 196 44 26 2, .bin .mul 10 39, .bin .sub 26 200, .bin .mul 21 201, .una .abs 202, .bin .sub 203 13, .ite .gt 204 44 40 3, .ite .gt 196 44 205 3, .ite .gt 196 44 202 4, .ite .gt 196 44 30 5, .ite .gt 196 44 44 40, .lit 0xbf747ae147ae147b (-5764607523034235) 1152921504606846976, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3ddb7cdfd9d7bdbb (7737125245533627) 77371252455336267181195264, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488]
def T7 : List Node := B7
def T6 : List Node := B6 ++ T7
def T5 : List Node := B5 ++ T6
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 7, f k = s k
  input : ∀ k < 10, f (7 + k) = u k
  rows : Rows f T0 17
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 17 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 17 ∧ Rows f T1 42 := rows_append B0 T1 17 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 42 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 42 ∧ Rows f T2 67 := rows_append B1 T2 42 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 67 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 67 ∧ Rows f T3 92 := rows_append B2 T3 67 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 92 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 92 ∧ Rows f T4 117 := rows_append B3 T4 92 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 117 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 117 ∧ Rows f T5 142 := rows_append B4 T5 117 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 142 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 142 ∧ Rows f T6 167 := rows_append B5 T6 142 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 167 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 167 ∧ Rows f T7 192 := rows_append B6 T7 167 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 192 := (k6 E).2
theorem S0 (E : Eqs s u f) : f 17 = -f 8 ∧ f 18 = f 0 * f 17 ∧ f 19 = f 0 * f 10 ∧ f 20 = f 2 - f 19 ∧ f 21 = (f 9)⁻¹ ∧ f 22 = f 20 * f 21 ∧ f 23 = f 12 * f 22 ∧ f 24 = f 15 - f 23 ∧ f 25 = f 14 * f 24 ∧ f 26 = f 2 + f 25 ∧ f 27 = f 26 - f 19 ∧ f 28 = f 21 * f 27 ∧ f 29 = f 10 * f 28 ∧ f 30 = f 18 + f 29 ∧ f 31 = f 1 * f 11 ∧ f 32 = f 30 - f 31 ∧ f 33 = f 16 + f 32 ∧ f 34 = (f 7)⁻¹ ∧ f 35 = f 33 * f 34 ∧ f 36 = f 14 * f 35 ∧ f 37 = f 1 + f 36 ∧ f 38 = f 14 * f 37 ∧ f 39 = f 0 + f 38 ∧ f 40 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 41 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = -f 8 := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 0 * f 17 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = f 0 * f 10 := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 2 - f 19 := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (f 9)⁻¹ := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 20 * f 21 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 12 * f 22 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 15 - f 23 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 14 * f 24 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 2 + f 25 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 21 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 10 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 18 + f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 1 * f 11 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 30 - f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 16 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 7)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 33 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 14 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 1 + f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 14 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 0 + f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = (((-1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 43 = f 42 - f 0 ∧ f 44 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = sel (f 44 < f 43) (f 40) (f 44) ∧ f 46 = f 40 - f 45 ∧ f 47 = f 0 - f 41 ∧ f 48 = sel (f 44 < f 47) (f 44) (f 46) ∧ f 49 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = (((-20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = f 50 - f 1 ∧ f 52 = sel (f 44 < f 51) (f 40) (f 44) ∧ f 53 = f 40 - f 52 ∧ f 54 = f 1 - f 49 ∧ f 55 = sel (f 44 < f 54) (f 44) (f 53) ∧ f 56 = sel (f 44 < f 48) (f 55) (f 44) ∧ f 57 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 58 = f 57 - f 2 ∧ f 59 = sel (f 44 < f 58) (f 40) (f 44) ∧ f 60 = f 40 - f 59 ∧ f 61 = f 2 - f 40 ∧ f 62 = sel (f 44 < f 61) (f 44) (f 60) ∧ f 63 = sel (f 44 < f 56) (f 62) (f 44) ∧ f 64 = -f 3 ∧ f 65 = sel (f 44 < f 64) (f 40) (f 44) ∧ f 66 = f 40 - f 65 ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = (((-1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 42 - f 0 := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 44 < f 43) (f 40) (f 44) := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 40 - f 45 := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 0 - f 41 := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 44 < f 47) (f 44) (f 46) := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((-20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 50 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 44 < f 51) (f 40) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 40 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 44 < f 54) (f 44) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 44 < f 48) (f 55) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 57 - f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 44 < f 58) (f 40) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 40 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 2 - f 40 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 44 < f 61) (f 44) (f 60) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 44 < f 56) (f 62) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = -f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 44 < f 64) (f 40) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 40 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = f 3 - f 40 ∧ f 68 = sel (f 44 < f 67) (f 44) (f 66) ∧ f 69 = sel (f 44 < f 63) (f 68) (f 44) ∧ f 70 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 71 = f 70 - f 7 ∧ f 72 = sel (f 44 < f 71) (f 40) (f 44) ∧ f 73 = f 40 - f 72 ∧ f 74 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 75 = f 7 - f 74 ∧ f 76 = sel (f 44 < f 75) (f 44) (f 73) ∧ f 77 = sel (f 44 < f 69) (f 76) (f 44) ∧ f 78 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 79 = f 78 - f 8 ∧ f 80 = sel (f 44 < f 79) (f 40) (f 44) ∧ f 81 = f 40 - f 80 ∧ f 82 = (((1000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 83 = f 8 - f 82 ∧ f 84 = sel (f 44 < f 83) (f 44) (f 81) ∧ f 85 = sel (f 44 < f 77) (f 84) (f 44) ∧ f 86 = (((1) : ℤ) : ℝ) / ((10000000000 : ℕ) : ℝ) ∧ f 87 = f 86 - f 9 ∧ f 88 = sel (f 44 < f 87) (f 40) (f 44) ∧ f 89 = f 40 - f 88 ∧ f 90 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 91 = f 9 - f 90 ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = f 3 - f 40 := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 44 < f 67) (f 44) (f 66) := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 44 < f 63) (f 68) (f 44) := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 70 - f 7 := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 44 < f 71) (f 40) (f 44) := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 40 - f 72 := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 7 - f 74 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 44 < f 75) (f 44) (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 44 < f 69) (f 76) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 78 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 44 < f 79) (f 40) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 40 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 8 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 44 < f 83) (f 44) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 44 < f 77) (f 84) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((1) : ℤ) : ℝ) / ((10000000000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 86 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 44 < f 87) (f 40) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 40 - f 88 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 9 - f 90 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = sel (f 44 < f 91) (f 44) (f 89) ∧ f 93 = sel (f 44 < f 85) (f 92) (f 44) ∧ f 94 = f 70 - f 10 ∧ f 95 = sel (f 44 < f 94) (f 40) (f 44) ∧ f 96 = f 40 - f 95 ∧ f 97 = f 10 - f 78 ∧ f 98 = sel (f 44 < f 97) (f 44) (f 96) ∧ f 99 = sel (f 44 < f 93) (f 98) (f 44) ∧ f 100 = -f 11 ∧ f 101 = sel (f 44 < f 100) (f 40) (f 44) ∧ f 102 = f 40 - f 101 ∧ f 103 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 104 = f 11 - f 103 ∧ f 105 = sel (f 44 < f 104) (f 44) (f 102) ∧ f 106 = sel (f 44 < f 99) (f 105) (f 44) ∧ f 107 = -f 12 ∧ f 108 = sel (f 44 < f 107) (f 40) (f 44) ∧ f 109 = f 40 - f 108 ∧ f 110 = f 12 - f 74 ∧ f 111 = sel (f 44 < f 110) (f 44) (f 109) ∧ f 112 = sel (f 44 < f 106) (f 111) (f 44) ∧ f 113 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 114 = f 113 - f 13 ∧ f 115 = sel (f 44 < f 114) (f 40) (f 44) ∧ f 116 = f 40 - f 115 ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 44 < f 91) (f 44) (f 89) := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 44 < f 85) (f 92) (f 44) := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = f 70 - f 10 := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 44 < f 94) (f 40) (f 44) := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 40 - f 95 := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 10 - f 78 := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 44 < f 97) (f 44) (f 96) := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 44 < f 93) (f 98) (f 44) := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = -f 11 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 44 < f 100) (f 40) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 40 - f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 11 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 44 < f 104) (f 44) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 44 < f 99) (f 105) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = -f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 44 < f 107) (f 40) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 40 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 12 - f 74 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 44 < f 110) (f 44) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 44 < f 106) (f 111) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 113 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 44 < f 114) (f 40) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 40 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 118 = f 13 - f 117 ∧ f 119 = sel (f 44 < f 118) (f 44) (f 116) ∧ f 120 = sel (f 44 < f 112) (f 119) (f 44) ∧ f 121 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) ∧ f 122 = f 121 - f 14 ∧ f 123 = sel (f 44 < f 122) (f 40) (f 44) ∧ f 124 = f 40 - f 123 ∧ f 125 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 126 = f 14 - f 125 ∧ f 127 = sel (f 44 < f 126) (f 44) (f 124) ∧ f 128 = sel (f 44 < f 120) (f 127) (f 44) ∧ f 129 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 130 = f 129 - f 15 ∧ f 131 = sel (f 44 < f 130) (f 40) (f 44) ∧ f 132 = f 40 - f 131 ∧ f 133 = f 15 - f 74 ∧ f 134 = sel (f 44 < f 133) (f 44) (f 132) ∧ f 135 = sel (f 44 < f 128) (f 134) (f 44) ∧ f 136 = (((-100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 137 = f 136 - f 16 ∧ f 138 = sel (f 44 < f 137) (f 40) (f 44) ∧ f 139 = f 40 - f 138 ∧ f 140 = f 16 - f 103 ∧ f 141 = sel (f 44 < f 140) (f 44) (f 139) ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = f 13 - f 117 := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 44 < f 118) (f 44) (f 116) := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 44 < f 112) (f 119) (f 44) := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 121 - f 14 := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 44 < f 122) (f 40) (f 44) := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 40 - f 123 := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 14 - f 125 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 44 < f 126) (f 44) (f 124) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 44 < f 120) (f 127) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 129 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 44 < f 130) (f 40) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 40 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 15 - f 74 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 44 < f 133) (f 44) (f 132) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 44 < f 128) (f 134) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((-100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 136 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 44 < f 137) (f 40) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 40 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 16 - f 103 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 44 < f 140) (f 44) (f 139) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = sel (f 44 < f 135) (f 141) (f 44) ∧ f 143 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 144 = f 14 * f 143 ∧ f 145 = f 12 * f 144 ∧ f 146 = f 145 - f 9 ∧ f 147 = sel (f 44 < f 146) (f 44) (f 142) ∧ f 148 = f 11 * f 143 ∧ f 149 = f 14 * f 148 ∧ f 150 = f 10 * f 10 ∧ f 151 = f 21 * f 150 ∧ f 152 = f 8 + f 151 ∧ f 153 = f 143 * f 152 ∧ f 154 = f 14 * f 14 ∧ f 155 = f 153 * f 154 ∧ f 156 = f 149 + f 155 ∧ f 157 = f 156 - f 7 ∧ f 158 = sel (f 44 < f 157) (f 40) (f 44) ∧ f 159 = f 40 - f 158 ∧ f 160 = sel (f 44 < f 147) (f 159) (f 44) ∧ f 161 = |f 0| ∧ f 162 = |f 1| ∧ f 163 = f 161 + f 162 ∧ f 164 = |f 2| ∧ f 165 = f 163 + f 164 ∧ f 166 = |f 3| ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 44 < f 135) (f 141) (f 44) := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = f 14 * f 143 := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 12 * f 144 := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 145 - f 9 := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 44 < f 146) (f 44) (f 142) := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 11 * f 143 := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 14 * f 148 := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 10 * f 10 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 21 * f 150 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 8 + f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 143 * f 152 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 14 * f 14 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 153 * f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 149 + f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 156 - f 7 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 44 < f 157) (f 40) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 40 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 44 < f 147) (f 159) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = |f 0| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = |f 1| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 161 + f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = |f 2| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 163 + f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = |f 3| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = f 165 + f 166 ∧ f 168 = |f 6| ∧ f 169 = f 167 + f 168 ∧ f 170 = |f 7| ∧ f 171 = f 169 + f 170 ∧ f 172 = |f 8| ∧ f 173 = f 171 + f 172 ∧ f 174 = |f 9| ∧ f 175 = f 173 + f 174 ∧ f 176 = |f 10| ∧ f 177 = f 175 + f 176 ∧ f 178 = |f 11| ∧ f 179 = f 177 + f 178 ∧ f 180 = |f 12| ∧ f 181 = f 179 + f 180 ∧ f 182 = |f 13| ∧ f 183 = f 181 + f 182 ∧ f 184 = |f 14| ∧ f 185 = f 183 + f 184 ∧ f 186 = |f 15| ∧ f 187 = f 185 + f 186 ∧ f 188 = |f 16| ∧ f 189 = f 187 + f 188 ∧ f 190 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 191 = f 190 - f 189 ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = f 165 + f 166 := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = |f 6| := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = f 167 + f 168 := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 7| := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 169 + f 170 := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = |f 8| := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 171 + f 172 := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = |f 9| := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 173 + f 174 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 175 + f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 177 + f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 179 + f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 181 + f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 183 + f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = |f 15| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 185 + f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = |f 16| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 187 + f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 190 - f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = sel (f 44 < f 191) (f 40) (f 44) ∧ f 193 = -f 6 ∧ f 194 = sel (f 44 < f 193) (f 44) (f 192) ∧ f 195 = sel (f 44 < f 6) (f 44) (f 194) ∧ f 196 = sel (f 44 < f 195) (f 160) (f 44) ∧ f 197 = sel (f 44 < f 196) (f 39) (f 0) ∧ f 198 = sel (f 44 < f 196) (f 37) (f 1) ∧ f 199 = sel (f 44 < f 196) (f 26) (f 2) ∧ f 200 = f 10 * f 39 ∧ f 201 = f 26 - f 200 ∧ f 202 = f 21 * f 201 ∧ f 203 = |f 202| ∧ f 204 = f 203 - f 13 ∧ f 205 = sel (f 44 < f 204) (f 40) (f 3) ∧ f 206 = sel (f 44 < f 196) (f 205) (f 3) ∧ f 207 = sel (f 44 < f 196) (f 202) (f 4) ∧ f 208 = sel (f 44 < f 196) (f 30) (f 5) ∧ f 209 = sel (f 44 < f 196) (f 44) (f 40) ∧ f 210 = (((-5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 211 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 212 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 213 = (((7737125245533627) : ℤ) : ℝ) / ((77371252455336267181195264 : ℕ) : ℝ) ∧ f 214 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 215 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) ∧ f 216 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ True := a7 E
theorem r192 (E : Eqs s u f) : f 192 = sel (f 44 < f 191) (f 40) (f 44) := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = -f 6 := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 44 < f 193) (f 44) (f 192) := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 44 < f 6) (f 44) (f 194) := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 44 < f 195) (f 160) (f 44) := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 44 < f 196) (f 39) (f 0) := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 44 < f 196) (f 37) (f 1) := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 44 < f 196) (f 26) (f 2) := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 10 * f 39 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 26 - f 200 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 21 * f 201 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 202| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 203 - f 13 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 44 < f 204) (f 40) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 44 < f 196) (f 205) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 44 < f 196) (f 202) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 44 < f 196) (f 30) (f 5) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 44 < f 196) (f 44) (f 40) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = (((-5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = (((7737125245533627) : ℤ) : ℝ) / ((77371252455336267181195264 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l13 (E : Eqs s u f) : f 13 = (u 6) := E.input 6 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 7) := E.input 7 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 8) := E.input 8 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (u 9) := E.input 9 (by decide)
theorem n40 (E : Eqs s u f) : f 40 = (1:ℝ) := lit_of (r40 E) (by norm_num)
theorem n41 (E : Eqs s u f) : f 41 = (1/200:ℝ) := lit_of (r41 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (-1/200:ℝ) := lit_of (r42 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (0:ℝ) := lit_of (r44 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (20:ℝ) := lit_of (r49 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (-20:ℝ) := lit_of (r50 E) (by norm_num)
theorem n57 (E : Eqs s u f) : f 57 = (-1:ℝ) := lit_of (r57 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1/10000:ℝ) := lit_of (r70 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (100:ℝ) := lit_of (r74 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (1000:ℝ) := lit_of (r78 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1000000000:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (1/10000000000:ℝ) := lit_of (r86 E) (by norm_num)
theorem n90 (E : Eqs s u f) : f 90 = (1/10:ℝ) := lit_of (r90 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (100000:ℝ) := lit_of (r103 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (5:ℝ) := lit_of (r113 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (2000:ℝ) := lit_of (r117 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (1/100000000:ℝ) := lit_of (r121 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (1/100:ℝ) := lit_of (r125 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (-100:ℝ) := lit_of (r129 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (-100000:ℝ) := lit_of (r136 E) (by norm_num)
theorem n143 (E : Eqs s u f) : f 143 = (2:ℝ) := lit_of (r143 E) (by norm_num)
theorem n190 (E : Eqs s u f) : f 190 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r190 E) (by norm_num)
theorem n210 (E : Eqs s u f) : f 210 = (-5764607523034235/1152921504606846976:ℝ) := lit_of (r210 E) (by norm_num)
theorem n211 (E : Eqs s u f) : f 211 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r211 E) (by norm_num)
theorem n212 (E : Eqs s u f) : f 212 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r212 E) (by norm_num)
theorem n213 (E : Eqs s u f) : f 213 = (7737125245533627/77371252455336267181195264:ℝ) := lit_of (r213 E) (by norm_num)
theorem n214 (E : Eqs s u f) : f 214 = (3602879701896397/36028797018963968:ℝ) := lit_of (r214 E) (by norm_num)
theorem n215 (E : Eqs s u f) : f 215 = (3022314549036573/302231454903657293676544:ℝ) := lit_of (r215 E) (by norm_num)
theorem n216 (E : Eqs s u f) : f 216 = (5764607523034235/576460752303423488:ℝ) := lit_of (r216 E) (by norm_num)
def P45 (f : ℕ → ℝ) : Prop := (f 44 < f 43)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n40 E) (n44 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n40 E) (b45 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n44 E) (b46 E)
def P52 (f : ℕ → ℝ) : Prop := (f 44 < f 51)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n40 E) (n44 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n40 E) (b52 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 54) ∧ P53 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n44 E) (b53 E)
def P56 (f : ℕ → ℝ) : Prop := P48 f ∧ P55 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and (r56 E) ((gt_zero (n44 E) rfl).trans (says_pos (b48 E))) (b55 E) (n44 E)
def P59 (f : ℕ → ℝ) : Prop := (f 44 < f 58)
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_if (r59 E) (n40 E) (n44 E) Iff.rfl
def P60 (f : ℕ → ℝ) : Prop := ¬P59 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_not (r60 E) (n40 E) (b59 E)
def P62 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 61) ∧ P60 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and_not (r62 E) Iff.rfl (n44 E) (b60 E)
def P63 (f : ℕ → ℝ) : Prop := P56 f ∧ P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and (r63 E) ((gt_zero (n44 E) rfl).trans (says_pos (b56 E))) (b62 E) (n44 E)
def P65 (f : ℕ → ℝ) : Prop := (f 44 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n40 E) (n44 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n40 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 67) ∧ P66 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and_not (r68 E) Iff.rfl (n44 E) (b66 E)
def P69 (f : ℕ → ℝ) : Prop := P63 f ∧ P68 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and (r69 E) ((gt_zero (n44 E) rfl).trans (says_pos (b63 E))) (b68 E) (n44 E)
def P72 (f : ℕ → ℝ) : Prop := (f 44 < f 71)
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_if (r72 E) (n40 E) (n44 E) Iff.rfl
def P73 (f : ℕ → ℝ) : Prop := ¬P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_not (r73 E) (n40 E) (b72 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n44 E) (b73 E)
def P77 (f : ℕ → ℝ) : Prop := P69 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n44 E) rfl).trans (says_pos (b69 E))) (b76 E) (n44 E)
def P80 (f : ℕ → ℝ) : Prop := (f 44 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n40 E) (n44 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n40 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n44 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := P77 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n44 E) rfl).trans (says_pos (b77 E))) (b84 E) (n44 E)
def P88 (f : ℕ → ℝ) : Prop := (f 44 < f 87)
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_if (r88 E) (n40 E) (n44 E) Iff.rfl
def P89 (f : ℕ → ℝ) : Prop := ¬P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_not (r89 E) (n40 E) (b88 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 91) ∧ P89 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n44 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := P85 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n44 E) rfl).trans (says_pos (b85 E))) (b92 E) (n44 E)
def P95 (f : ℕ → ℝ) : Prop := (f 44 < f 94)
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_if (r95 E) (n40 E) (n44 E) Iff.rfl
def P96 (f : ℕ → ℝ) : Prop := ¬P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_not (r96 E) (n40 E) (b95 E)
def P98 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 97) ∧ P96 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and_not (r98 E) Iff.rfl (n44 E) (b96 E)
def P99 (f : ℕ → ℝ) : Prop := P93 f ∧ P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and (r99 E) ((gt_zero (n44 E) rfl).trans (says_pos (b93 E))) (b98 E) (n44 E)
def P101 (f : ℕ → ℝ) : Prop := (f 44 < f 100)
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_if (r101 E) (n40 E) (n44 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_not (r102 E) (n40 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 104) ∧ P102 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n44 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := P99 f ∧ P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and (r106 E) ((gt_zero (n44 E) rfl).trans (says_pos (b99 E))) (b105 E) (n44 E)
def P108 (f : ℕ → ℝ) : Prop := (f 44 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n40 E) (n44 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n40 E) (b108 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 110) ∧ P109 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n44 E) (b109 E)
def P112 (f : ℕ → ℝ) : Prop := P106 f ∧ P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and (r112 E) ((gt_zero (n44 E) rfl).trans (says_pos (b106 E))) (b111 E) (n44 E)
def P115 (f : ℕ → ℝ) : Prop := (f 44 < f 114)
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_if (r115 E) (n40 E) (n44 E) Iff.rfl
def P116 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_not (r116 E) (n40 E) (b115 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 118) ∧ P116 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n44 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := P112 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n44 E) rfl).trans (says_pos (b112 E))) (b119 E) (n44 E)
def P123 (f : ℕ → ℝ) : Prop := (f 44 < f 122)
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_if (r123 E) (n40 E) (n44 E) Iff.rfl
def P124 (f : ℕ → ℝ) : Prop := ¬P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_not (r124 E) (n40 E) (b123 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 126) ∧ P124 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n44 E) (b124 E)
def P128 (f : ℕ → ℝ) : Prop := P120 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n44 E) rfl).trans (says_pos (b120 E))) (b127 E) (n44 E)
def P131 (f : ℕ → ℝ) : Prop := (f 44 < f 130)
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_if (r131 E) (n40 E) (n44 E) Iff.rfl
def P132 (f : ℕ → ℝ) : Prop := ¬P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_not (r132 E) (n40 E) (b131 E)
def P134 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 133) ∧ P132 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and_not (r134 E) Iff.rfl (n44 E) (b132 E)
def P135 (f : ℕ → ℝ) : Prop := P128 f ∧ P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and (r135 E) ((gt_zero (n44 E) rfl).trans (says_pos (b128 E))) (b134 E) (n44 E)
def P138 (f : ℕ → ℝ) : Prop := (f 44 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n40 E) (n44 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n40 E) (b138 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 140) ∧ P139 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n44 E) (b139 E)
def P142 (f : ℕ → ℝ) : Prop := P135 f ∧ P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and (r142 E) ((gt_zero (n44 E) rfl).trans (says_pos (b135 E))) (b141 E) (n44 E)
def P147 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 146) ∧ P142 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and_not (r147 E) Iff.rfl (n44 E) (b142 E)
def P158 (f : ℕ → ℝ) : Prop := (f 44 < f 157)
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_if (r158 E) (n40 E) (n44 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_not (r159 E) (n40 E) (b158 E)
def P160 (f : ℕ → ℝ) : Prop := P147 f ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and (r160 E) ((gt_zero (n44 E) rfl).trans (says_pos (b147 E))) (b159 E) (n44 E)
def P192 (f : ℕ → ℝ) : Prop := (f 44 < f 191)
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_if (r192 E) (n40 E) (n44 E) Iff.rfl
def P194 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 193) ∧ P192 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_and_not (r194 E) Iff.rfl (n44 E) (b192 E)
def P195 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 6) ∧ P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and_not (r195 E) Iff.rfl (n44 E) (b194 E)
def P196 (f : ℕ → ℝ) : Prop := P195 f ∧ P160 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and (r196 E) ((gt_zero (n44 E) rfl).trans (says_pos (b195 E))) (b160 E) (n44 E)
def P209 (f : ℕ → ℝ) : Prop := ¬P196 f
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_unless (r209 E) (n44 E) (n40 E) ((gt_zero (n44 E) rfl).trans (says_pos (b196 E)))
theorem g0 (E : Eqs s u f) : ¬(f 44 < f 43) ↔ ((-1/200:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r43 E) (n42 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 44 < f 47) ↔ ((s 0) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r47 E) (l0 E) (n41 E))))
theorem g2 (E : Eqs s u f) : ¬(f 44 < f 51) ↔ ((-20:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r51 E) (n50 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 44 < f 54) ↔ ((s 1) ≤ (20:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r54 E) (l1 E) (n49 E))))
theorem g4 (E : Eqs s u f) : ¬(f 44 < f 58) ↔ ((-1:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r58 E) (n57 E) (l2 E))))
theorem g5 (E : Eqs s u f) : ¬(f 44 < f 61) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r61 E) (l2 E) (n40 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 44 < f 64) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r64 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 44 < f 67) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r67 E) (l3 E) (n40 E))))
theorem g8 (E : Eqs s u f) : ¬(f 44 < f 71) ↔ ((1/10000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r71 E) (n70 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 44 < f 75) ↔ ((u 0) ≤ (100:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r75 E) (l7 E) (n74 E))))
theorem g10 (E : Eqs s u f) : ¬(f 44 < f 79) ↔ ((1000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r79 E) (n78 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 44 < f 83) ↔ ((u 1) ≤ (1000000000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r83 E) (l8 E) (n82 E))))
theorem g12 (E : Eqs s u f) : ¬(f 44 < f 87) ↔ ((1/10000000000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r87 E) (n86 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 44 < f 91) ↔ ((u 2) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r91 E) (l9 E) (n90 E))))
theorem g14 (E : Eqs s u f) : ¬(f 44 < f 94) ↔ ((1/10000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r94 E) (n70 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 44 < f 97) ↔ ((u 3) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r97 E) (l10 E) (n78 E))))
theorem g16 (E : Eqs s u f) : ¬(f 44 < f 100) ↔ ((0:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r100 E) (l11 E)).trans (e0 (u 4)))))
theorem g17 (E : Eqs s u f) : ¬(f 44 < f 104) ↔ ((u 4) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r104 E) (l11 E) (n103 E))))
theorem g18 (E : Eqs s u f) : ¬(f 44 < f 107) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r107 E) (l12 E)).trans (e0 (u 5)))))
theorem g19 (E : Eqs s u f) : ¬(f 44 < f 110) ↔ ((u 5) ≤ (100:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r110 E) (l12 E) (n74 E))))
theorem g20 (E : Eqs s u f) : ¬(f 44 < f 114) ↔ ((5:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r114 E) (n113 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 44 < f 118) ↔ ((u 6) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r118 E) (l13 E) (n117 E))))
theorem g22 (E : Eqs s u f) : ¬(f 44 < f 122) ↔ ((1/100000000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r122 E) (n121 E) (l14 E))))
theorem g23 (E : Eqs s u f) : ¬(f 44 < f 126) ↔ ((u 7) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r126 E) (l14 E) (n125 E))))
theorem g24 (E : Eqs s u f) : ¬(f 44 < f 130) ↔ ((-100:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r130 E) (n129 E) (l15 E))))
theorem g25 (E : Eqs s u f) : ¬(f 44 < f 133) ↔ ((u 8) ≤ (100:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r133 E) (l15 E) (n74 E))))
theorem g26 (E : Eqs s u f) : ¬(f 44 < f 137) ↔ ((-100000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r137 E) (n136 E) (l16 E))))
theorem g27 (E : Eqs s u f) : ¬(f 44 < f 140) ↔ ((u 9) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r140 E) (l16 E) (n103 E))))
theorem g28 (E : Eqs s u f) : ¬(f 44 < f 193) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r193 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 44 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * (x1 * (2:ℝ))) - x2) = ((((2:ℝ) * x1) * x0) - x2) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 44 < f 146) ↔ ((((2:ℝ) * (u 7)) * (u 5)) ≤ (u 2)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r146 E) (mul_of (r145 E) (l12 E) (mul_of (r144 E) (l14 E) (n143 E))) (l9 E)).trans (e2 (u 5) (u 7) (u 2)))))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((u 2)⁻¹)
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (rcp_of (r21 E) (l9 E))
theorem e3 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 * (x1 * (2:ℝ))) + (((2:ℝ) * (x2 + ((x3⁻¹) * (x4 * x4)))) * (x0 * x0))) - x5) = (((((2:ℝ) * x1) * x0) + (((2:ℝ) * (x2 + ((x4 ^ 2) / x3))) * (x0 ^ 2))) - x5) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 44 < f 157) ↔ (((((2:ℝ) * (u 4)) * (u 7)) + (((2:ℝ) * ((u 1) + (((u 3) ^ 2) / (u 2)))) * ((u 7) ^ 2))) ≤ (u 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r157 E) (add_of (r156 E) (mul_of (r149 E) (l14 E) (mul_of (r148 E) (l11 E) (n143 E))) (mul_of (r155 E) (mul_of (r153 E) (n143 E) (add_of (r152 E) (l8 E) (mul_of (r151 E) (t21 E) (mul_of (r150 E) (l10 E) (l10 E))))) (mul_of (r154 E) (l14 E) (l14 E)))) (l7 E)).trans (e3 (u 7) (u 4) (u 1) (u 2) (u 3) (u 0)))))
theorem m161 (E : Eqs s u f) (h : Valid s u) : f 161 ≤ (1/200:ℝ) := abs_le_of (r161 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m162 (E : Eqs s u f) (h : Valid s u) : f 162 ≤ (20:ℝ) := abs_le_of (r162 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m163 (E : Eqs s u f) (h : Valid s u) : f 163 ≤ (4001/200:ℝ) := add_bound (r163 E) (m161 E h) (m162 E h) (by norm_num)
theorem m164 (E : Eqs s u f) (h : Valid s u) : f 164 ≤ (1:ℝ) := abs_le_of (r164 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (4201/200:ℝ) := add_bound (r165 E) (m163 E h) (m164 E h) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (1:ℝ) := abs_le_of (r166 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (4401/200:ℝ) := add_bound (r167 E) (m165 E h) (m166 E h) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (0:ℝ) := abs_le_of (r168 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (4401/200:ℝ) := add_bound (r169 E) (m167 E h) (m168 E h) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (100:ℝ) := abs_le_of (r170 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (24401/200:ℝ) := add_bound (r171 E) (m169 E h) (m170 E h) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (1000000000:ℝ) := abs_le_of (r172 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (200000024401/200:ℝ) := add_bound (r173 E) (m171 E h) (m172 E h) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (1/10:ℝ) := abs_le_of (r174 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (200000024421/200:ℝ) := add_bound (r175 E) (m173 E h) (m174 E h) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (1000:ℝ) := abs_le_of (r176 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (200000224421/200:ℝ) := add_bound (r177 E) (m175 E h) (m176 E h) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (100000:ℝ) := abs_le_of (r178 E) (l11 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (200020224421/200:ℝ) := add_bound (r179 E) (m177 E h) (m178 E h) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (100:ℝ) := abs_le_of (r180 E) (l12 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (200020244421/200:ℝ) := add_bound (r181 E) (m179 E h) (m180 E h) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (2000:ℝ) := abs_le_of (r182 E) (l13 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (200020644421/200:ℝ) := add_bound (r183 E) (m181 E h) (m182 E h) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (1/100:ℝ) := abs_le_of (r184 E) (l14 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (200020644423/200:ℝ) := add_bound (r185 E) (m183 E h) (m184 E h) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (100:ℝ) := abs_le_of (r186 E) (l15 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (200020664423/200:ℝ) := add_bound (r187 E) (m185 E h) (m186 E h) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (100000:ℝ) := abs_le_of (r188 E) (l16 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (200040664423/200:ℝ) := add_bound (r189 E) (m187 E h) (m188 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P196 f) : Valid s u := by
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
  have q10 := q9.1
  have q11 := q9.2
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
  have q32 := q30.1
  have q33 := q30.2
  have q34 := q32.1
  have q35 := q32.2
  have q36 := q34.1
  have q37 := q34.2
  have q38 := q35.1
  have q39 := q35.2
  have q40 := q33.1
  have q41 := q33.2
  have q42 := q31.1
  have q43 := q31.2
  have q44 := q29.1
  have q45 := q29.2
  have q46 := q27.1
  have q47 := q27.2
  have q48 := q25.1
  have q49 := q25.2
  have q50 := q23.1
  have q51 := q23.2
  have q52 := q21.1
  have q53 := q21.2
  have q54 := q19.1
  have q55 := q19.2
  have q56 := q17.1
  have q57 := q17.2
  have q58 := q15.1
  have q59 := q15.2
  have q60 := q13.1
  have q61 := q13.2
  have q62 := q11.1
  have q63 := q11.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q37) (And.intro ((g1 E).1 q36) (And.intro ((g2 E).1 q39) (And.intro ((g3 E).1 q38) (And.intro ((g4 E).1 q41) (And.intro ((g5 E).1 q40) (And.intro ((g6 E).1 q43) ((g7 E).1 q42)))))))) (And.intro (And.intro ((g8 E).1 q45) (And.intro ((g9 E).1 q44) (And.intro ((g10 E).1 q47) (And.intro ((g11 E).1 q46) (And.intro ((g12 E).1 q49) (And.intro ((g13 E).1 q48) (And.intro ((g14 E).1 q51) ((g15 E).1 q50)))))))) (And.intro (And.intro ((g16 E).1 q53) (And.intro ((g17 E).1 q52) (And.intro ((g18 E).1 q55) (And.intro ((g19 E).1 q54) (And.intro ((g20 E).1 q57) (And.intro ((g21 E).1 q56) (And.intro ((g22 E).1 q59) ((g23 E).1 q58)))))))) (And.intro ((g24 E).1 q61) (And.intro ((g25 E).1 q60) (And.intro ((g26 E).1 q63) ((g27 E).1 q62))))))) (And.intro ((g28 E).1 q4) (And.intro ((g29 E).1 q2) (And.intro ((g30 E).1 q8) ((g31 E).1 q7)))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P196 f := by
  have v48 : P48 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v55 : P55 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v56 : P56 f := And.intro v48 v55
  have v62 : P62 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v63 : P63 f := And.intro v56 v62
  have v68 : P68 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v69 : P69 f := And.intro v63 v68
  have v76 : P76 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v77 : P77 f := And.intro v69 v76
  have v84 : P84 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v85 : P85 f := And.intro v77 v84
  have v92 : P92 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v93 : P93 f := And.intro v85 v92
  have v98 : P98 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v99 : P99 f := And.intro v93 v98
  have v105 : P105 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v106 : P106 f := And.intro v99 v105
  have v111 : P111 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v112 : P112 f := And.intro v106 v111
  have v119 : P119 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v120 : P120 f := And.intro v112 v119
  have v127 : P127 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v128 : P128 f := And.intro v120 v127
  have v134 : P134 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v135 : P135 f := And.intro v128 v134
  have v141 : P141 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v142 : P142 f := And.intro v135 v141
  have v147 : P147 f := And.intro ((g30 E).2 h.2.2.2.1) v142
  have v160 : P160 f := And.intro v147 ((g31 E).2 h.2.2.2.2)
  have v194 : P194 f := And.intro ((g28 E).2 h.2.1) ((gt_zero (n44 E) rfl).2 (fits (r191 E) (n190 E) (m189 E h) (by norm_num)))
  have v195 : P195 f := And.intro ((g29 E).2 h.2.2.1) v194
  have v196 : P196 f := And.intro v195 v160
  exact v196
theorem valid (E : Eqs s u f) : f 44 < f 196 ↔ Valid s u :=
  ((gt_zero (n44 E) rfl).trans (says_pos (b196 E))).trans ⟨back E, forth E⟩
noncomputable def p19 (s u : ℕ → ℝ) : ℝ := ((s 0) * (u 3))
theorem t19 (E : Eqs s u f) : f 19 = (p19 s u) := (mul_of (r19 E) (l0 E) (l10 E))
theorem e4 (x0 x1 x2 x3 : ℝ) : ((x0 - (x1 * x2)) * (x3⁻¹)) = ((x0 - (x2 * x1)) / x3) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c0 s u) := ((mul_of (r22 E) (sub_of (r20 E) (l2 E) (t19 E)) (t21 E)).trans (e4 (s 2) (s 0) (u 3) (u 2)))
theorem t23 (E : Eqs s u f) : f 23 = (c1 s u) := (mul_of (r23 E) (l12 E) (t22 E))
theorem t26 (E : Eqs s u f) : f 26 = (c2 s u) := (add_of (r26 E) (l2 E) (mul_of (r25 E) (l14 E) (sub_of (r24 E) (l15 E) (t23 E))))
theorem e5 (x0 x1 x2 x3 : ℝ) : ((x0⁻¹) * (x1 - (x2 * x3))) = ((x1 - (x3 * x2)) / x0) := by field_identity
theorem t28 (E : Eqs s u f) : f 28 = (c3 s u) := ((mul_of (r28 E) (t21 E) (sub_of (r27 E) (t26 E) (t19 E))).trans (e5 (u 2) (c2 s u) (s 0) (u 3)))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 * (-x1)) + (x2 * x3)) = (((-x1) * x0) + (x2 * x3)) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c4 s u) := ((add_of (r30 E) (mul_of (r18 E) (l0 E) (neg_of (r17 E) (l8 E))) (mul_of (r29 E) (l10 E) (t28 E))).trans (e6 (s 0) (u 1) (u 3) (c3 s u)))
theorem e7 (x0 x1 x2 x3 : ℝ) : (x0 + (x1 - (x2 * x3))) = ((x1 - (x3 * x2)) + x0) := by field_identity
theorem t33 (E : Eqs s u f) : f 33 = (c5 s u) := ((add_of (r33 E) (l16 E) (sub_of (r32 E) (t30 E) (mul_of (r31 E) (l1 E) (l11 E)))).trans (e7 (u 9) (c4 s u) (s 1) (u 4)))
theorem e8 (x0 x1 x2 x3 : ℝ) : (x0 + (x1 * (x2 * (x3⁻¹)))) = (x0 + (x1 * (x2 / x3))) := by field_identity
theorem t37 (E : Eqs s u f) : f 37 = (c7 s u) := ((add_of (r37 E) (l1 E) (mul_of (r36 E) (l14 E) (mul_of (r35 E) (t33 E) (rcp_of (r34 E) (l7 E))))).trans (e8 (s 1) (u 7) (c5 s u) (u 0)))
theorem t39 (E : Eqs s u f) : f 39 = (c8 s u) := (add_of (r39 E) (l0 E) (mul_of (r38 E) (l14 E) (t37 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 197 = (c8 s u) := (pick_yes (r197 E) (valid E) h).trans (t39 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 197 = (s 0) := (pick_no (r197 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 198 = (c7 s u) := (pick_yes (r198 E) (valid E) h).trans (t37 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 198 = (s 1) := (pick_no (r198 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 199 = (c6 s u) := (pick_yes (r199 E) (valid E) h).trans (t26 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 199 = (s 2) := (pick_no (r199 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e9 (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : ((x0⁻¹) * (x1 - (x2 * (x3 + (x4 * (x5 + (x4 * (x6 / x7)))))))) = ((x1 - (x2 * (x3 + (x4 * (x5 + (x4 * (x6 / x7))))))) / x0) := by field_identity
theorem t202 (E : Eqs s u f) : f 202 = (c9 s u) := ((mul_of (r202 E) (t21 E) (sub_of (r201 E) (t26 E) (mul_of (r200 E) (l10 E) (t39 E)))).trans (e9 (u 2) (c2 s u) (u 3) (s 0) (u 7) (s 1) (c5 s u) (u 0)))
theorem t203 (E : Eqs s u f) : f 203 = (abs (c9 s u)) := (abs_of (r203 E) (t202 E))
theorem t205 (E : Eqs s u f) : f 205 = (c11 s u) := (ite_of (r205 E) ((gt_zero (n44 E) rfl).trans (lt_iff (sub_of (r204 E) (t203 E) (l13 E)))) (n40 E) (l3 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 206 = (c11 s u) := (pick_yes (r206 E) (valid E) h).trans (t205 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 206 = (s 3) := (pick_no (r206 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 207 = (c9 s u) := (pick_yes (r207 E) (valid E) h).trans (t202 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 207 = (s 4) := (pick_no (r207 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 208 = (c10 s u) := (pick_yes (r208 E) (valid E) h).trans (t30 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 208 = (s 5) := (pick_no (r208 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 209 = (0:ℝ) := (pick_yes (r209 E) (valid E) h).trans (n44 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 209 = (1:ℝ) := (pick_no (r209 E) (valid E) h).trans (n40 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 208979179213420930643260491364315726907149594590676626115487727616 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 101237096788316387359143611817493243958898788608335739833155584 k = true → prog.defR s u k := closed_sound (C := 101237096788316387359143611817493243958898788608335739833155584) (K := []) (N := [7, 9]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.1.1))) (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000000:ℝ)) h.1.2.1.2.2.2.2.1))) trivial)) trivial
theorem d160 (s u : ℕ → ℝ) : prog.defR s u 160 := (defR_ite (k := 143) (c := .gt) (a := 147) (b := 44) (x := 159) (y := 44) wf (by decide +kernel) (by decide +kernel) (dU s u 147 (by decide +kernel) (by decide +kernel)) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1461155975780325693544991029083056988744289615872) (K := []) (N := [9]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.2.2)))) trivial) trivial 159 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem d196 (s u : ℕ → ℝ) : prog.defR s u 196 := (defR_ite (k := 179) (c := .gt) (a := 195) (b := 44) (x := 160) (y := 44) wf (by decide +kernel) (by decide +kernel) (dU s u 195 (by decide +kernel) (by decide +kernel)) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (d160 s u)) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 39 := dV h 39 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 180) (c := .gt) (a := 196) (b := 44) (x := 39) (y := 0) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 37 := dV h 37 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 181) (c := .gt) (a := 196) (b := 44) (x := 37) (y := 1) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 26 := dV h 26 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 182) (c := .gt) (a := 196) (b := 44) (x := 26) (y := 2) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 205 := dV h 205 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 189) (c := .gt) (a := 196) (b := 44) (x := 205) (y := 3) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 202 := dV h 202 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 190) (c := .gt) (a := 196) (b := 44) (x := 202) (y := 4) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 30 := dV h 30 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 191) (c := .gt) (a := 196) (b := 44) (x := 30) (y := 5) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 192) (c := .gt) (a := 196) (b := 44) (x := 44) (y := 40) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 40 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 10 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 10 6 Valid next := judged

#print axioms verdict
