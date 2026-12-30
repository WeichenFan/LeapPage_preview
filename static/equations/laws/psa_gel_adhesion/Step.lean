import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract psa_gel_adhesion, SHA-256 6755017484523e941b3e126116b78d52a01abf887d17f7d120b0eb8506bc381c. `s j` are the states, `u k` the inputs:
(s 0) u_shear
(s 1) gamma_v
(s 2) E_visc
(s 3) tough_adhesion_active
(s 4) F_shear
(s 5) tan_delta
(s 6) G_peel
(s 7) invalid
(u 0) A_gel
(u 1) h_gel
(u 2) G_eq
(u 3) G_1
(u 4) tau_rel
(u 5) W_adh
(u 6) M_gs
(u 7) G_debond
(u 8) dt
(u 9) v_shear
-/

/-- du -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 8) * (u 9))
/-- u_next -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c0 s u))
/-- u_mid -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((1/2:ℝ) * (c0 s u)))
/-- gam_mid -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((c2 s u) / (u 1))
/-- dgv -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 8) * ((c3 s u) - (s 1))) / ((u 4) + ((1/2:ℝ) * (u 8))))
/-- gv_next -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c4 s u))
/-- gv_mid -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((1/2:ℝ) * (c4 s u)))
/-- tau_sh -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((u 2) * (c3 s u)) + ((u 3) * ((c3 s u) - (c6 s u))))
/-- F_sh -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((u 0) * (c7 s u))
/-- rate_gv -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((c4 s u) / (u 8))
/-- dE -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((((((u 8) * (u 0)) * (u 1)) * (u 3)) * (u 4)) * ((c9 s u) ^ 2))
/-- E_next -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c10 s u))
/-- wt -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (((abs (u 9)) * (u 4)) / (u 1))
/-- Gp_w -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((u 2) + (((u 3) * ((c12 s u) ^ 2)) / ((1:ℝ) + ((c12 s u) ^ 2))))
/-- Gpp_w -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (((u 3) * (c12 s u)) / ((1:ℝ) + ((c12 s u) ^ 2)))
/-- td_w -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := ((c14 s u) / (c13 s u))
/-- G_pl -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((u 5) * ((1:ℝ) + ((u 6) * (c15 s u))))
/-- next.u_shear -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- next.gamma_v -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.E_visc -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.F_shear -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.tan_delta -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := (c15 s u)
/-- next.G_peel -/
noncomputable def c22 (s u : ℕ → ℝ) : ℝ := (c16 s u)
/-- next.tough_adhesion_active -/
noncomputable def c23 (s u : ℕ → ℝ) : ℝ := (sel ((u 7) ≤ (c22 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1/250:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/250:ℝ)) ∧ ((-4/5:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (4/5:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/20:ℝ)) ∧ ((1/5000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/200:ℝ)) ∧ ((5000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (200000:ℝ)) ∧ ((10000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (600000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/100:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (5:ℝ)) ∧ ((1/200:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/2:ℝ)) ∧ ((100:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (100000:ℝ)) ∧ ((50:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (2000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1/5:ℝ)) ∧ ((-1/20:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/20:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((u 8) ≤ ((2:ℝ) * (u 4))) ∧ ((abs (s 0)) ≤ ((4/5:ℝ) * (u 1))) ∧ ((abs (c1 s u)) ≤ ((4/5:ℝ) * (u 1))) ∧ (((-1/250:ℝ) - (s 0)) ≤ (c0 s u)) ∧ ((c0 s u) ≤ ((1/250:ℝ) - (s 0))) ∧ (((-4/5:ℝ) - (s 1)) ≤ (c4 s u))
def Requires1 (s u : ℕ → ℝ) : Prop := ((c4 s u) ≤ ((4/5:ℝ) - (s 1))) ∧ ((c10 s u) ≤ ((1000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c17 s u), (c18 s u), (c19 s u), (c23 s u), (c20 s u), (c21 s u), (c22 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 10, [
    .bin .mul 16 17,
    .bin .add 0 18,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 18 20,
    .bin .add 0 21,
    .una .rcp 9,
    .bin .mul 22 23,
    .bin .sub 24 1,
    .bin .mul 16 25,
    .bin .mul 16 20,
    .bin .add 12 27,
    .una .rcp 28,
    .bin .mul 26 29,
    .bin .mul 8 16,
    .bin .mul 9 31,
    .bin .mul 11 32,
    .bin .mul 12 33,
    .una .rcp 16,
    .bin .mul 30 35,
    .bin .mul 36 36,
    .bin .mul 34 37,
    .lit 0x3ff0000000000000 (1) 1,
    .una .abs 17,
    .lit 0x3f70624dd2f1a9fc (1) 250,
    .lit 0xbf70624dd2f1a9fc (-1) 250,
    .bin .sub 42 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 43 44 39 44,
    .bin .sub 39 45,
    .bin .sub 0 41,
    .ite .gt 47 44 44 46,
    .lit 0x3fe999999999999a (4) 5,
    .lit 0xbfe999999999999a (-4) 5,
    .bin .sub 50 1,
    .ite .gt 51 44 39 44,
    .bin .sub 39 52,
    .bin .sub 1 49,
    .ite .gt 54 44 44 53,
    .ite .gt 48 44 55 44,
    .una .neg 2,
    .ite .gt 57 44 39 44,
    .bin .sub 39 58,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 2 60,
    .ite .gt 61 44 44 59,
    .ite .gt 56 44 62 44,
    .una .neg 3,
    .ite .gt 64 44 39 44,
    .bin .sub 39 65,
    .bin .sub 3 39,
    .ite .gt 67 44 44 66,
    .ite .gt 63 44 68 44,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 70 8,
    .ite .gt 71 44 39 44,
    .bin .sub 39 72,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 8 74,
    .ite .gt 75 44 44 73,
    .ite .gt 69 44 76 44,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 78 9,
    .ite .gt 79 44 39 44,
    .bin .sub 39 80,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 9 82,
    .ite .gt 83 44 44 81,
    .ite .gt 77 44 84 44,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 86 10,
    .ite .gt 87 44 39 44,
    .bin .sub 39 88,
    .lit 0x41086a0000000000 (200000) 1,
    .bin .sub 10 90,
    .ite .gt 91 44 44 89,
    .ite .gt 85 44 92 44,
    .lit 0x40c3880000000000 (10000) 1,
    .bin .sub 94 11,
    .ite .gt 95 44 39 44,
    .bin .sub 39 96,
    .lit 0x41224f8000000000 (600000) 1,
    .bin .sub 11 98,
    .ite .gt 99 44 44 97,
    .ite .gt 93 44 100 44,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 102 12,
    .ite .gt 103 44 39 44,
    .bin .sub 39 104,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 12 106,
    .ite .gt 107 44 44 105,
    .ite .gt 101 44 108 44,
    .bin .sub 82 13,
    .ite .gt 110 44 39 44,
    .bin .sub 39 111,
    .bin .sub 13 20,
    .ite .gt 113 44 44 112,
    .ite .gt 109 44 114 44,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 116 14,
    .ite .gt 117 44 39 44,
    .bin .sub 39 118,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 14 120,
    .ite .gt 121 44 44 119,
    .ite .gt 115 44 122 44,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 124 15,
    .ite .gt 125 44 39 44,
    .bin .sub 39 126,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 15 128,
    .ite .gt 129 44 44 127,
    .ite .gt 123 44 130 44,
    .bin .sub 70 16,
    .ite .gt 132 44 39 44,
    .bin .sub 39 133,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 16 135,
    .ite .gt 136 44 44 134,
    .ite .gt 131 44 137 44,
    .lit 0xbfa999999999999a (-1) 20,
    .bin .sub 139 17,
    .ite .gt 140 44 39 44,
    .bin .sub 39 141,
    .bin .sub 17 74,
    .ite .gt 143 44 44 142,
    .ite .gt 138 44 144 44,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 12 146,
    .bin .sub 16 147,
    .ite .gt 148 44 44 145,
    .una .abs 0,
    .bin .mul 9 49,
    .bin .sub 150 151,
    .ite .gt 152 44 39 44,
    .bin .sub 39 153,
    .una .abs 19,
    .bin .sub 155 151,
    .ite .gt 156 44 44 154,
    .ite .gt 149 44 157 44,
    .bin .sub 43 18,
    .ite .gt 159 44 39 44,
    .bin .sub 39 160,
    .bin .sub 41 0,
    .bin .sub 18 162,
    .ite .gt 163 44 44 161,
    .ite .gt 158 44 164 44,
    .bin .sub 51 30,
    .bin .sub 49 1,
    .bin .sub 30 167,
    .ite .gt 168 44 39 44,
    .bin .sub 39 169,
    .ite .gt 166 44 44 170,
    .ite .gt 165 44 171 44,
    .bin .sub 60 2,
    .bin .sub 38 173,
    .ite .gt 174 44 39 44,
    .bin .sub 39 175,
    .ite .gt 172 44 176 44,
    .una .abs 1,
    .bin .add 150 178,
    .una .abs 2,
    .bin .add 179 180,
    .una .abs 3,
    .bin .add 181 182,
    .una .abs 7,
    .bin .add 183 184,
    .una .abs 8,
    .bin .add 185 186,
    .una .abs 9,
    .bin .add 187 188,
    .una .abs 10,
    .bin .add 189 190,
    .una .abs 11,
    .bin .add 191 192,
    .una .abs 12,
    .bin .add 193 194,
    .una .abs 13,
    .bin .add 195 196,
    .una .abs 14,
    .bin .add 197 198,
    .una .abs 15,
    .bin .add 199 200,
    .una .abs 16,
    .bin .add 201 202,
    .bin .add 40 203,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 205 204,
    .ite .gt 206 44 39 44,
    .una .neg 7,
    .ite .gt 208 44 44 207,
    .ite .gt 7 44 44 209,
    .ite .gt 210 44 177 44,
    .ite .gt 211 44 19 0,
    .bin .add 1 30,
    .ite .gt 211 44 213 1,
    .bin .add 2 38,
    .ite .gt 211 44 215 2,
    .bin .mul 12 40,
    .bin .mul 23 217,
    .bin .mul 11 218,
    .bin .mul 218 218,
    .bin .add 39 220,
    .una .rcp 221,
    .bin .mul 219 222,
    .bin .mul 11 220,
    .bin .mul 222 224,
    .bin .add 10 225,
    .una .rcp 226,
    .bin .mul 223 227,
    .bin .mul 14 228,
    .bin .add 39 229,
    .bin .mul 13 230,
    .bin .sub 15 231,
    .ite .gt 232 44 3 39,
    .ite .gt 211 44 233 3,
    .bin .mul 10 24,
    .bin .mul 20 30,
    .bin .add 1 236,
    .bin .sub 24 237,
    .bin .mul 11 238,
    .bin .add 235 239,
    .bin .mul 8 240,
    .ite .gt 211 44 241 4,
    .ite .gt 211 44 228 5,
    .ite .gt 211 44 231 6,
    .ite .gt 211 44 44 39,
    .lit 0xbf70624dd2f1a9fc (-1152921504606847) 288230376151711744,
    .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744,
    .lit 0xbfe999999999999a (-3602879701896397) 4503599627370496,
    .lit 0x3fe999999999999a (3602879701896397) 4503599627370496,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0xbfa999999999999a (-3602879701896397) 72057594037927936],
  [212, 214, 216, 234, 242, 243, 244, 245], [⟨.ge, 0, 246⟩, ⟨.le, 0, 247⟩, ⟨.ge, 1, 248⟩, ⟨.le, 1, 249⟩, ⟨.ge, 2, 44⟩, ⟨.le, 2, 60⟩, ⟨.ge, 3, 44⟩, ⟨.le, 3, 39⟩, ⟨.ge, 7, 44⟩, ⟨.le, 7, 44⟩, ⟨.ge, 8, 250⟩, ⟨.le, 8, 251⟩, ⟨.ge, 9, 252⟩, ⟨.le, 9, 253⟩, ⟨.ge, 10, 86⟩, ⟨.le, 10, 90⟩, ⟨.ge, 11, 94⟩, ⟨.le, 11, 98⟩, ⟨.ge, 12, 254⟩, ⟨.le, 12, 106⟩, ⟨.ge, 13, 253⟩, ⟨.le, 13, 20⟩, ⟨.ge, 14, 116⟩, ⟨.le, 14, 120⟩, ⟨.ge, 15, 124⟩, ⟨.le, 15, 128⟩, ⟨.ge, 16, 250⟩, ⟨.le, 16, 255⟩, ⟨.ge, 17, 256⟩, ⟨.le, 17, 251⟩]⟩

def B0 : List Node := [.bin .mul 16 17, .bin .add 0 18, .lit 0x3fe0000000000000 (1) 2, .bin .mul 18 20, .bin .add 0 21, .una .rcp 9, .bin .mul 22 23, .bin .sub 24 1, .bin .mul 16 25, .bin .mul 16 20, .bin .add 12 27, .una .rcp 28, .bin .mul 26 29, .bin .mul 8 16, .bin .mul 9 31, .bin .mul 11 32, .bin .mul 12 33, .una .rcp 16, .bin .mul 30 35, .bin .mul 36 36, .bin .mul 34 37, .lit 0x3ff0000000000000 (1) 1, .una .abs 17, .lit 0x3f70624dd2f1a9fc (1) 250, .lit 0xbf70624dd2f1a9fc (-1) 250]
def B1 : List Node := [.bin .sub 42 0, .lit 0x0000000000000000 (0) 1, .ite .gt 43 44 39 44, .bin .sub 39 45, .bin .sub 0 41, .ite .gt 47 44 44 46, .lit 0x3fe999999999999a (4) 5, .lit 0xbfe999999999999a (-4) 5, .bin .sub 50 1, .ite .gt 51 44 39 44, .bin .sub 39 52, .bin .sub 1 49, .ite .gt 54 44 44 53, .ite .gt 48 44 55 44, .una .neg 2, .ite .gt 57 44 39 44, .bin .sub 39 58, .lit 0x408f400000000000 (1000) 1, .bin .sub 2 60, .ite .gt 61 44 44 59, .ite .gt 56 44 62 44, .una .neg 3, .ite .gt 64 44 39 44, .bin .sub 39 65, .bin .sub 3 39]
def B2 : List Node := [.ite .gt 67 44 44 66, .ite .gt 63 44 68 44, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 70 8, .ite .gt 71 44 39 44, .bin .sub 39 72, .lit 0x3fa999999999999a (1) 20, .bin .sub 8 74, .ite .gt 75 44 44 73, .ite .gt 69 44 76 44, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 78 9, .ite .gt 79 44 39 44, .bin .sub 39 80, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 9 82, .ite .gt 83 44 44 81, .ite .gt 77 44 84 44, .lit 0x40b3880000000000 (5000) 1, .bin .sub 86 10, .ite .gt 87 44 39 44, .bin .sub 39 88, .lit 0x41086a0000000000 (200000) 1, .bin .sub 10 90, .ite .gt 91 44 44 89]
def B3 : List Node := [.ite .gt 85 44 92 44, .lit 0x40c3880000000000 (10000) 1, .bin .sub 94 11, .ite .gt 95 44 39 44, .bin .sub 39 96, .lit 0x41224f8000000000 (600000) 1, .bin .sub 11 98, .ite .gt 99 44 44 97, .ite .gt 93 44 100 44, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 102 12, .ite .gt 103 44 39 44, .bin .sub 39 104, .lit 0x4014000000000000 (5) 1, .bin .sub 12 106, .ite .gt 107 44 44 105, .ite .gt 101 44 108 44, .bin .sub 82 13, .ite .gt 110 44 39 44, .bin .sub 39 111, .bin .sub 13 20, .ite .gt 113 44 44 112, .ite .gt 109 44 114 44, .lit 0x4059000000000000 (100) 1, .bin .sub 116 14]
def B4 : List Node := [.ite .gt 117 44 39 44, .bin .sub 39 118, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 14 120, .ite .gt 121 44 44 119, .ite .gt 115 44 122 44, .lit 0x4049000000000000 (50) 1, .bin .sub 124 15, .ite .gt 125 44 39 44, .bin .sub 39 126, .lit 0x409f400000000000 (2000) 1, .bin .sub 15 128, .ite .gt 129 44 44 127, .ite .gt 123 44 130 44, .bin .sub 70 16, .ite .gt 132 44 39 44, .bin .sub 39 133, .lit 0x3fc999999999999a (1) 5, .bin .sub 16 135, .ite .gt 136 44 44 134, .ite .gt 131 44 137 44, .lit 0xbfa999999999999a (-1) 20, .bin .sub 139 17, .ite .gt 140 44 39 44, .bin .sub 39 141]
def B5 : List Node := [.bin .sub 17 74, .ite .gt 143 44 44 142, .ite .gt 138 44 144 44, .lit 0x4000000000000000 (2) 1, .bin .mul 12 146, .bin .sub 16 147, .ite .gt 148 44 44 145, .una .abs 0, .bin .mul 9 49, .bin .sub 150 151, .ite .gt 152 44 39 44, .bin .sub 39 153, .una .abs 19, .bin .sub 155 151, .ite .gt 156 44 44 154, .ite .gt 149 44 157 44, .bin .sub 43 18, .ite .gt 159 44 39 44, .bin .sub 39 160, .bin .sub 41 0, .bin .sub 18 162, .ite .gt 163 44 44 161, .ite .gt 158 44 164 44, .bin .sub 51 30, .bin .sub 49 1]
def B6 : List Node := [.bin .sub 30 167, .ite .gt 168 44 39 44, .bin .sub 39 169, .ite .gt 166 44 44 170, .ite .gt 165 44 171 44, .bin .sub 60 2, .bin .sub 38 173, .ite .gt 174 44 39 44, .bin .sub 39 175, .ite .gt 172 44 176 44, .una .abs 1, .bin .add 150 178, .una .abs 2, .bin .add 179 180, .una .abs 3, .bin .add 181 182, .una .abs 7, .bin .add 183 184, .una .abs 8, .bin .add 185 186, .una .abs 9, .bin .add 187 188, .una .abs 10, .bin .add 189 190, .una .abs 11]
def B7 : List Node := [.bin .add 191 192, .una .abs 12, .bin .add 193 194, .una .abs 13, .bin .add 195 196, .una .abs 14, .bin .add 197 198, .una .abs 15, .bin .add 199 200, .una .abs 16, .bin .add 201 202, .bin .add 40 203, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 205 204, .ite .gt 206 44 39 44, .una .neg 7, .ite .gt 208 44 44 207, .ite .gt 7 44 44 209, .ite .gt 210 44 177 44, .ite .gt 211 44 19 0, .bin .add 1 30, .ite .gt 211 44 213 1, .bin .add 2 38, .ite .gt 211 44 215 2, .bin .mul 12 40]
def B8 : List Node := [.bin .mul 23 217, .bin .mul 11 218, .bin .mul 218 218, .bin .add 39 220, .una .rcp 221, .bin .mul 219 222, .bin .mul 11 220, .bin .mul 222 224, .bin .add 10 225, .una .rcp 226, .bin .mul 223 227, .bin .mul 14 228, .bin .add 39 229, .bin .mul 13 230, .bin .sub 15 231, .ite .gt 232 44 3 39, .ite .gt 211 44 233 3, .bin .mul 10 24, .bin .mul 20 30, .bin .add 1 236, .bin .sub 24 237, .bin .mul 11 238, .bin .add 235 239, .bin .mul 8 240, .ite .gt 211 44 241 4]
def B9 : List Node := [.ite .gt 211 44 228 5, .ite .gt 211 44 231 6, .ite .gt 211 44 44 39, .lit 0xbf70624dd2f1a9fc (-1152921504606847) 288230376151711744, .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744, .lit 0xbfe999999999999a (-3602879701896397) 4503599627370496, .lit 0x3fe999999999999a (3602879701896397) 4503599627370496, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0xbfa999999999999a (-3602879701896397) 72057594037927936]
def T9 : List Node := B9
def T8 : List Node := B8 ++ T9
def T7 : List Node := B7 ++ T8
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
  state : ∀ k < 8, f k = s k
  input : ∀ k < 10, f (8 + k) = u k
  rows : Rows f T0 18
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 18 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 18 ∧ Rows f T1 43 := rows_append B0 T1 18 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 43 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 43 ∧ Rows f T2 68 := rows_append B1 T2 43 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 68 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 68 ∧ Rows f T3 93 := rows_append B2 T3 68 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 93 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 93 ∧ Rows f T4 118 := rows_append B3 T4 93 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 118 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 118 ∧ Rows f T5 143 := rows_append B4 T5 118 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 143 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 143 ∧ Rows f T6 168 := rows_append B5 T6 143 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 168 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 168 ∧ Rows f T7 193 := rows_append B6 T7 168 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 193 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 193 ∧ Rows f T8 218 := rows_append B7 T8 193 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 218 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 218 ∧ Rows f T9 243 := rows_append B8 T9 218 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 243 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 18 = f 16 * f 17 ∧ f 19 = f 0 + f 18 ∧ f 20 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 21 = f 18 * f 20 ∧ f 22 = f 0 + f 21 ∧ f 23 = (f 9)⁻¹ ∧ f 24 = f 22 * f 23 ∧ f 25 = f 24 - f 1 ∧ f 26 = f 16 * f 25 ∧ f 27 = f 16 * f 20 ∧ f 28 = f 12 + f 27 ∧ f 29 = (f 28)⁻¹ ∧ f 30 = f 26 * f 29 ∧ f 31 = f 8 * f 16 ∧ f 32 = f 9 * f 31 ∧ f 33 = f 11 * f 32 ∧ f 34 = f 12 * f 33 ∧ f 35 = (f 16)⁻¹ ∧ f 36 = f 30 * f 35 ∧ f 37 = f 36 * f 36 ∧ f 38 = f 34 * f 37 ∧ f 39 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 40 = |f 17| ∧ f 41 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) ∧ f 42 = (((-1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) ∧ True := (k0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 16 * f 17 := (S0 E).1
theorem r19 (E : Eqs s u f) : f 19 = f 0 + f 18 := (S0 E).2.1
theorem r20 (E : Eqs s u f) : f 20 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 18 * f 20 := (S0 E).2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 0 + f 21 := (S0 E).2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (f 9)⁻¹ := (S0 E).2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 22 * f 23 := (S0 E).2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 24 - f 1 := (S0 E).2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 16 * f 25 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 16 * f 20 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 12 + f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (f 28)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 26 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 8 * f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 9 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 11 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 12 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (f 16)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 30 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 36 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 34 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = |f 17| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = (((-1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 43 = f 42 - f 0 ∧ f 44 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = sel (f 44 < f 43) (f 39) (f 44) ∧ f 46 = f 39 - f 45 ∧ f 47 = f 0 - f 41 ∧ f 48 = sel (f 44 < f 47) (f 44) (f 46) ∧ f 49 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 50 = (((-4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 51 = f 50 - f 1 ∧ f 52 = sel (f 44 < f 51) (f 39) (f 44) ∧ f 53 = f 39 - f 52 ∧ f 54 = f 1 - f 49 ∧ f 55 = sel (f 44 < f 54) (f 44) (f 53) ∧ f 56 = sel (f 44 < f 48) (f 55) (f 44) ∧ f 57 = -f 2 ∧ f 58 = sel (f 44 < f 57) (f 39) (f 44) ∧ f 59 = f 39 - f 58 ∧ f 60 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 61 = f 2 - f 60 ∧ f 62 = sel (f 44 < f 61) (f 44) (f 59) ∧ f 63 = sel (f 44 < f 56) (f 62) (f 44) ∧ f 64 = -f 3 ∧ f 65 = sel (f 44 < f 64) (f 39) (f 44) ∧ f 66 = f 39 - f 65 ∧ f 67 = f 3 - f 39 ∧ True := (k1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 42 - f 0 := (S1 E).1
theorem r44 (E : Eqs s u f) : f 44 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 44 < f 43) (f 39) (f 44) := (S1 E).2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 39 - f 45 := (S1 E).2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 0 - f 41 := (S1 E).2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 44 < f 47) (f 44) (f 46) := (S1 E).2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((-4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 50 - f 1 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 44 < f 51) (f 39) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 39 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 44 < f 54) (f 44) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 44 < f 48) (f 55) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 44 < f 57) (f 39) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 39 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 2 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 44 < f 61) (f 44) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 44 < f 56) (f 62) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = -f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 44 < f 64) (f 39) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 39 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 3 - f 39 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 68 = sel (f 44 < f 67) (f 44) (f 66) ∧ f 69 = sel (f 44 < f 63) (f 68) (f 44) ∧ f 70 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 71 = f 70 - f 8 ∧ f 72 = sel (f 44 < f 71) (f 39) (f 44) ∧ f 73 = f 39 - f 72 ∧ f 74 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 75 = f 8 - f 74 ∧ f 76 = sel (f 44 < f 75) (f 44) (f 73) ∧ f 77 = sel (f 44 < f 69) (f 76) (f 44) ∧ f 78 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 79 = f 78 - f 9 ∧ f 80 = sel (f 44 < f 79) (f 39) (f 44) ∧ f 81 = f 39 - f 80 ∧ f 82 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 83 = f 9 - f 82 ∧ f 84 = sel (f 44 < f 83) (f 44) (f 81) ∧ f 85 = sel (f 44 < f 77) (f 84) (f 44) ∧ f 86 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 87 = f 86 - f 10 ∧ f 88 = sel (f 44 < f 87) (f 39) (f 44) ∧ f 89 = f 39 - f 88 ∧ f 90 = (((200000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 91 = f 10 - f 90 ∧ f 92 = sel (f 44 < f 91) (f 44) (f 89) ∧ True := (k2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 44 < f 67) (f 44) (f 66) := (S2 E).1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 44 < f 63) (f 68) (f 44) := (S2 E).2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 70 - f 8 := (S2 E).2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 44 < f 71) (f 39) (f 44) := (S2 E).2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 39 - f 72 := (S2 E).2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 8 - f 74 := (S2 E).2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 44 < f 75) (f 44) (f 73) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 44 < f 69) (f 76) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 78 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 44 < f 79) (f 39) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 39 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 9 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 44 < f 83) (f 44) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 44 < f 77) (f 84) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 86 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 44 < f 87) (f 39) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 39 - f 88 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = (((200000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 10 - f 90 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 44 < f 91) (f 44) (f 89) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 93 = sel (f 44 < f 85) (f 92) (f 44) ∧ f 94 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 95 = f 94 - f 11 ∧ f 96 = sel (f 44 < f 95) (f 39) (f 44) ∧ f 97 = f 39 - f 96 ∧ f 98 = (((600000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 99 = f 11 - f 98 ∧ f 100 = sel (f 44 < f 99) (f 44) (f 97) ∧ f 101 = sel (f 44 < f 93) (f 100) (f 44) ∧ f 102 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 103 = f 102 - f 12 ∧ f 104 = sel (f 44 < f 103) (f 39) (f 44) ∧ f 105 = f 39 - f 104 ∧ f 106 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 107 = f 12 - f 106 ∧ f 108 = sel (f 44 < f 107) (f 44) (f 105) ∧ f 109 = sel (f 44 < f 101) (f 108) (f 44) ∧ f 110 = f 82 - f 13 ∧ f 111 = sel (f 44 < f 110) (f 39) (f 44) ∧ f 112 = f 39 - f 111 ∧ f 113 = f 13 - f 20 ∧ f 114 = sel (f 44 < f 113) (f 44) (f 112) ∧ f 115 = sel (f 44 < f 109) (f 114) (f 44) ∧ f 116 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 117 = f 116 - f 14 ∧ True := (k3 E).1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 44 < f 85) (f 92) (f 44) := (S3 E).1
theorem r94 (E : Eqs s u f) : f 94 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r95 (E : Eqs s u f) : f 95 = f 94 - f 11 := (S3 E).2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 44 < f 95) (f 39) (f 44) := (S3 E).2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 39 - f 96 := (S3 E).2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((600000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 11 - f 98 := (S3 E).2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 44 < f 99) (f 44) (f 97) := (S3 E).2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 44 < f 93) (f 100) (f 44) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 102 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 44 < f 103) (f 39) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 39 - f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 12 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 44 < f 107) (f 44) (f 105) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 44 < f 101) (f 108) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 82 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 44 < f 110) (f 39) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 39 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 13 - f 20 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 44 < f 113) (f 44) (f 112) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 44 < f 109) (f 114) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 116 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 118 = sel (f 44 < f 117) (f 39) (f 44) ∧ f 119 = f 39 - f 118 ∧ f 120 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 121 = f 14 - f 120 ∧ f 122 = sel (f 44 < f 121) (f 44) (f 119) ∧ f 123 = sel (f 44 < f 115) (f 122) (f 44) ∧ f 124 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 125 = f 124 - f 15 ∧ f 126 = sel (f 44 < f 125) (f 39) (f 44) ∧ f 127 = f 39 - f 126 ∧ f 128 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 129 = f 15 - f 128 ∧ f 130 = sel (f 44 < f 129) (f 44) (f 127) ∧ f 131 = sel (f 44 < f 123) (f 130) (f 44) ∧ f 132 = f 70 - f 16 ∧ f 133 = sel (f 44 < f 132) (f 39) (f 44) ∧ f 134 = f 39 - f 133 ∧ f 135 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 136 = f 16 - f 135 ∧ f 137 = sel (f 44 < f 136) (f 44) (f 134) ∧ f 138 = sel (f 44 < f 131) (f 137) (f 44) ∧ f 139 = (((-1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 140 = f 139 - f 17 ∧ f 141 = sel (f 44 < f 140) (f 39) (f 44) ∧ f 142 = f 39 - f 141 ∧ True := (k4 E).1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 44 < f 117) (f 39) (f 44) := (S4 E).1
theorem r119 (E : Eqs s u f) : f 119 = f 39 - f 118 := (S4 E).2.1
theorem r120 (E : Eqs s u f) : f 120 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 14 - f 120 := (S4 E).2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 44 < f 121) (f 44) (f 119) := (S4 E).2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 44 < f 115) (f 122) (f 44) := (S4 E).2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 124 - f 15 := (S4 E).2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 44 < f 125) (f 39) (f 44) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 39 - f 126 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 15 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 44 < f 129) (f 44) (f 127) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 44 < f 123) (f 130) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 70 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 44 < f 132) (f 39) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 39 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 16 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 44 < f 136) (f 44) (f 134) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 44 < f 131) (f 137) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = (((-1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 139 - f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 44 < f 140) (f 39) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 39 - f 141 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 143 = f 17 - f 74 ∧ f 144 = sel (f 44 < f 143) (f 44) (f 142) ∧ f 145 = sel (f 44 < f 138) (f 144) (f 44) ∧ f 146 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 147 = f 12 * f 146 ∧ f 148 = f 16 - f 147 ∧ f 149 = sel (f 44 < f 148) (f 44) (f 145) ∧ f 150 = |f 0| ∧ f 151 = f 9 * f 49 ∧ f 152 = f 150 - f 151 ∧ f 153 = sel (f 44 < f 152) (f 39) (f 44) ∧ f 154 = f 39 - f 153 ∧ f 155 = |f 19| ∧ f 156 = f 155 - f 151 ∧ f 157 = sel (f 44 < f 156) (f 44) (f 154) ∧ f 158 = sel (f 44 < f 149) (f 157) (f 44) ∧ f 159 = f 43 - f 18 ∧ f 160 = sel (f 44 < f 159) (f 39) (f 44) ∧ f 161 = f 39 - f 160 ∧ f 162 = f 41 - f 0 ∧ f 163 = f 18 - f 162 ∧ f 164 = sel (f 44 < f 163) (f 44) (f 161) ∧ f 165 = sel (f 44 < f 158) (f 164) (f 44) ∧ f 166 = f 51 - f 30 ∧ f 167 = f 49 - f 1 ∧ True := (k5 E).1
theorem r143 (E : Eqs s u f) : f 143 = f 17 - f 74 := (S5 E).1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 44 < f 143) (f 44) (f 142) := (S5 E).2.1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 44 < f 138) (f 144) (f 44) := (S5 E).2.2.1
theorem r146 (E : Eqs s u f) : f 146 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 12 * f 146 := (S5 E).2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 16 - f 147 := (S5 E).2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 44 < f 148) (f 44) (f 145) := (S5 E).2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = |f 0| := (S5 E).2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 9 * f 49 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 150 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 44 < f 152) (f 39) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 39 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = |f 19| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 155 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 44 < f 156) (f 44) (f 154) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 44 < f 149) (f 157) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 43 - f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 44 < f 159) (f 39) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 39 - f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 41 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 18 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 44 < f 163) (f 44) (f 161) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 44 < f 158) (f 164) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 51 - f 30 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 49 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 168 = f 30 - f 167 ∧ f 169 = sel (f 44 < f 168) (f 39) (f 44) ∧ f 170 = f 39 - f 169 ∧ f 171 = sel (f 44 < f 166) (f 44) (f 170) ∧ f 172 = sel (f 44 < f 165) (f 171) (f 44) ∧ f 173 = f 60 - f 2 ∧ f 174 = f 38 - f 173 ∧ f 175 = sel (f 44 < f 174) (f 39) (f 44) ∧ f 176 = f 39 - f 175 ∧ f 177 = sel (f 44 < f 172) (f 176) (f 44) ∧ f 178 = |f 1| ∧ f 179 = f 150 + f 178 ∧ f 180 = |f 2| ∧ f 181 = f 179 + f 180 ∧ f 182 = |f 3| ∧ f 183 = f 181 + f 182 ∧ f 184 = |f 7| ∧ f 185 = f 183 + f 184 ∧ f 186 = |f 8| ∧ f 187 = f 185 + f 186 ∧ f 188 = |f 9| ∧ f 189 = f 187 + f 188 ∧ f 190 = |f 10| ∧ f 191 = f 189 + f 190 ∧ f 192 = |f 11| ∧ True := (k6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 30 - f 167 := (S6 E).1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 44 < f 168) (f 39) (f 44) := (S6 E).2.1
theorem r170 (E : Eqs s u f) : f 170 = f 39 - f 169 := (S6 E).2.2.1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 44 < f 166) (f 44) (f 170) := (S6 E).2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 44 < f 165) (f 171) (f 44) := (S6 E).2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 60 - f 2 := (S6 E).2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 38 - f 173 := (S6 E).2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 44 < f 174) (f 39) (f 44) := (S6 E).2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 39 - f 175 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 44 < f 172) (f 176) (f 44) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = |f 1| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 150 + f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = |f 2| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 179 + f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = |f 3| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 181 + f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 183 + f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 185 + f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 187 + f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 189 + f 190 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 193 = f 191 + f 192 ∧ f 194 = |f 12| ∧ f 195 = f 193 + f 194 ∧ f 196 = |f 13| ∧ f 197 = f 195 + f 196 ∧ f 198 = |f 14| ∧ f 199 = f 197 + f 198 ∧ f 200 = |f 15| ∧ f 201 = f 199 + f 200 ∧ f 202 = |f 16| ∧ f 203 = f 201 + f 202 ∧ f 204 = f 40 + f 203 ∧ f 205 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 206 = f 205 - f 204 ∧ f 207 = sel (f 44 < f 206) (f 39) (f 44) ∧ f 208 = -f 7 ∧ f 209 = sel (f 44 < f 208) (f 44) (f 207) ∧ f 210 = sel (f 44 < f 7) (f 44) (f 209) ∧ f 211 = sel (f 44 < f 210) (f 177) (f 44) ∧ f 212 = sel (f 44 < f 211) (f 19) (f 0) ∧ f 213 = f 1 + f 30 ∧ f 214 = sel (f 44 < f 211) (f 213) (f 1) ∧ f 215 = f 2 + f 38 ∧ f 216 = sel (f 44 < f 211) (f 215) (f 2) ∧ f 217 = f 12 * f 40 ∧ True := (k7 E).1
theorem r193 (E : Eqs s u f) : f 193 = f 191 + f 192 := (S7 E).1
theorem r194 (E : Eqs s u f) : f 194 = |f 12| := (S7 E).2.1
theorem r195 (E : Eqs s u f) : f 195 = f 193 + f 194 := (S7 E).2.2.1
theorem r196 (E : Eqs s u f) : f 196 = |f 13| := (S7 E).2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = f 195 + f 196 := (S7 E).2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = |f 14| := (S7 E).2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 197 + f 198 := (S7 E).2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = |f 15| := (S7 E).2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 199 + f 200 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = |f 16| := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 201 + f 202 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 40 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 205 - f 204 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 44 < f 206) (f 39) (f 44) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = -f 7 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 44 < f 208) (f 44) (f 207) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = sel (f 44 < f 7) (f 44) (f 209) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 44 < f 210) (f 177) (f 44) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = sel (f 44 < f 211) (f 19) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 1 + f 30 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = sel (f 44 < f 211) (f 213) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 2 + f 38 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = sel (f 44 < f 211) (f 215) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 12 * f 40 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 218 = f 23 * f 217 ∧ f 219 = f 11 * f 218 ∧ f 220 = f 218 * f 218 ∧ f 221 = f 39 + f 220 ∧ f 222 = (f 221)⁻¹ ∧ f 223 = f 219 * f 222 ∧ f 224 = f 11 * f 220 ∧ f 225 = f 222 * f 224 ∧ f 226 = f 10 + f 225 ∧ f 227 = (f 226)⁻¹ ∧ f 228 = f 223 * f 227 ∧ f 229 = f 14 * f 228 ∧ f 230 = f 39 + f 229 ∧ f 231 = f 13 * f 230 ∧ f 232 = f 15 - f 231 ∧ f 233 = sel (f 44 < f 232) (f 3) (f 39) ∧ f 234 = sel (f 44 < f 211) (f 233) (f 3) ∧ f 235 = f 10 * f 24 ∧ f 236 = f 20 * f 30 ∧ f 237 = f 1 + f 236 ∧ f 238 = f 24 - f 237 ∧ f 239 = f 11 * f 238 ∧ f 240 = f 235 + f 239 ∧ f 241 = f 8 * f 240 ∧ f 242 = sel (f 44 < f 211) (f 241) (f 4) ∧ True := (k8 E).1
theorem r218 (E : Eqs s u f) : f 218 = f 23 * f 217 := (S8 E).1
theorem r219 (E : Eqs s u f) : f 219 = f 11 * f 218 := (S8 E).2.1
theorem r220 (E : Eqs s u f) : f 220 = f 218 * f 218 := (S8 E).2.2.1
theorem r221 (E : Eqs s u f) : f 221 = f 39 + f 220 := (S8 E).2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = (f 221)⁻¹ := (S8 E).2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = f 219 * f 222 := (S8 E).2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = f 11 * f 220 := (S8 E).2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 222 * f 224 := (S8 E).2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 10 + f 225 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = (f 226)⁻¹ := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 223 * f 227 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 14 * f 228 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 39 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 13 * f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = f 15 - f 231 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = sel (f 44 < f 232) (f 3) (f 39) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = sel (f 44 < f 211) (f 233) (f 3) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 10 * f 24 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = f 20 * f 30 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 1 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = f 24 - f 237 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 11 * f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = f 235 + f 239 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 8 * f 240 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = sel (f 44 < f 211) (f 241) (f 4) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 243 = sel (f 44 < f 211) (f 228) (f 5) ∧ f 244 = sel (f 44 < f 211) (f 231) (f 6) ∧ f 245 = sel (f 44 < f 211) (f 44) (f 39) ∧ f 246 = (((-1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 247 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 248 = (((-3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 249 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 250 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 251 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 252 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ f 253 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 254 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 255 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 256 = (((-3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ True := a9 E
theorem r243 (E : Eqs s u f) : f 243 = sel (f 44 < f 211) (f 228) (f 5) := (S9 E).1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 44 < f 211) (f 231) (f 6) := (S9 E).2.1
theorem r245 (E : Eqs s u f) : f 245 = sel (f 44 < f 211) (f 44) (f 39) := (S9 E).2.2.1
theorem r246 (E : Eqs s u f) : f 246 = (((-1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = (((-3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = (((-3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (s 7) := E.state 7 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 0) := E.input 0 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 1) := E.input 1 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 2) := E.input 2 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 3) := E.input 3 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 4) := E.input 4 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 5) := E.input 5 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 6) := E.input 6 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 7) := E.input 7 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (u 8) := E.input 8 (by decide)
theorem l17 (E : Eqs s u f) : f 17 = (u 9) := E.input 9 (by decide)
theorem n20 (E : Eqs s u f) : f 20 = (1/2:ℝ) := lit_of (r20 E) (by norm_num)
theorem n39 (E : Eqs s u f) : f 39 = (1:ℝ) := lit_of (r39 E) (by norm_num)
theorem n41 (E : Eqs s u f) : f 41 = (1/250:ℝ) := lit_of (r41 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (-1/250:ℝ) := lit_of (r42 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (0:ℝ) := lit_of (r44 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (4/5:ℝ) := lit_of (r49 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (-4/5:ℝ) := lit_of (r50 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (1000:ℝ) := lit_of (r60 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1/100000:ℝ) := lit_of (r70 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (1/20:ℝ) := lit_of (r74 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (1/5000:ℝ) := lit_of (r78 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1/200:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (5000:ℝ) := lit_of (r86 E) (by norm_num)
theorem n90 (E : Eqs s u f) : f 90 = (200000:ℝ) := lit_of (r90 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (10000:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (600000:ℝ) := lit_of (r98 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (1/100:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (5:ℝ) := lit_of (r106 E) (by norm_num)
theorem n116 (E : Eqs s u f) : f 116 = (100:ℝ) := lit_of (r116 E) (by norm_num)
theorem n120 (E : Eqs s u f) : f 120 = (100000:ℝ) := lit_of (r120 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (50:ℝ) := lit_of (r124 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (2000:ℝ) := lit_of (r128 E) (by norm_num)
theorem n135 (E : Eqs s u f) : f 135 = (1/5:ℝ) := lit_of (r135 E) (by norm_num)
theorem n139 (E : Eqs s u f) : f 139 = (-1/20:ℝ) := lit_of (r139 E) (by norm_num)
theorem n146 (E : Eqs s u f) : f 146 = (2:ℝ) := lit_of (r146 E) (by norm_num)
theorem n205 (E : Eqs s u f) : f 205 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r205 E) (by norm_num)
theorem n246 (E : Eqs s u f) : f 246 = (-1152921504606847/288230376151711744:ℝ) := lit_of (r246 E) (by norm_num)
theorem n247 (E : Eqs s u f) : f 247 = (1152921504606847/288230376151711744:ℝ) := lit_of (r247 E) (by norm_num)
theorem n248 (E : Eqs s u f) : f 248 = (-3602879701896397/4503599627370496:ℝ) := lit_of (r248 E) (by norm_num)
theorem n249 (E : Eqs s u f) : f 249 = (3602879701896397/4503599627370496:ℝ) := lit_of (r249 E) (by norm_num)
theorem n250 (E : Eqs s u f) : f 250 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r250 E) (by norm_num)
theorem n251 (E : Eqs s u f) : f 251 = (3602879701896397/72057594037927936:ℝ) := lit_of (r251 E) (by norm_num)
theorem n252 (E : Eqs s u f) : f 252 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r252 E) (by norm_num)
theorem n253 (E : Eqs s u f) : f 253 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r253 E) (by norm_num)
theorem n254 (E : Eqs s u f) : f 254 = (5764607523034235/576460752303423488:ℝ) := lit_of (r254 E) (by norm_num)
theorem n255 (E : Eqs s u f) : f 255 = (3602879701896397/18014398509481984:ℝ) := lit_of (r255 E) (by norm_num)
theorem n256 (E : Eqs s u f) : f 256 = (-3602879701896397/72057594037927936:ℝ) := lit_of (r256 E) (by norm_num)
def P45 (f : ℕ → ℝ) : Prop := (f 44 < f 43)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n39 E) (n44 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n39 E) (b45 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n44 E) (b46 E)
def P52 (f : ℕ → ℝ) : Prop := (f 44 < f 51)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n39 E) (n44 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n39 E) (b52 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 54) ∧ P53 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n44 E) (b53 E)
def P56 (f : ℕ → ℝ) : Prop := P48 f ∧ P55 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and (r56 E) ((gt_zero (n44 E) rfl).trans (says_pos (b48 E))) (b55 E) (n44 E)
def P58 (f : ℕ → ℝ) : Prop := (f 44 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n39 E) (n44 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n39 E) (b58 E)
def P62 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 61) ∧ P59 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and_not (r62 E) Iff.rfl (n44 E) (b59 E)
def P63 (f : ℕ → ℝ) : Prop := P56 f ∧ P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and (r63 E) ((gt_zero (n44 E) rfl).trans (says_pos (b56 E))) (b62 E) (n44 E)
def P65 (f : ℕ → ℝ) : Prop := (f 44 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n39 E) (n44 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n39 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 67) ∧ P66 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and_not (r68 E) Iff.rfl (n44 E) (b66 E)
def P69 (f : ℕ → ℝ) : Prop := P63 f ∧ P68 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and (r69 E) ((gt_zero (n44 E) rfl).trans (says_pos (b63 E))) (b68 E) (n44 E)
def P72 (f : ℕ → ℝ) : Prop := (f 44 < f 71)
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_if (r72 E) (n39 E) (n44 E) Iff.rfl
def P73 (f : ℕ → ℝ) : Prop := ¬P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_not (r73 E) (n39 E) (b72 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n44 E) (b73 E)
def P77 (f : ℕ → ℝ) : Prop := P69 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n44 E) rfl).trans (says_pos (b69 E))) (b76 E) (n44 E)
def P80 (f : ℕ → ℝ) : Prop := (f 44 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n39 E) (n44 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n39 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n44 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := P77 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n44 E) rfl).trans (says_pos (b77 E))) (b84 E) (n44 E)
def P88 (f : ℕ → ℝ) : Prop := (f 44 < f 87)
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_if (r88 E) (n39 E) (n44 E) Iff.rfl
def P89 (f : ℕ → ℝ) : Prop := ¬P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_not (r89 E) (n39 E) (b88 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 91) ∧ P89 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n44 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := P85 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n44 E) rfl).trans (says_pos (b85 E))) (b92 E) (n44 E)
def P96 (f : ℕ → ℝ) : Prop := (f 44 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n39 E) (n44 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n39 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n44 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := P93 f ∧ P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and (r101 E) ((gt_zero (n44 E) rfl).trans (says_pos (b93 E))) (b100 E) (n44 E)
def P104 (f : ℕ → ℝ) : Prop := (f 44 < f 103)
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_if (r104 E) (n39 E) (n44 E) Iff.rfl
def P105 (f : ℕ → ℝ) : Prop := ¬P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_not (r105 E) (n39 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 107) ∧ P105 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n44 E) (b105 E)
def P109 (f : ℕ → ℝ) : Prop := P101 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n44 E) rfl).trans (says_pos (b101 E))) (b108 E) (n44 E)
def P111 (f : ℕ → ℝ) : Prop := (f 44 < f 110)
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_if (r111 E) (n39 E) (n44 E) Iff.rfl
def P112 (f : ℕ → ℝ) : Prop := ¬P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_not (r112 E) (n39 E) (b111 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 113) ∧ P112 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n44 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := P109 f ∧ P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n44 E) rfl).trans (says_pos (b109 E))) (b114 E) (n44 E)
def P118 (f : ℕ → ℝ) : Prop := (f 44 < f 117)
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_if (r118 E) (n39 E) (n44 E) Iff.rfl
def P119 (f : ℕ → ℝ) : Prop := ¬P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_not (r119 E) (n39 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 121) ∧ P119 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and_not (r122 E) Iff.rfl (n44 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := P115 f ∧ P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and (r123 E) ((gt_zero (n44 E) rfl).trans (says_pos (b115 E))) (b122 E) (n44 E)
def P126 (f : ℕ → ℝ) : Prop := (f 44 < f 125)
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_if (r126 E) (n39 E) (n44 E) Iff.rfl
def P127 (f : ℕ → ℝ) : Prop := ¬P126 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_not (r127 E) (n39 E) (b126 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 129) ∧ P127 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n44 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := P123 f ∧ P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and (r131 E) ((gt_zero (n44 E) rfl).trans (says_pos (b123 E))) (b130 E) (n44 E)
def P133 (f : ℕ → ℝ) : Prop := (f 44 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n39 E) (n44 E) Iff.rfl
def P134 (f : ℕ → ℝ) : Prop := ¬P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_not (r134 E) (n39 E) (b133 E)
def P137 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 136) ∧ P134 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and_not (r137 E) Iff.rfl (n44 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := P131 f ∧ P137 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and (r138 E) ((gt_zero (n44 E) rfl).trans (says_pos (b131 E))) (b137 E) (n44 E)
def P141 (f : ℕ → ℝ) : Prop := (f 44 < f 140)
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_if (r141 E) (n39 E) (n44 E) Iff.rfl
def P142 (f : ℕ → ℝ) : Prop := ¬P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_not (r142 E) (n39 E) (b141 E)
def P144 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 143) ∧ P142 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and_not (r144 E) Iff.rfl (n44 E) (b142 E)
def P145 (f : ℕ → ℝ) : Prop := P138 f ∧ P144 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and (r145 E) ((gt_zero (n44 E) rfl).trans (says_pos (b138 E))) (b144 E) (n44 E)
def P149 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 148) ∧ P145 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and_not (r149 E) Iff.rfl (n44 E) (b145 E)
def P153 (f : ℕ → ℝ) : Prop := (f 44 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n39 E) (n44 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n39 E) (b153 E)
def P157 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 156) ∧ P154 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and_not (r157 E) Iff.rfl (n44 E) (b154 E)
def P158 (f : ℕ → ℝ) : Prop := P149 f ∧ P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and (r158 E) ((gt_zero (n44 E) rfl).trans (says_pos (b149 E))) (b157 E) (n44 E)
def P160 (f : ℕ → ℝ) : Prop := (f 44 < f 159)
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_if (r160 E) (n39 E) (n44 E) Iff.rfl
def P161 (f : ℕ → ℝ) : Prop := ¬P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_not (r161 E) (n39 E) (b160 E)
def P164 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 163) ∧ P161 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and_not (r164 E) Iff.rfl (n44 E) (b161 E)
def P165 (f : ℕ → ℝ) : Prop := P158 f ∧ P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_and (r165 E) ((gt_zero (n44 E) rfl).trans (says_pos (b158 E))) (b164 E) (n44 E)
def P169 (f : ℕ → ℝ) : Prop := (f 44 < f 168)
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_if (r169 E) (n39 E) (n44 E) Iff.rfl
def P170 (f : ℕ → ℝ) : Prop := ¬P169 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_not (r170 E) (n39 E) (b169 E)
def P171 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 166) ∧ P170 f
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_and_not (r171 E) Iff.rfl (n44 E) (b170 E)
def P172 (f : ℕ → ℝ) : Prop := P165 f ∧ P171 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_and (r172 E) ((gt_zero (n44 E) rfl).trans (says_pos (b165 E))) (b171 E) (n44 E)
def P175 (f : ℕ → ℝ) : Prop := (f 44 < f 174)
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_if (r175 E) (n39 E) (n44 E) Iff.rfl
def P176 (f : ℕ → ℝ) : Prop := ¬P175 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_not (r176 E) (n39 E) (b175 E)
def P177 (f : ℕ → ℝ) : Prop := P172 f ∧ P176 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_and (r177 E) ((gt_zero (n44 E) rfl).trans (says_pos (b172 E))) (b176 E) (n44 E)
def P207 (f : ℕ → ℝ) : Prop := (f 44 < f 206)
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_if (r207 E) (n39 E) (n44 E) Iff.rfl
def P209 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 208) ∧ P207 f
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_and_not (r209 E) Iff.rfl (n44 E) (b207 E)
def P210 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 7) ∧ P209 f
theorem b210 (E : Eqs s u f) : Says (f 210) (P210 f) := says_and_not (r210 E) Iff.rfl (n44 E) (b209 E)
def P211 (f : ℕ → ℝ) : Prop := P210 f ∧ P177 f
theorem b211 (E : Eqs s u f) : Says (f 211) (P211 f) := says_and (r211 E) ((gt_zero (n44 E) rfl).trans (says_pos (b210 E))) (b177 E) (n44 E)
def P245 (f : ℕ → ℝ) : Prop := ¬P211 f
theorem b245 (E : Eqs s u f) : Says (f 245) (P245 f) := says_unless (r245 E) (n44 E) (n39 E) ((gt_zero (n44 E) rfl).trans (says_pos (b211 E)))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((-1/250:ℝ) - (s 0))
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (sub_of (r43 E) (n42 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 44 < f 43) ↔ ((-1/250:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (t43 E)))
theorem g1 (E : Eqs s u f) : ¬(f 44 < f 47) ↔ ((s 0) ≤ (1/250:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r47 E) (l0 E) (n41 E))))
noncomputable def p51 (s u : ℕ → ℝ) : ℝ := ((-4/5:ℝ) - (s 1))
theorem t51 (E : Eqs s u f) : f 51 = (p51 s u) := (sub_of (r51 E) (n50 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 44 < f 51) ↔ ((-4/5:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (t51 E)))
theorem g3 (E : Eqs s u f) : ¬(f 44 < f 54) ↔ ((s 1) ≤ (4/5:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r54 E) (l1 E) (n49 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 44 < f 57) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r57 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 44 < f 61) ↔ ((s 2) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r61 E) (l2 E) (n60 E))))
theorem g6 (E : Eqs s u f) : ¬(f 44 < f 64) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r64 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 44 < f 67) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r67 E) (l3 E) (n39 E))))
theorem g8 (E : Eqs s u f) : ¬(f 44 < f 71) ↔ ((1/100000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r71 E) (n70 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 44 < f 75) ↔ ((u 0) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r75 E) (l8 E) (n74 E))))
theorem g10 (E : Eqs s u f) : ¬(f 44 < f 79) ↔ ((1/5000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r79 E) (n78 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 44 < f 83) ↔ ((u 1) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r83 E) (l9 E) (n82 E))))
theorem g12 (E : Eqs s u f) : ¬(f 44 < f 87) ↔ ((5000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r87 E) (n86 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 44 < f 91) ↔ ((u 2) ≤ (200000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r91 E) (l10 E) (n90 E))))
theorem g14 (E : Eqs s u f) : ¬(f 44 < f 95) ↔ ((10000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r95 E) (n94 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 44 < f 99) ↔ ((u 3) ≤ (600000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r99 E) (l11 E) (n98 E))))
theorem g16 (E : Eqs s u f) : ¬(f 44 < f 103) ↔ ((1/100:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r103 E) (n102 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 44 < f 107) ↔ ((u 4) ≤ (5:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r107 E) (l12 E) (n106 E))))
theorem g18 (E : Eqs s u f) : ¬(f 44 < f 110) ↔ ((1/200:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r110 E) (n82 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 44 < f 113) ↔ ((u 5) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r113 E) (l13 E) (n20 E))))
theorem g20 (E : Eqs s u f) : ¬(f 44 < f 117) ↔ ((100:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r117 E) (n116 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 44 < f 121) ↔ ((u 6) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r121 E) (l14 E) (n120 E))))
theorem g22 (E : Eqs s u f) : ¬(f 44 < f 125) ↔ ((50:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r125 E) (n124 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 44 < f 129) ↔ ((u 7) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r129 E) (l15 E) (n128 E))))
theorem g24 (E : Eqs s u f) : ¬(f 44 < f 132) ↔ ((1/100000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r132 E) (n70 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 44 < f 136) ↔ ((u 8) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r136 E) (l16 E) (n135 E))))
theorem g26 (E : Eqs s u f) : ¬(f 44 < f 140) ↔ ((-1/20:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r140 E) (n139 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 44 < f 143) ↔ ((u 9) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r143 E) (l17 E) (n74 E))))
theorem g28 (E : Eqs s u f) : ¬(f 44 < f 208) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r208 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 44 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem e2 (x0 x1 : ℝ) : (x0 - (x1 * (2:ℝ))) = (x0 - ((2:ℝ) * x1)) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 44 < f 148) ↔ ((u 8) ≤ ((2:ℝ) * (u 4))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r148 E) (l16 E) (mul_of (r147 E) (l12 E) (n146 E))).trans (e2 (u 8) (u 4)))))
theorem t150 (E : Eqs s u f) : f 150 = (abs (s 0)) := (abs_of (r150 E) (l0 E))
noncomputable def p151 (s u : ℕ → ℝ) : ℝ := ((u 1) * (4/5:ℝ))
theorem t151 (E : Eqs s u f) : f 151 = (p151 s u) := (mul_of (r151 E) (l9 E) (n49 E))
theorem e3 (x0 x1 : ℝ) : (x0 - (x1 * (4/5:ℝ))) = (x0 - ((4/5:ℝ) * x1)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 44 < f 152) ↔ ((abs (s 0)) ≤ ((4/5:ℝ) * (u 1))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r152 E) (t150 E) (t151 E)).trans (e3 (abs (s 0)) (u 1)))))
theorem t18 (E : Eqs s u f) : f 18 = (c0 s u) := (mul_of (r18 E) (l16 E) (l17 E))
theorem t19 (E : Eqs s u f) : f 19 = (c1 s u) := (add_of (r19 E) (l0 E) (t18 E))
theorem t155 (E : Eqs s u f) : f 155 = (abs (c1 s u)) := (abs_of (r155 E) (t19 E))
theorem g32 (E : Eqs s u f) : ¬(f 44 < f 156) ↔ ((abs (c1 s u)) ≤ ((4/5:ℝ) * (u 1))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r156 E) (t155 E) (t151 E)).trans (e3 (abs (c1 s u)) (u 1)))))
theorem g33 (E : Eqs s u f) : ¬(f 44 < f 159) ↔ (((-1/250:ℝ) - (s 0)) ≤ (c0 s u)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r159 E) (t43 E) (t18 E))))
theorem g34 (E : Eqs s u f) : ¬(f 44 < f 163) ↔ ((c0 s u) ≤ ((1/250:ℝ) - (s 0))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r163 E) (t18 E) (sub_of (r162 E) (n41 E) (l0 E)))))
theorem e4 (x0 x1 : ℝ) : (x0 + (x1 * (1/2:ℝ))) = (x0 + ((1/2:ℝ) * x1)) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c2 s u) := ((add_of (r22 E) (l0 E) (mul_of (r21 E) (t18 E) (n20 E))).trans (e4 (s 0) (c0 s u)))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((u 1)⁻¹)
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (rcp_of (r23 E) (l9 E))
theorem e5 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t24 (E : Eqs s u f) : f 24 = (c3 s u) := ((mul_of (r24 E) (t22 E) (t23 E)).trans (e5 (c2 s u) (u 1)))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 - x2)) * ((x3 + (x0 * (1/2:ℝ)))⁻¹)) = ((x0 * (x1 - x2)) / (x3 + ((1/2:ℝ) * x0))) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c4 s u) := ((mul_of (r30 E) (mul_of (r26 E) (l16 E) (sub_of (r25 E) (t24 E) (l1 E))) (rcp_of (r29 E) (add_of (r28 E) (l12 E) (mul_of (r27 E) (l16 E) (n20 E))))).trans (e6 (u 8) (c3 s u) (s 1) (u 4)))
theorem g35 (E : Eqs s u f) : ¬(f 44 < f 166) ↔ (((-4/5:ℝ) - (s 1)) ≤ (c4 s u)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r166 E) (t51 E) (t30 E))))
theorem g36 (E : Eqs s u f) : ¬(f 44 < f 168) ↔ ((c4 s u) ≤ ((4/5:ℝ) - (s 1))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r168 E) (t30 E) (sub_of (r167 E) (n49 E) (l1 E)))))
theorem t36 (E : Eqs s u f) : f 36 = (c9 s u) := ((mul_of (r36 E) (t30 E) (rcp_of (r35 E) (l16 E))).trans (e5 (c4 s u) (u 8)))
theorem e7 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 * (x1 * (x2 * (x3 * x4)))) * (x5 * x5)) = (((((x4 * x3) * x2) * x1) * x0) * (x5 ^ 2)) := by field_identity
theorem t38 (E : Eqs s u f) : f 38 = (c10 s u) := ((mul_of (r38 E) (mul_of (r34 E) (l12 E) (mul_of (r33 E) (l11 E) (mul_of (r32 E) (l9 E) (mul_of (r31 E) (l8 E) (l16 E))))) (mul_of (r37 E) (t36 E) (t36 E))).trans (e7 (u 4) (u 3) (u 1) (u 0) (u 8) (c9 s u)))
theorem g37 (E : Eqs s u f) : ¬(f 44 < f 174) ↔ ((c10 s u) ≤ ((1000:ℝ) - (s 2))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r174 E) (t38 E) (sub_of (r173 E) (n60 E) (l2 E)))))
theorem m40 (E : Eqs s u f) (h : Valid s u) : f 40 ≤ (1/20:ℝ) := abs_le_of (r40 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m150 (E : Eqs s u f) (h : Valid s u) : f 150 ≤ (1/250:ℝ) := abs_le_of (r150 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (4/5:ℝ) := abs_le_of (r178 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (201/250:ℝ) := add_bound (r179 E) (m150 E h) (m178 E h) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (1000:ℝ) := abs_le_of (r180 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (250201/250:ℝ) := add_bound (r181 E) (m179 E h) (m180 E h) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (1:ℝ) := abs_le_of (r182 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (250451/250:ℝ) := add_bound (r183 E) (m181 E h) (m182 E h) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (0:ℝ) := abs_le_of (r184 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (250451/250:ℝ) := add_bound (r185 E) (m183 E h) (m184 E h) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (1/20:ℝ) := abs_le_of (r186 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (500927/500:ℝ) := add_bound (r187 E) (m185 E h) (m186 E h) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (1/200:ℝ) := abs_le_of (r188 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (1001859/1000:ℝ) := add_bound (r189 E) (m187 E h) (m188 E h) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (200000:ℝ) := abs_le_of (r190 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (201001859/1000:ℝ) := add_bound (r191 E) (m189 E h) (m190 E h) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (600000:ℝ) := abs_le_of (r192 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (801001859/1000:ℝ) := add_bound (r193 E) (m191 E h) (m192 E h) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (5:ℝ) := abs_le_of (r194 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (801006859/1000:ℝ) := add_bound (r195 E) (m193 E h) (m194 E h) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (1/2:ℝ) := abs_le_of (r196 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (801007359/1000:ℝ) := add_bound (r197 E) (m195 E h) (m196 E h) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (100000:ℝ) := abs_le_of (r198 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (901007359/1000:ℝ) := add_bound (r199 E) (m197 E h) (m198 E h) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (2000:ℝ) := abs_le_of (r200 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (903007359/1000:ℝ) := add_bound (r201 E) (m199 E h) (m200 E h) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (1/5:ℝ) := abs_le_of (r202 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (903007559/1000:ℝ) := add_bound (r203 E) (m201 E h) (m202 E h) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (903007609/1000:ℝ) := add_bound (r204 E) (m40 E h) (m203 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P211 f) : Valid s u := by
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
  have q16 := q15.1
  have q17 := q15.2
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
  have q38 := q36.1
  have q39 := q36.2
  have q40 := q38.1
  have q41 := q38.2
  have q42 := q40.1
  have q43 := q40.2
  have q44 := q41.1
  have q45 := q41.2
  have q46 := q39.1
  have q47 := q39.2
  have q48 := q37.1
  have q49 := q37.2
  have q50 := q35.1
  have q51 := q35.2
  have q52 := q33.1
  have q53 := q33.2
  have q54 := q31.1
  have q55 := q31.2
  have q56 := q29.1
  have q57 := q29.2
  have q58 := q27.1
  have q59 := q27.2
  have q60 := q25.1
  have q61 := q25.2
  have q62 := q23.1
  have q63 := q23.2
  have q64 := q21.1
  have q65 := q21.2
  have q66 := q19.1
  have q67 := q19.2
  have q68 := q17.1
  have q69 := q17.2
  have q70 := q13.1
  have q71 := q13.2
  have q72 := q11.1
  have q73 := q11.2
  have q74 := q9.1
  have q75 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q45) (And.intro ((g3 E).1 q44) (And.intro ((g4 E).1 q47) (And.intro ((g5 E).1 q46) (And.intro ((g6 E).1 q49) ((g7 E).1 q48)))))))) (And.intro (And.intro ((g8 E).1 q51) (And.intro ((g9 E).1 q50) (And.intro ((g10 E).1 q53) (And.intro ((g11 E).1 q52) (And.intro ((g12 E).1 q55) (And.intro ((g13 E).1 q54) (And.intro ((g14 E).1 q57) ((g15 E).1 q56)))))))) (And.intro (And.intro ((g16 E).1 q59) (And.intro ((g17 E).1 q58) (And.intro ((g18 E).1 q61) (And.intro ((g19 E).1 q60) (And.intro ((g20 E).1 q63) (And.intro ((g21 E).1 q62) (And.intro ((g22 E).1 q65) ((g23 E).1 q64)))))))) (And.intro ((g24 E).1 q67) (And.intro ((g25 E).1 q66) (And.intro ((g26 E).1 q69) ((g27 E).1 q68))))))) (And.intro (And.intro ((g28 E).1 q4) (And.intro ((g29 E).1 q2) (And.intro ((g30 E).1 q14) (And.intro ((g31 E).1 q71) (And.intro ((g32 E).1 q70) (And.intro ((g33 E).1 q73) (And.intro ((g34 E).1 q72) ((g35 E).1 q74)))))))) (And.intro ((g36 E).1 q75) ((g37 E).1 q7))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P211 f := by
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
  have v100 : P100 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v101 : P101 f := And.intro v93 v100
  have v108 : P108 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v109 : P109 f := And.intro v101 v108
  have v114 : P114 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v115 : P115 f := And.intro v109 v114
  have v122 : P122 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v123 : P123 f := And.intro v115 v122
  have v130 : P130 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v131 : P131 f := And.intro v123 v130
  have v137 : P137 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v138 : P138 f := And.intro v131 v137
  have v144 : P144 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v145 : P145 f := And.intro v138 v144
  have v149 : P149 f := And.intro ((g30 E).2 h.2.1.2.2.1) v145
  have v157 : P157 f := And.intro ((g32 E).2 h.2.1.2.2.2.2.1) ((g31 E).2 h.2.1.2.2.2.1)
  have v158 : P158 f := And.intro v149 v157
  have v164 : P164 f := And.intro ((g34 E).2 h.2.1.2.2.2.2.2.2.1) ((g33 E).2 h.2.1.2.2.2.2.2.1)
  have v165 : P165 f := And.intro v158 v164
  have v171 : P171 f := And.intro ((g35 E).2 h.2.1.2.2.2.2.2.2.2) ((g36 E).2 h.2.2.1)
  have v172 : P172 f := And.intro v165 v171
  have v177 : P177 f := And.intro v172 ((g37 E).2 h.2.2.2)
  have v209 : P209 f := And.intro ((g28 E).2 h.2.1.1) ((gt_zero (n44 E) rfl).2 (fits (r206 E) (n205 E) (m204 E h) (by norm_num)))
  have v210 : P210 f := And.intro ((g29 E).2 h.2.1.2.1) v209
  have v211 : P211 f := And.intro v210 v177
  exact v211
theorem valid (E : Eqs s u f) : f 44 < f 211 ↔ Valid s u :=
  ((gt_zero (n44 E) rfl).trans (says_pos (b211 E))).trans ⟨back E, forth E⟩
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 212 = (c17 s u) := (pick_yes (r212 E) (valid E) h).trans (t19 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 212 = (s 0) := (pick_no (r212 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t213 (E : Eqs s u f) : f 213 = (c5 s u) := (add_of (r213 E) (l1 E) (t30 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 214 = (c18 s u) := (pick_yes (r214 E) (valid E) h).trans (t213 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 214 = (s 1) := (pick_no (r214 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t215 (E : Eqs s u f) : f 215 = (c11 s u) := (add_of (r215 E) (l2 E) (t38 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 216 = (c19 s u) := (pick_yes (r216 E) (valid E) h).trans (t215 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 216 = (s 2) := (pick_no (r216 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t40 (E : Eqs s u f) : f 40 = (abs (u 9)) := (abs_of (r40 E) (l17 E))
theorem e8 (x0 x1 x2 : ℝ) : ((x0⁻¹) * (x1 * x2)) = ((x2 * x1) / x0) := by field_identity
theorem t218 (E : Eqs s u f) : f 218 = (c12 s u) := ((mul_of (r218 E) (t23 E) (mul_of (r217 E) (l12 E) (t40 E))).trans (e8 (u 1) (u 4) (abs (u 9))))
noncomputable def p220 (s u : ℕ → ℝ) : ℝ := ((c12 s u) * (c12 s u))
theorem t220 (E : Eqs s u f) : f 220 = (p220 s u) := (mul_of (r220 E) (t218 E) (t218 E))
noncomputable def p222 (s u : ℕ → ℝ) : ℝ := (((1:ℝ) + (p220 s u))⁻¹)
theorem t222 (E : Eqs s u f) : f 222 = (p222 s u) := (rcp_of (r222 E) (add_of (r221 E) (n39 E) (t220 E)))
theorem e9 (x0 x1 : ℝ) : ((x0 * x1) * (((1:ℝ) + (x1 * x1))⁻¹)) = ((x0 * x1) / ((1:ℝ) + (x1 ^ 2))) := by field_identity
theorem t223 (E : Eqs s u f) : f 223 = (c14 s u) := ((mul_of (r223 E) (mul_of (r219 E) (l11 E) (t218 E)) (t222 E)).trans (e9 (u 3) (c12 s u)))
theorem e10 (x0 x1 x2 : ℝ) : (x0 + ((((1:ℝ) + (x1 * x1))⁻¹) * (x2 * (x1 * x1)))) = (x0 + ((x2 * (x1 ^ 2)) / ((1:ℝ) + (x1 ^ 2)))) := by field_identity
theorem t226 (E : Eqs s u f) : f 226 = (c13 s u) := ((add_of (r226 E) (l10 E) (mul_of (r225 E) (t222 E) (mul_of (r224 E) (l11 E) (t220 E)))).trans (e10 (u 2) (c12 s u) (u 3)))
theorem t228 (E : Eqs s u f) : f 228 = (c15 s u) := ((mul_of (r228 E) (t223 E) (rcp_of (r227 E) (t226 E))).trans (e5 (c14 s u) (c13 s u)))
theorem t231 (E : Eqs s u f) : f 231 = (c16 s u) := (mul_of (r231 E) (l13 E) (add_of (r230 E) (n39 E) (mul_of (r229 E) (l14 E) (t228 E))))
theorem t233 (E : Eqs s u f) : f 233 = (c23 s u) := (unless_of (r233 E) ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r232 E) (l15 E) (t231 E)))) (l3 E) (n39 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 234 = (c23 s u) := (pick_yes (r234 E) (valid E) h).trans (t233 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 234 = (s 3) := (pick_no (r234 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t237 (E : Eqs s u f) : f 237 = (c6 s u) := (add_of (r237 E) (l1 E) (mul_of (r236 E) (n20 E) (t30 E)))
theorem t240 (E : Eqs s u f) : f 240 = (c7 s u) := (add_of (r240 E) (mul_of (r235 E) (l10 E) (t24 E)) (mul_of (r239 E) (l11 E) (sub_of (r238 E) (t24 E) (t237 E))))
theorem t241 (E : Eqs s u f) : f 241 = (c8 s u) := (mul_of (r241 E) (l8 E) (t240 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 242 = (c20 s u) := (pick_yes (r242 E) (valid E) h).trans (t241 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 242 = (s 4) := (pick_no (r242 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 243 = (c21 s u) := (pick_yes (r243 E) (valid E) h).trans (t228 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 243 = (s 5) := (pick_no (r243 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 244 = (c22 s u) := (pick_yes (r244 E) (valid E) h).trans (t231 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 244 = (s 6) := (pick_no (r244 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 245 = (0:ℝ) := (pick_yes (r245 E) (valid E) h).trans (n44 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 245 = (1:ℝ) := (pick_no (r245 E) (valid E) h).trans (n39 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 231471100262700489842500024892152925825334942560465694044148682711219612418048 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 7039781128921974018917319269885277896453286713133038110510766524806201344 k = true → prog.defR s u k := closed_sound (C := 7039781128921974018917319269885277896453286713133038110510766524806201344) (K := []) (N := [9, 16, 28, 221, 226]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.2.1.2.2.1))) (And.intro (ne_of (l16 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1))) (And.intro (ne_of (add_of (r28 (eqs s u)) (l12 (eqs s u)) (mul_of (r27 (eqs s u)) (l16 (eqs s u)) (n20 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ)))))) (And.intro (ne_of (add_of (r221 (eqs s u)) (n39 (eqs s u)) (t220 (eqs s u))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (show (0:ℝ) ≤ (p220 s u) from (mul_nonneg (show (0:ℝ) ≤ (c12 s u) from (div_nonneg (mul_nonneg (abs_nonneg (u 9)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.2.1.1))) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.2.1.2.2.1)))) (show (0:ℝ) ≤ (c12 s u) from (div_nonneg (mul_nonneg (abs_nonneg (u 9)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.2.1.1))) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.2.1.2.2.1))))))))) (And.intro (ne_of (t226 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c13 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5000:ℝ)) h.1.2.1.2.2.2.2.1) (div_nonneg (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) h.1.2.1.2.2.2.2.2.2.1)) (pow_nonneg (show (0:ℝ) ≤ (c12 s u) from (div_nonneg (mul_nonneg (abs_nonneg (u 9)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.2.1.1))) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.2.1.2.2.1)))) 2)) (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (pow_nonneg (show (0:ℝ) ≤ (c12 s u) from (div_nonneg (mul_nonneg (abs_nonneg (u 9)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.2.1.1))) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.2.1.2.2.1)))) 2)))))))) trivial))))) trivial
theorem d172 (s u : ℕ → ℝ) : prog.defR s u 172 := (defR_ite (k := 154) (c := .gt) (a := 165) (b := 44) (x := 171) (y := 44) wf (by decide +kernel) (by decide +kernel) (dU s u 165 (by decide +kernel) (by decide +kernel)) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 5892774601718200566197257245512053139211513775783936) (K := []) (N := [9, 28]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b165 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r28 (eqs s u)) (l12 (eqs s u)) (mul_of (r27 (eqs s u)) (l16 (eqs s u)) (n20 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b165 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b165 (eqs s u)))).1 t0).1.1.2.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))) trivial)) trivial 171 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem d177 (s u : ℕ → ℝ) : prog.defR s u 177 := (defR_ite (k := 159) (c := .gt) (a := 172) (b := 44) (x := 176) (y := 44) wf (by decide +kernel) (by decide +kernel) (d172 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 179589321195221350588868792244176858608261187184623616) (K := []) (N := [9, 16, 28]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (l16 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).1.1.1.2.1.2.2)))) (And.intro (ne_of (add_of (r28 (eqs s u)) (l12 (eqs s u)) (mul_of (r27 (eqs s u)) (l16 (eqs s u)) (n20 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).1.1.1.2.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))) trivial))) trivial 176 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem d211 (s u : ℕ → ℝ) : prog.defR s u 211 := (defR_ite (k := 193) (c := .gt) (a := 210) (b := 44) (x := 177) (y := 44) wf (by decide +kernel) (by decide +kernel) (dU s u 210 (by decide +kernel) (by decide +kernel)) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (d177 s u)) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 19 := (dU s u 19 (by decide +kernel) (by decide +kernel))
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 194) (c := .gt) (a := 211) (b := 44) (x := 19) (y := 0) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 213 := dV h 213 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 196) (c := .gt) (a := 211) (b := 44) (x := 213) (y := 1) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 215 := dV h 215 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 198) (c := .gt) (a := 211) (b := 44) (x := 215) (y := 2) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 233 := dV h 233 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 216) (c := .gt) (a := 211) (b := 44) (x := 233) (y := 3) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 241 := dV h 241 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 224) (c := .gt) (a := 211) (b := 44) (x := 241) (y := 4) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 228 := dV h 228 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 225) (c := .gt) (a := 211) (b := 44) (x := 228) (y := 5) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 231 := dV h 231 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 226) (c := .gt) (a := 211) (b := 44) (x := 231) (y := 6) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 227) (c := .gt) (a := 211) (b := 44) (x := 44) (y := 39) wf (by decide +kernel) (by decide +kernel) (d211 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 39 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 10 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 10 7 Valid next := judged

#print axioms verdict
