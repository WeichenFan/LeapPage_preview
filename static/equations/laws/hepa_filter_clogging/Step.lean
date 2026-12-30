import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract hepa_filter_clogging, SHA-256 0640662c1d66071d94f700f5117198a82fba33f401120427835c946d925c6dc6. `s j` are the states, `u k` the inputs:
(s 0) m_cap
(s 1) m_pen
(s 2) E_fan
(s 3) replace_filter
(s 4) alpha_eff
(s 5) dp_filter
(s 6) P_fan
(s 7) invalid
(u 0) A_filt
(u 1) Z_filt
(u 2) d_fib
(u 3) alpha_0
(u 4) rho_dep
(u 5) mu_air
(u 6) c_davies
(u 7) eta_base
(u 8) k_clog_eta
(u 9) dp_limit
(u 10) dt
(u 11) u_face
(u 12) c_inlet
-/

/-- V_bed -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) * (u 1))
/-- al_eff -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 3) + ((s 0) / ((u 4) * (c0 s u))))
/-- eta_cap -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (min ((u 7) + ((u 8) * ((c1 s u) - (u 3)))) (1999/2000:ℝ))
/-- Q_air -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 0) * (u 11))
/-- dm_in -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 10) * (c3 s u)) * (u 12))
/-- dm_c -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((c2 s u) * (c4 s u))
/-- dm_p -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((c4 s u) - (c5 s u))
/-- mc_next -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c5 s u))
/-- mp_next -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c6 s u))
/-- al_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((u 3) + ((c7 s u) / ((u 4) * (c0 s u))))
/-- al_32 -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((c1 s u) * (Real.sqrt (c1 s u)))
/-- dp_f -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (((((((u 5) * (u 1)) * (u 11)) / ((u 2) ^ 2)) * (u 6)) * (c10 s u)) * ((1:ℝ) + ((56:ℝ) * ((c1 s u) ^ 3))))
/-- P_f -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((c11 s u) * (c3 s u))
/-- dE -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((u 10) * (c12 s u))
/-- E_next -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c13 s u))
/-- next.m_cap -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.m_pen -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.E_fan -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c14 s u)
/-- next.alpha_eff -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- next.dp_filter -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.P_fan -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := (c12 s u)
/-- next.replace_filter -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := (sel ((u 9) ≤ (c19 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/2:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1/2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (10000000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/2000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2:ℝ)) ∧ ((1/2000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/20:ℝ)) ∧ ((1/2000000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/20000:ℝ)) ∧ ((1/100:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (3/10:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((500:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (3000:ℝ)) ∧ ((3/200000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/40000:ℝ)) ∧ ((40:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (90:ℝ)) ∧ ((1/10:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (999/1000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (2:ℝ)) ∧ ((200:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (5000:ℝ)) ∧ ((1/100:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (60:ℝ)) ∧ ((1/100:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (5:ℝ))
def Ranges4 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 12)) ∧ ((u 12) ≤ (1/20:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u ∧ Ranges4 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((c1 s u) ≤ (9/20:ℝ)) ∧ ((c9 s u) ≤ (9/20:ℝ)) ∧ (((4:ℝ) * (c5 s u)) ≤ (1/2:ℝ)) ∧ ((c5 s u) ≤ ((1/2:ℝ) - (s 0))) ∧ (((4:ℝ) * (c6 s u)) ≤ (1/2:ℝ)) ∧ ((c6 s u) ≤ ((1/2:ℝ) - (s 1)))
def Requires1 (s u : ℕ → ℝ) : Prop := (((4:ℝ) * (c13 s u)) ≤ (10000000:ℝ)) ∧ ((c13 s u) ≤ ((10000000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c15 s u), (c16 s u), (c17 s u), (c21 s u), (c18 s u), (c19 s u), (c20 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 13, [
    .bin .mul 8 9,
    .bin .mul 12 21,
    .una .rcp 22,
    .bin .mul 0 23,
    .bin .add 11 24,
    .bin .sub 25 11,
    .bin .mul 16 26,
    .bin .add 15 27,
    .lit 0x3feffbe76c8b4396 (1999) 2000,
    .bin .sub 28 29,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 30 31 29 28,
    .bin .mul 8 19,
    .bin .mul 18 33,
    .bin .mul 20 34,
    .bin .mul 32 35,
    .bin .add 0 36,
    .bin .sub 35 36,
    .bin .mul 9 13,
    .bin .mul 19 39,
    .bin .mul 10 10,
    .una .rcp 41,
    .bin .mul 40 42,
    .bin .mul 14 43,
    .una .sqrt 25,
    .bin .mul 25 45,
    .bin .mul 44 46,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x404c000000000000 (56) 1,
    .bin .mul 25 25,
    .bin .mul 25 50,
    .bin .mul 49 51,
    .bin .add 48 52,
    .bin .mul 47 53,
    .bin .mul 33 54,
    .bin .mul 18 55,
    .una .neg 0,
    .ite .gt 57 31 48 31,
    .bin .sub 48 58,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 0 60,
    .ite .gt 61 31 31 59,
    .una .neg 1,
    .ite .gt 63 31 48 31,
    .bin .sub 48 64,
    .bin .sub 1 60,
    .ite .gt 66 31 31 65,
    .ite .gt 62 31 67 31,
    .una .neg 2,
    .ite .gt 69 31 48 31,
    .bin .sub 48 70,
    .lit 0x416312d000000000 (10000000) 1,
    .bin .sub 2 72,
    .ite .gt 73 31 31 71,
    .ite .gt 68 31 74 31,
    .una .neg 3,
    .ite .gt 76 31 48 31,
    .bin .sub 48 77,
    .bin .sub 3 48,
    .ite .gt 79 31 31 78,
    .ite .gt 75 31 80 31,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 82 8,
    .ite .gt 83 31 48 31,
    .bin .sub 48 84,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 8 86,
    .ite .gt 87 31 31 85,
    .ite .gt 81 31 88 31,
    .bin .sub 82 9,
    .ite .gt 90 31 48 31,
    .bin .sub 48 91,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 9 93,
    .ite .gt 94 31 31 92,
    .ite .gt 89 31 95 31,
    .lit 0x3ea0c6f7a0b5ed8d (1) 2000000,
    .bin .sub 97 10,
    .ite .gt 98 31 48 31,
    .bin .sub 48 99,
    .lit 0x3f0a36e2eb1c432d (1) 20000,
    .bin .sub 10 101,
    .ite .gt 102 31 31 100,
    .ite .gt 96 31 103 31,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 105 11,
    .ite .gt 106 31 48 31,
    .bin .sub 48 107,
    .lit 0x3fd3333333333333 (3) 10,
    .bin .sub 11 109,
    .ite .gt 110 31 31 108,
    .ite .gt 104 31 111 31,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 113 12,
    .ite .gt 114 31 48 31,
    .bin .sub 48 115,
    .lit 0x40a7700000000000 (3000) 1,
    .bin .sub 12 117,
    .ite .gt 118 31 31 116,
    .ite .gt 112 31 119 31,
    .lit 0x3eef75104d551d69 (3) 200000,
    .bin .sub 121 13,
    .ite .gt 122 31 48 31,
    .bin .sub 48 123,
    .lit 0x3efa36e2eb1c432d (1) 40000,
    .bin .sub 13 125,
    .ite .gt 126 31 31 124,
    .ite .gt 120 31 127 31,
    .lit 0x4044000000000000 (40) 1,
    .bin .sub 129 14,
    .ite .gt 130 31 48 31,
    .bin .sub 48 131,
    .lit 0x4056800000000000 (90) 1,
    .bin .sub 14 133,
    .ite .gt 134 31 31 132,
    .ite .gt 128 31 135 31,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 137 15,
    .ite .gt 138 31 48 31,
    .bin .sub 48 139,
    .lit 0x3feff7ced916872b (999) 1000,
    .bin .sub 15 141,
    .ite .gt 142 31 31 140,
    .ite .gt 136 31 143 31,
    .una .neg 16,
    .ite .gt 145 31 48 31,
    .bin .sub 48 146,
    .bin .sub 16 86,
    .ite .gt 148 31 31 147,
    .ite .gt 144 31 149 31,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 151 17,
    .ite .gt 152 31 48 31,
    .bin .sub 48 153,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 17 155,
    .ite .gt 156 31 31 154,
    .ite .gt 150 31 157 31,
    .bin .sub 105 18,
    .ite .gt 159 31 48 31,
    .bin .sub 48 160,
    .lit 0x404e000000000000 (60) 1,
    .bin .sub 18 162,
    .ite .gt 163 31 31 161,
    .ite .gt 158 31 164 31,
    .bin .sub 105 19,
    .ite .gt 166 31 48 31,
    .bin .sub 48 167,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 19 169,
    .ite .gt 170 31 31 168,
    .ite .gt 165 31 171 31,
    .una .neg 20,
    .ite .gt 173 31 48 31,
    .bin .sub 48 174,
    .bin .sub 20 93,
    .ite .gt 176 31 31 175,
    .ite .gt 172 31 177 31,
    .lit 0x3fdccccccccccccd (9) 20,
    .bin .sub 25 179,
    .bin .mul 23 37,
    .bin .add 11 181,
    .bin .sub 182 179,
    .ite .gt 183 31 48 31,
    .bin .sub 48 184,
    .ite .gt 180 31 31 185,
    .ite .gt 178 31 186 31,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 36 188,
    .bin .sub 189 60,
    .bin .sub 60 0,
    .bin .sub 36 191,
    .ite .gt 192 31 48 31,
    .bin .sub 48 193,
    .ite .gt 190 31 31 194,
    .ite .gt 187 31 195 31,
    .bin .mul 38 188,
    .bin .sub 197 60,
    .bin .sub 60 1,
    .bin .sub 38 199,
    .ite .gt 200 31 48 31,
    .bin .sub 48 201,
    .ite .gt 198 31 31 202,
    .ite .gt 196 31 203 31,
    .bin .mul 56 188,
    .bin .sub 205 72,
    .bin .sub 72 2,
    .bin .sub 56 207,
    .ite .gt 208 31 48 31,
    .bin .sub 48 209,
    .ite .gt 206 31 31 210,
    .ite .gt 204 31 211 31,
    .una .abs 0,
    .una .abs 1,
    .bin .add 213 214,
    .una .abs 2,
    .bin .add 215 216,
    .una .abs 3,
    .bin .add 217 218,
    .una .abs 7,
    .bin .add 219 220,
    .una .abs 8,
    .bin .add 221 222,
    .una .abs 9,
    .bin .add 223 224,
    .una .abs 10,
    .bin .add 225 226,
    .una .abs 11,
    .bin .add 227 228,
    .una .abs 12,
    .bin .add 229 230,
    .una .abs 13,
    .bin .add 231 232,
    .una .abs 14,
    .bin .add 233 234,
    .una .abs 15,
    .bin .add 235 236,
    .una .abs 16,
    .bin .add 237 238,
    .una .abs 17,
    .bin .add 239 240,
    .una .abs 18,
    .bin .add 241 242,
    .una .abs 19,
    .bin .add 243 244,
    .una .abs 20,
    .bin .add 245 246,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 248 247,
    .ite .gt 249 31 48 31,
    .una .neg 7,
    .ite .gt 251 31 31 250,
    .ite .gt 7 31 31 252,
    .ite .gt 253 31 212 31,
    .ite .gt 254 31 37 0,
    .bin .add 1 38,
    .ite .gt 254 31 256 1,
    .bin .add 2 56,
    .ite .gt 254 31 258 2,
    .bin .sub 17 54,
    .ite .gt 260 31 3 48,
    .ite .gt 254 31 261 3,
    .ite .gt 254 31 25 4,
    .ite .gt 254 31 54 5,
    .ite .gt 254 31 55 6,
    .ite .gt 254 31 31 48,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3ea0c6f7a0b5ed8d (4722366482869645) 9444732965739290427392,
    .lit 0x3f0a36e2eb1c432d (7378697629483821) 147573952589676412928,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984,
    .lit 0x3eef75104d551d69 (8854437155380585) 590295810358705651712,
    .lit 0x3efa36e2eb1c432d (7378697629483821) 295147905179352825856,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3feff7ced916872b (8998192055486251) 9007199254740992],
  [255, 257, 259, 262, 263, 264, 265, 266], [⟨.ge, 0, 31⟩, ⟨.le, 0, 60⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 60⟩, ⟨.ge, 2, 31⟩, ⟨.le, 2, 72⟩, ⟨.ge, 3, 31⟩, ⟨.le, 3, 48⟩, ⟨.ge, 7, 31⟩, ⟨.le, 7, 31⟩, ⟨.ge, 8, 267⟩, ⟨.le, 8, 86⟩, ⟨.ge, 9, 267⟩, ⟨.le, 9, 268⟩, ⟨.ge, 10, 269⟩, ⟨.le, 10, 270⟩, ⟨.ge, 11, 271⟩, ⟨.le, 11, 272⟩, ⟨.ge, 12, 113⟩, ⟨.le, 12, 117⟩, ⟨.ge, 13, 273⟩, ⟨.le, 13, 274⟩, ⟨.ge, 14, 129⟩, ⟨.le, 14, 133⟩, ⟨.ge, 15, 275⟩, ⟨.le, 15, 276⟩, ⟨.ge, 16, 31⟩, ⟨.le, 16, 86⟩, ⟨.ge, 17, 151⟩, ⟨.le, 17, 155⟩, ⟨.ge, 18, 271⟩, ⟨.le, 18, 162⟩, ⟨.ge, 19, 271⟩, ⟨.le, 19, 169⟩, ⟨.ge, 20, 31⟩, ⟨.le, 20, 268⟩]⟩

def B0 : List Node := [.bin .mul 8 9, .bin .mul 12 21, .una .rcp 22, .bin .mul 0 23, .bin .add 11 24, .bin .sub 25 11, .bin .mul 16 26, .bin .add 15 27, .lit 0x3feffbe76c8b4396 (1999) 2000, .bin .sub 28 29, .lit 0x0000000000000000 (0) 1, .ite .gt 30 31 29 28, .bin .mul 8 19, .bin .mul 18 33, .bin .mul 20 34, .bin .mul 32 35, .bin .add 0 36, .bin .sub 35 36, .bin .mul 9 13, .bin .mul 19 39, .bin .mul 10 10, .una .rcp 41, .bin .mul 40 42, .bin .mul 14 43, .una .sqrt 25]
def B1 : List Node := [.bin .mul 25 45, .bin .mul 44 46, .lit 0x3ff0000000000000 (1) 1, .lit 0x404c000000000000 (56) 1, .bin .mul 25 25, .bin .mul 25 50, .bin .mul 49 51, .bin .add 48 52, .bin .mul 47 53, .bin .mul 33 54, .bin .mul 18 55, .una .neg 0, .ite .gt 57 31 48 31, .bin .sub 48 58, .lit 0x3fe0000000000000 (1) 2, .bin .sub 0 60, .ite .gt 61 31 31 59, .una .neg 1, .ite .gt 63 31 48 31, .bin .sub 48 64, .bin .sub 1 60, .ite .gt 66 31 31 65, .ite .gt 62 31 67 31, .una .neg 2, .ite .gt 69 31 48 31]
def B2 : List Node := [.bin .sub 48 70, .lit 0x416312d000000000 (10000000) 1, .bin .sub 2 72, .ite .gt 73 31 31 71, .ite .gt 68 31 74 31, .una .neg 3, .ite .gt 76 31 48 31, .bin .sub 48 77, .bin .sub 3 48, .ite .gt 79 31 31 78, .ite .gt 75 31 80 31, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 82 8, .ite .gt 83 31 48 31, .bin .sub 48 84, .lit 0x4000000000000000 (2) 1, .bin .sub 8 86, .ite .gt 87 31 31 85, .ite .gt 81 31 88 31, .bin .sub 82 9, .ite .gt 90 31 48 31, .bin .sub 48 91, .lit 0x3fa999999999999a (1) 20, .bin .sub 9 93, .ite .gt 94 31 31 92]
def B3 : List Node := [.ite .gt 89 31 95 31, .lit 0x3ea0c6f7a0b5ed8d (1) 2000000, .bin .sub 97 10, .ite .gt 98 31 48 31, .bin .sub 48 99, .lit 0x3f0a36e2eb1c432d (1) 20000, .bin .sub 10 101, .ite .gt 102 31 31 100, .ite .gt 96 31 103 31, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 105 11, .ite .gt 106 31 48 31, .bin .sub 48 107, .lit 0x3fd3333333333333 (3) 10, .bin .sub 11 109, .ite .gt 110 31 31 108, .ite .gt 104 31 111 31, .lit 0x407f400000000000 (500) 1, .bin .sub 113 12, .ite .gt 114 31 48 31, .bin .sub 48 115, .lit 0x40a7700000000000 (3000) 1, .bin .sub 12 117, .ite .gt 118 31 31 116, .ite .gt 112 31 119 31]
def B4 : List Node := [.lit 0x3eef75104d551d69 (3) 200000, .bin .sub 121 13, .ite .gt 122 31 48 31, .bin .sub 48 123, .lit 0x3efa36e2eb1c432d (1) 40000, .bin .sub 13 125, .ite .gt 126 31 31 124, .ite .gt 120 31 127 31, .lit 0x4044000000000000 (40) 1, .bin .sub 129 14, .ite .gt 130 31 48 31, .bin .sub 48 131, .lit 0x4056800000000000 (90) 1, .bin .sub 14 133, .ite .gt 134 31 31 132, .ite .gt 128 31 135 31, .lit 0x3fb999999999999a (1) 10, .bin .sub 137 15, .ite .gt 138 31 48 31, .bin .sub 48 139, .lit 0x3feff7ced916872b (999) 1000, .bin .sub 15 141, .ite .gt 142 31 31 140, .ite .gt 136 31 143 31, .una .neg 16]
def B5 : List Node := [.ite .gt 145 31 48 31, .bin .sub 48 146, .bin .sub 16 86, .ite .gt 148 31 31 147, .ite .gt 144 31 149 31, .lit 0x4069000000000000 (200) 1, .bin .sub 151 17, .ite .gt 152 31 48 31, .bin .sub 48 153, .lit 0x40b3880000000000 (5000) 1, .bin .sub 17 155, .ite .gt 156 31 31 154, .ite .gt 150 31 157 31, .bin .sub 105 18, .ite .gt 159 31 48 31, .bin .sub 48 160, .lit 0x404e000000000000 (60) 1, .bin .sub 18 162, .ite .gt 163 31 31 161, .ite .gt 158 31 164 31, .bin .sub 105 19, .ite .gt 166 31 48 31, .bin .sub 48 167, .lit 0x4014000000000000 (5) 1, .bin .sub 19 169]
def B6 : List Node := [.ite .gt 170 31 31 168, .ite .gt 165 31 171 31, .una .neg 20, .ite .gt 173 31 48 31, .bin .sub 48 174, .bin .sub 20 93, .ite .gt 176 31 31 175, .ite .gt 172 31 177 31, .lit 0x3fdccccccccccccd (9) 20, .bin .sub 25 179, .bin .mul 23 37, .bin .add 11 181, .bin .sub 182 179, .ite .gt 183 31 48 31, .bin .sub 48 184, .ite .gt 180 31 31 185, .ite .gt 178 31 186 31, .lit 0x4010000000000000 (4) 1, .bin .mul 36 188, .bin .sub 189 60, .bin .sub 60 0, .bin .sub 36 191, .ite .gt 192 31 48 31, .bin .sub 48 193, .ite .gt 190 31 31 194]
def B7 : List Node := [.ite .gt 187 31 195 31, .bin .mul 38 188, .bin .sub 197 60, .bin .sub 60 1, .bin .sub 38 199, .ite .gt 200 31 48 31, .bin .sub 48 201, .ite .gt 198 31 31 202, .ite .gt 196 31 203 31, .bin .mul 56 188, .bin .sub 205 72, .bin .sub 72 2, .bin .sub 56 207, .ite .gt 208 31 48 31, .bin .sub 48 209, .ite .gt 206 31 31 210, .ite .gt 204 31 211 31, .una .abs 0, .una .abs 1, .bin .add 213 214, .una .abs 2, .bin .add 215 216, .una .abs 3, .bin .add 217 218, .una .abs 7]
def B8 : List Node := [.bin .add 219 220, .una .abs 8, .bin .add 221 222, .una .abs 9, .bin .add 223 224, .una .abs 10, .bin .add 225 226, .una .abs 11, .bin .add 227 228, .una .abs 12, .bin .add 229 230, .una .abs 13, .bin .add 231 232, .una .abs 14, .bin .add 233 234, .una .abs 15, .bin .add 235 236, .una .abs 16, .bin .add 237 238, .una .abs 17, .bin .add 239 240, .una .abs 18, .bin .add 241 242, .una .abs 19, .bin .add 243 244]
def B9 : List Node := [.una .abs 20, .bin .add 245 246, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 248 247, .ite .gt 249 31 48 31, .una .neg 7, .ite .gt 251 31 31 250, .ite .gt 7 31 31 252, .ite .gt 253 31 212 31, .ite .gt 254 31 37 0, .bin .add 1 38, .ite .gt 254 31 256 1, .bin .add 2 56, .ite .gt 254 31 258 2, .bin .sub 17 54, .ite .gt 260 31 3 48, .ite .gt 254 31 261 3, .ite .gt 254 31 25 4, .ite .gt 254 31 54 5, .ite .gt 254 31 55 6, .ite .gt 254 31 31 48, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3ea0c6f7a0b5ed8d (4722366482869645) 9444732965739290427392, .lit 0x3f0a36e2eb1c432d (7378697629483821) 147573952589676412928]
def B10 : List Node := [.lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984, .lit 0x3eef75104d551d69 (8854437155380585) 590295810358705651712, .lit 0x3efa36e2eb1c432d (7378697629483821) 295147905179352825856, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3feff7ced916872b (8998192055486251) 9007199254740992]
def T10 : List Node := B10
def T9 : List Node := B9 ++ T10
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
  input : ∀ k < 13, f (8 + k) = u k
  rows : Rows f T0 21
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 21 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 21 ∧ Rows f T1 46 := rows_append B0 T1 21 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 46 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 46 ∧ Rows f T2 71 := rows_append B1 T2 46 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 71 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 71 ∧ Rows f T3 96 := rows_append B2 T3 71 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 96 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 96 ∧ Rows f T4 121 := rows_append B3 T4 96 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 121 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 121 ∧ Rows f T5 146 := rows_append B4 T5 121 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 146 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 146 ∧ Rows f T6 171 := rows_append B5 T6 146 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 171 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 171 ∧ Rows f T7 196 := rows_append B6 T7 171 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 196 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 196 ∧ Rows f T8 221 := rows_append B7 T8 196 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 221 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 221 ∧ Rows f T9 246 := rows_append B8 T9 221 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 246 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 246 ∧ Rows f T10 271 := rows_append B9 T10 246 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 271 := (k9 E).2
theorem S0 (E : Eqs s u f) : f 21 = f 8 * f 9 ∧ f 22 = f 12 * f 21 ∧ f 23 = (f 22)⁻¹ ∧ f 24 = f 0 * f 23 ∧ f 25 = f 11 + f 24 ∧ f 26 = f 25 - f 11 ∧ f 27 = f 16 * f 26 ∧ f 28 = f 15 + f 27 ∧ f 29 = (((1999) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 30 = f 28 - f 29 ∧ f 31 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 32 = sel (f 31 < f 30) (f 29) (f 28) ∧ f 33 = f 8 * f 19 ∧ f 34 = f 18 * f 33 ∧ f 35 = f 20 * f 34 ∧ f 36 = f 32 * f 35 ∧ f 37 = f 0 + f 36 ∧ f 38 = f 35 - f 36 ∧ f 39 = f 9 * f 13 ∧ f 40 = f 19 * f 39 ∧ f 41 = f 10 * f 10 ∧ f 42 = (f 41)⁻¹ ∧ f 43 = f 40 * f 42 ∧ f 44 = f 14 * f 43 ∧ f 45 = √(f 25) ∧ True := (k0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 8 * f 9 := (S0 E).1
theorem r22 (E : Eqs s u f) : f 22 = f 12 * f 21 := (S0 E).2.1
theorem r23 (E : Eqs s u f) : f 23 = (f 22)⁻¹ := (S0 E).2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 0 * f 23 := (S0 E).2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 11 + f 24 := (S0 E).2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 - f 11 := (S0 E).2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 16 * f 26 := (S0 E).2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 15 + f 27 := (S0 E).2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((1999) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 28 - f 29 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 31 < f 30) (f 29) (f 28) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 8 * f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 18 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 20 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 32 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 0 + f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 35 - f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 9 * f 13 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 19 * f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 10 * f 10 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = (f 41)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 40 * f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 14 * f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = √(f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 46 = f 25 * f 45 ∧ f 47 = f 44 * f 46 ∧ f 48 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 49 = (((56) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = f 25 * f 25 ∧ f 51 = f 25 * f 50 ∧ f 52 = f 49 * f 51 ∧ f 53 = f 48 + f 52 ∧ f 54 = f 47 * f 53 ∧ f 55 = f 33 * f 54 ∧ f 56 = f 18 * f 55 ∧ f 57 = -f 0 ∧ f 58 = sel (f 31 < f 57) (f 48) (f 31) ∧ f 59 = f 48 - f 58 ∧ f 60 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 61 = f 0 - f 60 ∧ f 62 = sel (f 31 < f 61) (f 31) (f 59) ∧ f 63 = -f 1 ∧ f 64 = sel (f 31 < f 63) (f 48) (f 31) ∧ f 65 = f 48 - f 64 ∧ f 66 = f 1 - f 60 ∧ f 67 = sel (f 31 < f 66) (f 31) (f 65) ∧ f 68 = sel (f 31 < f 62) (f 67) (f 31) ∧ f 69 = -f 2 ∧ f 70 = sel (f 31 < f 69) (f 48) (f 31) ∧ True := (k1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 25 * f 45 := (S1 E).1
theorem r47 (E : Eqs s u f) : f 47 = f 44 * f 46 := (S1 E).2.1
theorem r48 (E : Eqs s u f) : f 48 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((56) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 25 * f 25 := (S1 E).2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 25 * f 50 := (S1 E).2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 49 * f 51 := (S1 E).2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 48 + f 52 := (S1 E).2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 47 * f 53 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 33 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 18 * f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 31 < f 57) (f 48) (f 31) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 48 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 0 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 31 < f 61) (f 31) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 31 < f 63) (f 48) (f 31) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 48 - f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 1 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 31 < f 66) (f 31) (f 65) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 31 < f 62) (f 67) (f 31) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 31 < f 69) (f 48) (f 31) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 71 = f 48 - f 70 ∧ f 72 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 73 = f 2 - f 72 ∧ f 74 = sel (f 31 < f 73) (f 31) (f 71) ∧ f 75 = sel (f 31 < f 68) (f 74) (f 31) ∧ f 76 = -f 3 ∧ f 77 = sel (f 31 < f 76) (f 48) (f 31) ∧ f 78 = f 48 - f 77 ∧ f 79 = f 3 - f 48 ∧ f 80 = sel (f 31 < f 79) (f 31) (f 78) ∧ f 81 = sel (f 31 < f 75) (f 80) (f 31) ∧ f 82 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 83 = f 82 - f 8 ∧ f 84 = sel (f 31 < f 83) (f 48) (f 31) ∧ f 85 = f 48 - f 84 ∧ f 86 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 87 = f 8 - f 86 ∧ f 88 = sel (f 31 < f 87) (f 31) (f 85) ∧ f 89 = sel (f 31 < f 81) (f 88) (f 31) ∧ f 90 = f 82 - f 9 ∧ f 91 = sel (f 31 < f 90) (f 48) (f 31) ∧ f 92 = f 48 - f 91 ∧ f 93 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 94 = f 9 - f 93 ∧ f 95 = sel (f 31 < f 94) (f 31) (f 92) ∧ True := (k2 E).1
theorem r71 (E : Eqs s u f) : f 71 = f 48 - f 70 := (S2 E).1
theorem r72 (E : Eqs s u f) : f 72 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.1
theorem r73 (E : Eqs s u f) : f 73 = f 2 - f 72 := (S2 E).2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 31 < f 73) (f 31) (f 71) := (S2 E).2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 31 < f 68) (f 74) (f 31) := (S2 E).2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = -f 3 := (S2 E).2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 31 < f 76) (f 48) (f 31) := (S2 E).2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 48 - f 77 := (S2 E).2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 3 - f 48 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 31 < f 79) (f 31) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 31 < f 75) (f 80) (f 31) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 82 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 31 < f 83) (f 48) (f 31) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 48 - f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 8 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 31 < f 87) (f 31) (f 85) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 31 < f 81) (f 88) (f 31) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 82 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 31 < f 90) (f 48) (f 31) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 48 - f 91 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 9 - f 93 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 31 < f 94) (f 31) (f 92) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 96 = sel (f 31 < f 89) (f 95) (f 31) ∧ f 97 = (((1) : ℤ) : ℝ) / ((2000000 : ℕ) : ℝ) ∧ f 98 = f 97 - f 10 ∧ f 99 = sel (f 31 < f 98) (f 48) (f 31) ∧ f 100 = f 48 - f 99 ∧ f 101 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 102 = f 10 - f 101 ∧ f 103 = sel (f 31 < f 102) (f 31) (f 100) ∧ f 104 = sel (f 31 < f 96) (f 103) (f 31) ∧ f 105 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 106 = f 105 - f 11 ∧ f 107 = sel (f 31 < f 106) (f 48) (f 31) ∧ f 108 = f 48 - f 107 ∧ f 109 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 110 = f 11 - f 109 ∧ f 111 = sel (f 31 < f 110) (f 31) (f 108) ∧ f 112 = sel (f 31 < f 104) (f 111) (f 31) ∧ f 113 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 114 = f 113 - f 12 ∧ f 115 = sel (f 31 < f 114) (f 48) (f 31) ∧ f 116 = f 48 - f 115 ∧ f 117 = (((3000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 118 = f 12 - f 117 ∧ f 119 = sel (f 31 < f 118) (f 31) (f 116) ∧ f 120 = sel (f 31 < f 112) (f 119) (f 31) ∧ True := (k3 E).1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 31 < f 89) (f 95) (f 31) := (S3 E).1
theorem r97 (E : Eqs s u f) : f 97 = (((1) : ℤ) : ℝ) / ((2000000 : ℕ) : ℝ) := (S3 E).2.1
theorem r98 (E : Eqs s u f) : f 98 = f 97 - f 10 := (S3 E).2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 31 < f 98) (f 48) (f 31) := (S3 E).2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 48 - f 99 := (S3 E).2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 10 - f 101 := (S3 E).2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 31 < f 102) (f 31) (f 100) := (S3 E).2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 31 < f 96) (f 103) (f 31) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 105 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 31 < f 106) (f 48) (f 31) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 48 - f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 11 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 31 < f 110) (f 31) (f 108) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 31 < f 104) (f 111) (f 31) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 113 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 31 < f 114) (f 48) (f 31) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 48 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = (((3000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 12 - f 117 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 31 < f 118) (f 31) (f 116) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 31 < f 112) (f 119) (f 31) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 121 = (((3) : ℤ) : ℝ) / ((200000 : ℕ) : ℝ) ∧ f 122 = f 121 - f 13 ∧ f 123 = sel (f 31 < f 122) (f 48) (f 31) ∧ f 124 = f 48 - f 123 ∧ f 125 = (((1) : ℤ) : ℝ) / ((40000 : ℕ) : ℝ) ∧ f 126 = f 13 - f 125 ∧ f 127 = sel (f 31 < f 126) (f 31) (f 124) ∧ f 128 = sel (f 31 < f 120) (f 127) (f 31) ∧ f 129 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 130 = f 129 - f 14 ∧ f 131 = sel (f 31 < f 130) (f 48) (f 31) ∧ f 132 = f 48 - f 131 ∧ f 133 = (((90) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 134 = f 14 - f 133 ∧ f 135 = sel (f 31 < f 134) (f 31) (f 132) ∧ f 136 = sel (f 31 < f 128) (f 135) (f 31) ∧ f 137 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 138 = f 137 - f 15 ∧ f 139 = sel (f 31 < f 138) (f 48) (f 31) ∧ f 140 = f 48 - f 139 ∧ f 141 = (((999) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 142 = f 15 - f 141 ∧ f 143 = sel (f 31 < f 142) (f 31) (f 140) ∧ f 144 = sel (f 31 < f 136) (f 143) (f 31) ∧ f 145 = -f 16 ∧ True := (k4 E).1
theorem r121 (E : Eqs s u f) : f 121 = (((3) : ℤ) : ℝ) / ((200000 : ℕ) : ℝ) := (S4 E).1
theorem r122 (E : Eqs s u f) : f 122 = f 121 - f 13 := (S4 E).2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 31 < f 122) (f 48) (f 31) := (S4 E).2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 48 - f 123 := (S4 E).2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((1) : ℤ) : ℝ) / ((40000 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 13 - f 125 := (S4 E).2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 31 < f 126) (f 31) (f 124) := (S4 E).2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 31 < f 120) (f 127) (f 31) := (S4 E).2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 129 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 31 < f 130) (f 48) (f 31) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 48 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((90) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 14 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 31 < f 134) (f 31) (f 132) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 31 < f 128) (f 135) (f 31) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 137 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 31 < f 138) (f 48) (f 31) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 48 - f 139 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = (((999) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 15 - f 141 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 31 < f 142) (f 31) (f 140) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 31 < f 136) (f 143) (f 31) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = -f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 146 = sel (f 31 < f 145) (f 48) (f 31) ∧ f 147 = f 48 - f 146 ∧ f 148 = f 16 - f 86 ∧ f 149 = sel (f 31 < f 148) (f 31) (f 147) ∧ f 150 = sel (f 31 < f 144) (f 149) (f 31) ∧ f 151 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 152 = f 151 - f 17 ∧ f 153 = sel (f 31 < f 152) (f 48) (f 31) ∧ f 154 = f 48 - f 153 ∧ f 155 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 156 = f 17 - f 155 ∧ f 157 = sel (f 31 < f 156) (f 31) (f 154) ∧ f 158 = sel (f 31 < f 150) (f 157) (f 31) ∧ f 159 = f 105 - f 18 ∧ f 160 = sel (f 31 < f 159) (f 48) (f 31) ∧ f 161 = f 48 - f 160 ∧ f 162 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 163 = f 18 - f 162 ∧ f 164 = sel (f 31 < f 163) (f 31) (f 161) ∧ f 165 = sel (f 31 < f 158) (f 164) (f 31) ∧ f 166 = f 105 - f 19 ∧ f 167 = sel (f 31 < f 166) (f 48) (f 31) ∧ f 168 = f 48 - f 167 ∧ f 169 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 170 = f 19 - f 169 ∧ True := (k5 E).1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 31 < f 145) (f 48) (f 31) := (S5 E).1
theorem r147 (E : Eqs s u f) : f 147 = f 48 - f 146 := (S5 E).2.1
theorem r148 (E : Eqs s u f) : f 148 = f 16 - f 86 := (S5 E).2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 31 < f 148) (f 31) (f 147) := (S5 E).2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 31 < f 144) (f 149) (f 31) := (S5 E).2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 151 - f 17 := (S5 E).2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 31 < f 152) (f 48) (f 31) := (S5 E).2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 48 - f 153 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 17 - f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 31 < f 156) (f 31) (f 154) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 31 < f 150) (f 157) (f 31) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 105 - f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 31 < f 159) (f 48) (f 31) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 48 - f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 18 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 31 < f 163) (f 31) (f 161) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 31 < f 158) (f 164) (f 31) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 105 - f 19 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 31 < f 166) (f 48) (f 31) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 48 - f 167 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 19 - f 169 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 171 = sel (f 31 < f 170) (f 31) (f 168) ∧ f 172 = sel (f 31 < f 165) (f 171) (f 31) ∧ f 173 = -f 20 ∧ f 174 = sel (f 31 < f 173) (f 48) (f 31) ∧ f 175 = f 48 - f 174 ∧ f 176 = f 20 - f 93 ∧ f 177 = sel (f 31 < f 176) (f 31) (f 175) ∧ f 178 = sel (f 31 < f 172) (f 177) (f 31) ∧ f 179 = (((9) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 180 = f 25 - f 179 ∧ f 181 = f 23 * f 37 ∧ f 182 = f 11 + f 181 ∧ f 183 = f 182 - f 179 ∧ f 184 = sel (f 31 < f 183) (f 48) (f 31) ∧ f 185 = f 48 - f 184 ∧ f 186 = sel (f 31 < f 180) (f 31) (f 185) ∧ f 187 = sel (f 31 < f 178) (f 186) (f 31) ∧ f 188 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 189 = f 36 * f 188 ∧ f 190 = f 189 - f 60 ∧ f 191 = f 60 - f 0 ∧ f 192 = f 36 - f 191 ∧ f 193 = sel (f 31 < f 192) (f 48) (f 31) ∧ f 194 = f 48 - f 193 ∧ f 195 = sel (f 31 < f 190) (f 31) (f 194) ∧ True := (k6 E).1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 31 < f 170) (f 31) (f 168) := (S6 E).1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 31 < f 165) (f 171) (f 31) := (S6 E).2.1
theorem r173 (E : Eqs s u f) : f 173 = -f 20 := (S6 E).2.2.1
theorem r174 (E : Eqs s u f) : f 174 = sel (f 31 < f 173) (f 48) (f 31) := (S6 E).2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 48 - f 174 := (S6 E).2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 20 - f 93 := (S6 E).2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 31 < f 176) (f 31) (f 175) := (S6 E).2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 31 < f 172) (f 177) (f 31) := (S6 E).2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = (((9) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 25 - f 179 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 23 * f 37 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 11 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 182 - f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 31 < f 183) (f 48) (f 31) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 48 - f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 31 < f 180) (f 31) (f 185) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 31 < f 178) (f 186) (f 31) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 36 * f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 189 - f 60 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 60 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 36 - f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 31 < f 192) (f 48) (f 31) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 48 - f 193 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 31 < f 190) (f 31) (f 194) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 196 = sel (f 31 < f 187) (f 195) (f 31) ∧ f 197 = f 38 * f 188 ∧ f 198 = f 197 - f 60 ∧ f 199 = f 60 - f 1 ∧ f 200 = f 38 - f 199 ∧ f 201 = sel (f 31 < f 200) (f 48) (f 31) ∧ f 202 = f 48 - f 201 ∧ f 203 = sel (f 31 < f 198) (f 31) (f 202) ∧ f 204 = sel (f 31 < f 196) (f 203) (f 31) ∧ f 205 = f 56 * f 188 ∧ f 206 = f 205 - f 72 ∧ f 207 = f 72 - f 2 ∧ f 208 = f 56 - f 207 ∧ f 209 = sel (f 31 < f 208) (f 48) (f 31) ∧ f 210 = f 48 - f 209 ∧ f 211 = sel (f 31 < f 206) (f 31) (f 210) ∧ f 212 = sel (f 31 < f 204) (f 211) (f 31) ∧ f 213 = |f 0| ∧ f 214 = |f 1| ∧ f 215 = f 213 + f 214 ∧ f 216 = |f 2| ∧ f 217 = f 215 + f 216 ∧ f 218 = |f 3| ∧ f 219 = f 217 + f 218 ∧ f 220 = |f 7| ∧ True := (k7 E).1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 31 < f 187) (f 195) (f 31) := (S7 E).1
theorem r197 (E : Eqs s u f) : f 197 = f 38 * f 188 := (S7 E).2.1
theorem r198 (E : Eqs s u f) : f 198 = f 197 - f 60 := (S7 E).2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 60 - f 1 := (S7 E).2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 38 - f 199 := (S7 E).2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 31 < f 200) (f 48) (f 31) := (S7 E).2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 48 - f 201 := (S7 E).2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 31 < f 198) (f 31) (f 202) := (S7 E).2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 31 < f 196) (f 203) (f 31) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 56 * f 188 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 205 - f 72 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 72 - f 2 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 56 - f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 31 < f 208) (f 48) (f 31) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 48 - f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 31 < f 206) (f 31) (f 210) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = sel (f 31 < f 204) (f 211) (f 31) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 213 + f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 215 + f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = f 217 + f 218 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 221 = f 219 + f 220 ∧ f 222 = |f 8| ∧ f 223 = f 221 + f 222 ∧ f 224 = |f 9| ∧ f 225 = f 223 + f 224 ∧ f 226 = |f 10| ∧ f 227 = f 225 + f 226 ∧ f 228 = |f 11| ∧ f 229 = f 227 + f 228 ∧ f 230 = |f 12| ∧ f 231 = f 229 + f 230 ∧ f 232 = |f 13| ∧ f 233 = f 231 + f 232 ∧ f 234 = |f 14| ∧ f 235 = f 233 + f 234 ∧ f 236 = |f 15| ∧ f 237 = f 235 + f 236 ∧ f 238 = |f 16| ∧ f 239 = f 237 + f 238 ∧ f 240 = |f 17| ∧ f 241 = f 239 + f 240 ∧ f 242 = |f 18| ∧ f 243 = f 241 + f 242 ∧ f 244 = |f 19| ∧ f 245 = f 243 + f 244 ∧ True := (k8 E).1
theorem r221 (E : Eqs s u f) : f 221 = f 219 + f 220 := (S8 E).1
theorem r222 (E : Eqs s u f) : f 222 = |f 8| := (S8 E).2.1
theorem r223 (E : Eqs s u f) : f 223 = f 221 + f 222 := (S8 E).2.2.1
theorem r224 (E : Eqs s u f) : f 224 = |f 9| := (S8 E).2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 223 + f 224 := (S8 E).2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 10| := (S8 E).2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 225 + f 226 := (S8 E).2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = |f 11| := (S8 E).2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 227 + f 228 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = |f 12| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 229 + f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = |f 13| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 231 + f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = |f 14| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 233 + f 234 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 235 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 237 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 239 + f 240 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = f 241 + f 242 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = |f 19| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = f 243 + f 244 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 246 = |f 20| ∧ f 247 = f 245 + f 246 ∧ f 248 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 249 = f 248 - f 247 ∧ f 250 = sel (f 31 < f 249) (f 48) (f 31) ∧ f 251 = -f 7 ∧ f 252 = sel (f 31 < f 251) (f 31) (f 250) ∧ f 253 = sel (f 31 < f 7) (f 31) (f 252) ∧ f 254 = sel (f 31 < f 253) (f 212) (f 31) ∧ f 255 = sel (f 31 < f 254) (f 37) (f 0) ∧ f 256 = f 1 + f 38 ∧ f 257 = sel (f 31 < f 254) (f 256) (f 1) ∧ f 258 = f 2 + f 56 ∧ f 259 = sel (f 31 < f 254) (f 258) (f 2) ∧ f 260 = f 17 - f 54 ∧ f 261 = sel (f 31 < f 260) (f 3) (f 48) ∧ f 262 = sel (f 31 < f 254) (f 261) (f 3) ∧ f 263 = sel (f 31 < f 254) (f 25) (f 4) ∧ f 264 = sel (f 31 < f 254) (f 54) (f 5) ∧ f 265 = sel (f 31 < f 254) (f 55) (f 6) ∧ f 266 = sel (f 31 < f 254) (f 31) (f 48) ∧ f 267 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 268 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 269 = (((4722366482869645) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) ∧ f 270 = (((7378697629483821) : ℤ) : ℝ) / ((147573952589676412928 : ℕ) : ℝ) ∧ True := (k9 E).1
theorem r246 (E : Eqs s u f) : f 246 = |f 20| := (S9 E).1
theorem r247 (E : Eqs s u f) : f 247 = f 245 + f 246 := (S9 E).2.1
theorem r248 (E : Eqs s u f) : f 248 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).2.2.1
theorem r249 (E : Eqs s u f) : f 249 = f 248 - f 247 := (S9 E).2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = sel (f 31 < f 249) (f 48) (f 31) := (S9 E).2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = -f 7 := (S9 E).2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 31 < f 251) (f 31) (f 250) := (S9 E).2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = sel (f 31 < f 7) (f 31) (f 252) := (S9 E).2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = sel (f 31 < f 253) (f 212) (f 31) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = sel (f 31 < f 254) (f 37) (f 0) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = f 1 + f 38 := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = sel (f 31 < f 254) (f 256) (f 1) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = f 2 + f 56 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = sel (f 31 < f 254) (f 258) (f 2) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = f 17 - f 54 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = sel (f 31 < f 260) (f 3) (f 48) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = sel (f 31 < f 254) (f 261) (f 3) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = sel (f 31 < f 254) (f 25) (f 4) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = sel (f 31 < f 254) (f 54) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = sel (f 31 < f 254) (f 55) (f 6) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = sel (f 31 < f 254) (f 31) (f 48) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = (((4722366482869645) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r270 (E : Eqs s u f) : f 270 = (((7378697629483821) : ℤ) : ℝ) / ((147573952589676412928 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 271 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 272 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 273 = (((8854437155380585) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 274 = (((7378697629483821) : ℤ) : ℝ) / ((295147905179352825856 : ℕ) : ℝ) ∧ f 275 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 276 = (((8998192055486251) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ True := a10 E
theorem r271 (E : Eqs s u f) : f 271 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).1
theorem r272 (E : Eqs s u f) : f 272 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.1
theorem r273 (E : Eqs s u f) : f 273 = (((8854437155380585) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S10 E).2.2.1
theorem r274 (E : Eqs s u f) : f 274 = (((7378697629483821) : ℤ) : ℝ) / ((295147905179352825856 : ℕ) : ℝ) := (S10 E).2.2.2.1
theorem r275 (E : Eqs s u f) : f 275 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S10 E).2.2.2.2.1
theorem r276 (E : Eqs s u f) : f 276 = (((8998192055486251) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.1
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
theorem l18 (E : Eqs s u f) : f 18 = (u 10) := E.input 10 (by decide)
theorem l19 (E : Eqs s u f) : f 19 = (u 11) := E.input 11 (by decide)
theorem l20 (E : Eqs s u f) : f 20 = (u 12) := E.input 12 (by decide)
theorem n29 (E : Eqs s u f) : f 29 = (1999/2000:ℝ) := lit_of (r29 E) (by norm_num)
theorem n31 (E : Eqs s u f) : f 31 = (0:ℝ) := lit_of (r31 E) (by norm_num)
theorem n48 (E : Eqs s u f) : f 48 = (1:ℝ) := lit_of (r48 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (56:ℝ) := lit_of (r49 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (1/2:ℝ) := lit_of (r60 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (10000000:ℝ) := lit_of (r72 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1/2000:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (2:ℝ) := lit_of (r86 E) (by norm_num)
theorem n93 (E : Eqs s u f) : f 93 = (1/20:ℝ) := lit_of (r93 E) (by norm_num)
theorem n97 (E : Eqs s u f) : f 97 = (1/2000000:ℝ) := lit_of (r97 E) (by norm_num)
theorem n101 (E : Eqs s u f) : f 101 = (1/20000:ℝ) := lit_of (r101 E) (by norm_num)
theorem n105 (E : Eqs s u f) : f 105 = (1/100:ℝ) := lit_of (r105 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (3/10:ℝ) := lit_of (r109 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (500:ℝ) := lit_of (r113 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (3000:ℝ) := lit_of (r117 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (3/200000:ℝ) := lit_of (r121 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (1/40000:ℝ) := lit_of (r125 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (40:ℝ) := lit_of (r129 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (90:ℝ) := lit_of (r133 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (1/10:ℝ) := lit_of (r137 E) (by norm_num)
theorem n141 (E : Eqs s u f) : f 141 = (999/1000:ℝ) := lit_of (r141 E) (by norm_num)
theorem n151 (E : Eqs s u f) : f 151 = (200:ℝ) := lit_of (r151 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (5000:ℝ) := lit_of (r155 E) (by norm_num)
theorem n162 (E : Eqs s u f) : f 162 = (60:ℝ) := lit_of (r162 E) (by norm_num)
theorem n169 (E : Eqs s u f) : f 169 = (5:ℝ) := lit_of (r169 E) (by norm_num)
theorem n179 (E : Eqs s u f) : f 179 = (9/20:ℝ) := lit_of (r179 E) (by norm_num)
theorem n188 (E : Eqs s u f) : f 188 = (4:ℝ) := lit_of (r188 E) (by norm_num)
theorem n248 (E : Eqs s u f) : f 248 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r248 E) (by norm_num)
theorem n267 (E : Eqs s u f) : f 267 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r267 E) (by norm_num)
theorem n268 (E : Eqs s u f) : f 268 = (3602879701896397/72057594037927936:ℝ) := lit_of (r268 E) (by norm_num)
theorem n269 (E : Eqs s u f) : f 269 = (4722366482869645/9444732965739290427392:ℝ) := lit_of (r269 E) (by norm_num)
theorem n270 (E : Eqs s u f) : f 270 = (7378697629483821/147573952589676412928:ℝ) := lit_of (r270 E) (by norm_num)
theorem n271 (E : Eqs s u f) : f 271 = (5764607523034235/576460752303423488:ℝ) := lit_of (r271 E) (by norm_num)
theorem n272 (E : Eqs s u f) : f 272 = (5404319552844595/18014398509481984:ℝ) := lit_of (r272 E) (by norm_num)
theorem n273 (E : Eqs s u f) : f 273 = (8854437155380585/590295810358705651712:ℝ) := lit_of (r273 E) (by norm_num)
theorem n274 (E : Eqs s u f) : f 274 = (7378697629483821/295147905179352825856:ℝ) := lit_of (r274 E) (by norm_num)
theorem n275 (E : Eqs s u f) : f 275 = (3602879701896397/36028797018963968:ℝ) := lit_of (r275 E) (by norm_num)
theorem n276 (E : Eqs s u f) : f 276 = (8998192055486251/9007199254740992:ℝ) := lit_of (r276 E) (by norm_num)
def P58 (f : ℕ → ℝ) : Prop := (f 31 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n48 E) (n31 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n48 E) (b58 E)
def P62 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 61) ∧ P59 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and_not (r62 E) Iff.rfl (n31 E) (b59 E)
def P64 (f : ℕ → ℝ) : Prop := (f 31 < f 63)
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_if (r64 E) (n48 E) (n31 E) Iff.rfl
def P65 (f : ℕ → ℝ) : Prop := ¬P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_not (r65 E) (n48 E) (b64 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 66) ∧ P65 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n31 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := P62 f ∧ P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and (r68 E) ((gt_zero (n31 E) rfl).trans (says_pos (b62 E))) (b67 E) (n31 E)
def P70 (f : ℕ → ℝ) : Prop := (f 31 < f 69)
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_if (r70 E) (n48 E) (n31 E) Iff.rfl
def P71 (f : ℕ → ℝ) : Prop := ¬P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_not (r71 E) (n48 E) (b70 E)
def P74 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 73) ∧ P71 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and_not (r74 E) Iff.rfl (n31 E) (b71 E)
def P75 (f : ℕ → ℝ) : Prop := P68 f ∧ P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and (r75 E) ((gt_zero (n31 E) rfl).trans (says_pos (b68 E))) (b74 E) (n31 E)
def P77 (f : ℕ → ℝ) : Prop := (f 31 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n48 E) (n31 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n48 E) (b77 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 79) ∧ P78 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n31 E) (b78 E)
def P81 (f : ℕ → ℝ) : Prop := P75 f ∧ P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and (r81 E) ((gt_zero (n31 E) rfl).trans (says_pos (b75 E))) (b80 E) (n31 E)
def P84 (f : ℕ → ℝ) : Prop := (f 31 < f 83)
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_if (r84 E) (n48 E) (n31 E) Iff.rfl
def P85 (f : ℕ → ℝ) : Prop := ¬P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_not (r85 E) (n48 E) (b84 E)
def P88 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 87) ∧ P85 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and_not (r88 E) Iff.rfl (n31 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := P81 f ∧ P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and (r89 E) ((gt_zero (n31 E) rfl).trans (says_pos (b81 E))) (b88 E) (n31 E)
def P91 (f : ℕ → ℝ) : Prop := (f 31 < f 90)
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_if (r91 E) (n48 E) (n31 E) Iff.rfl
def P92 (f : ℕ → ℝ) : Prop := ¬P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_not (r92 E) (n48 E) (b91 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 94) ∧ P92 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n31 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := P89 f ∧ P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and (r96 E) ((gt_zero (n31 E) rfl).trans (says_pos (b89 E))) (b95 E) (n31 E)
def P99 (f : ℕ → ℝ) : Prop := (f 31 < f 98)
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_if (r99 E) (n48 E) (n31 E) Iff.rfl
def P100 (f : ℕ → ℝ) : Prop := ¬P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_not (r100 E) (n48 E) (b99 E)
def P103 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 102) ∧ P100 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and_not (r103 E) Iff.rfl (n31 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := P96 f ∧ P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and (r104 E) ((gt_zero (n31 E) rfl).trans (says_pos (b96 E))) (b103 E) (n31 E)
def P107 (f : ℕ → ℝ) : Prop := (f 31 < f 106)
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_if (r107 E) (n48 E) (n31 E) Iff.rfl
def P108 (f : ℕ → ℝ) : Prop := ¬P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_not (r108 E) (n48 E) (b107 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 110) ∧ P108 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n31 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := P104 f ∧ P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and (r112 E) ((gt_zero (n31 E) rfl).trans (says_pos (b104 E))) (b111 E) (n31 E)
def P115 (f : ℕ → ℝ) : Prop := (f 31 < f 114)
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_if (r115 E) (n48 E) (n31 E) Iff.rfl
def P116 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_not (r116 E) (n48 E) (b115 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 118) ∧ P116 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n31 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := P112 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n31 E) rfl).trans (says_pos (b112 E))) (b119 E) (n31 E)
def P123 (f : ℕ → ℝ) : Prop := (f 31 < f 122)
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_if (r123 E) (n48 E) (n31 E) Iff.rfl
def P124 (f : ℕ → ℝ) : Prop := ¬P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_not (r124 E) (n48 E) (b123 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 126) ∧ P124 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n31 E) (b124 E)
def P128 (f : ℕ → ℝ) : Prop := P120 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n31 E) rfl).trans (says_pos (b120 E))) (b127 E) (n31 E)
def P131 (f : ℕ → ℝ) : Prop := (f 31 < f 130)
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_if (r131 E) (n48 E) (n31 E) Iff.rfl
def P132 (f : ℕ → ℝ) : Prop := ¬P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_not (r132 E) (n48 E) (b131 E)
def P135 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 134) ∧ P132 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n31 E) (b132 E)
def P136 (f : ℕ → ℝ) : Prop := P128 f ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and (r136 E) ((gt_zero (n31 E) rfl).trans (says_pos (b128 E))) (b135 E) (n31 E)
def P139 (f : ℕ → ℝ) : Prop := (f 31 < f 138)
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_if (r139 E) (n48 E) (n31 E) Iff.rfl
def P140 (f : ℕ → ℝ) : Prop := ¬P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_not (r140 E) (n48 E) (b139 E)
def P143 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 142) ∧ P140 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and_not (r143 E) Iff.rfl (n31 E) (b140 E)
def P144 (f : ℕ → ℝ) : Prop := P136 f ∧ P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and (r144 E) ((gt_zero (n31 E) rfl).trans (says_pos (b136 E))) (b143 E) (n31 E)
def P146 (f : ℕ → ℝ) : Prop := (f 31 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n48 E) (n31 E) Iff.rfl
def P147 (f : ℕ → ℝ) : Prop := ¬P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_not (r147 E) (n48 E) (b146 E)
def P149 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 148) ∧ P147 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and_not (r149 E) Iff.rfl (n31 E) (b147 E)
def P150 (f : ℕ → ℝ) : Prop := P144 f ∧ P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n31 E) rfl).trans (says_pos (b144 E))) (b149 E) (n31 E)
def P153 (f : ℕ → ℝ) : Prop := (f 31 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n48 E) (n31 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n48 E) (b153 E)
def P157 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 156) ∧ P154 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and_not (r157 E) Iff.rfl (n31 E) (b154 E)
def P158 (f : ℕ → ℝ) : Prop := P150 f ∧ P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and (r158 E) ((gt_zero (n31 E) rfl).trans (says_pos (b150 E))) (b157 E) (n31 E)
def P160 (f : ℕ → ℝ) : Prop := (f 31 < f 159)
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_if (r160 E) (n48 E) (n31 E) Iff.rfl
def P161 (f : ℕ → ℝ) : Prop := ¬P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_not (r161 E) (n48 E) (b160 E)
def P164 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 163) ∧ P161 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and_not (r164 E) Iff.rfl (n31 E) (b161 E)
def P165 (f : ℕ → ℝ) : Prop := P158 f ∧ P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_and (r165 E) ((gt_zero (n31 E) rfl).trans (says_pos (b158 E))) (b164 E) (n31 E)
def P167 (f : ℕ → ℝ) : Prop := (f 31 < f 166)
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_if (r167 E) (n48 E) (n31 E) Iff.rfl
def P168 (f : ℕ → ℝ) : Prop := ¬P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_not (r168 E) (n48 E) (b167 E)
def P171 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 170) ∧ P168 f
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_and_not (r171 E) Iff.rfl (n31 E) (b168 E)
def P172 (f : ℕ → ℝ) : Prop := P165 f ∧ P171 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_and (r172 E) ((gt_zero (n31 E) rfl).trans (says_pos (b165 E))) (b171 E) (n31 E)
def P174 (f : ℕ → ℝ) : Prop := (f 31 < f 173)
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_if (r174 E) (n48 E) (n31 E) Iff.rfl
def P175 (f : ℕ → ℝ) : Prop := ¬P174 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_not (r175 E) (n48 E) (b174 E)
def P177 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 176) ∧ P175 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_and_not (r177 E) Iff.rfl (n31 E) (b175 E)
def P178 (f : ℕ → ℝ) : Prop := P172 f ∧ P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_and (r178 E) ((gt_zero (n31 E) rfl).trans (says_pos (b172 E))) (b177 E) (n31 E)
def P184 (f : ℕ → ℝ) : Prop := (f 31 < f 183)
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_if (r184 E) (n48 E) (n31 E) Iff.rfl
def P185 (f : ℕ → ℝ) : Prop := ¬P184 f
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_not (r185 E) (n48 E) (b184 E)
def P186 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 180) ∧ P185 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_and_not (r186 E) Iff.rfl (n31 E) (b185 E)
def P187 (f : ℕ → ℝ) : Prop := P178 f ∧ P186 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_and (r187 E) ((gt_zero (n31 E) rfl).trans (says_pos (b178 E))) (b186 E) (n31 E)
def P193 (f : ℕ → ℝ) : Prop := (f 31 < f 192)
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_if (r193 E) (n48 E) (n31 E) Iff.rfl
def P194 (f : ℕ → ℝ) : Prop := ¬P193 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_not (r194 E) (n48 E) (b193 E)
def P195 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 190) ∧ P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and_not (r195 E) Iff.rfl (n31 E) (b194 E)
def P196 (f : ℕ → ℝ) : Prop := P187 f ∧ P195 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and (r196 E) ((gt_zero (n31 E) rfl).trans (says_pos (b187 E))) (b195 E) (n31 E)
def P201 (f : ℕ → ℝ) : Prop := (f 31 < f 200)
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_if (r201 E) (n48 E) (n31 E) Iff.rfl
def P202 (f : ℕ → ℝ) : Prop := ¬P201 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_not (r202 E) (n48 E) (b201 E)
def P203 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 198) ∧ P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_and_not (r203 E) Iff.rfl (n31 E) (b202 E)
def P204 (f : ℕ → ℝ) : Prop := P196 f ∧ P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and (r204 E) ((gt_zero (n31 E) rfl).trans (says_pos (b196 E))) (b203 E) (n31 E)
def P209 (f : ℕ → ℝ) : Prop := (f 31 < f 208)
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_if (r209 E) (n48 E) (n31 E) Iff.rfl
def P210 (f : ℕ → ℝ) : Prop := ¬P209 f
theorem b210 (E : Eqs s u f) : Says (f 210) (P210 f) := says_not (r210 E) (n48 E) (b209 E)
def P211 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 206) ∧ P210 f
theorem b211 (E : Eqs s u f) : Says (f 211) (P211 f) := says_and_not (r211 E) Iff.rfl (n31 E) (b210 E)
def P212 (f : ℕ → ℝ) : Prop := P204 f ∧ P211 f
theorem b212 (E : Eqs s u f) : Says (f 212) (P212 f) := says_and (r212 E) ((gt_zero (n31 E) rfl).trans (says_pos (b204 E))) (b211 E) (n31 E)
def P250 (f : ℕ → ℝ) : Prop := (f 31 < f 249)
theorem b250 (E : Eqs s u f) : Says (f 250) (P250 f) := says_if (r250 E) (n48 E) (n31 E) Iff.rfl
def P252 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 251) ∧ P250 f
theorem b252 (E : Eqs s u f) : Says (f 252) (P252 f) := says_and_not (r252 E) Iff.rfl (n31 E) (b250 E)
def P253 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 7) ∧ P252 f
theorem b253 (E : Eqs s u f) : Says (f 253) (P253 f) := says_and_not (r253 E) Iff.rfl (n31 E) (b252 E)
def P254 (f : ℕ → ℝ) : Prop := P253 f ∧ P212 f
theorem b254 (E : Eqs s u f) : Says (f 254) (P254 f) := says_and (r254 E) ((gt_zero (n31 E) rfl).trans (says_pos (b253 E))) (b212 E) (n31 E)
def P266 (f : ℕ → ℝ) : Prop := ¬P254 f
theorem b266 (E : Eqs s u f) : Says (f 266) (P266 f) := says_unless (r266 E) (n31 E) (n48 E) ((gt_zero (n31 E) rfl).trans (says_pos (b254 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 31 < f 57) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r57 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 31 < f 61) ↔ ((s 0) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r61 E) (l0 E) (n60 E))))
theorem g2 (E : Eqs s u f) : ¬(f 31 < f 63) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r63 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 31 < f 66) ↔ ((s 1) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r66 E) (l1 E) (n60 E))))
theorem g4 (E : Eqs s u f) : ¬(f 31 < f 69) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r69 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 31 < f 73) ↔ ((s 2) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r73 E) (l2 E) (n72 E))))
theorem g6 (E : Eqs s u f) : ¬(f 31 < f 76) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r76 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 31 < f 79) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r79 E) (l3 E) (n48 E))))
theorem g8 (E : Eqs s u f) : ¬(f 31 < f 83) ↔ ((1/2000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r83 E) (n82 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 31 < f 87) ↔ ((u 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r87 E) (l8 E) (n86 E))))
theorem g10 (E : Eqs s u f) : ¬(f 31 < f 90) ↔ ((1/2000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r90 E) (n82 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 31 < f 94) ↔ ((u 1) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r94 E) (l9 E) (n93 E))))
theorem g12 (E : Eqs s u f) : ¬(f 31 < f 98) ↔ ((1/2000000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r98 E) (n97 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 31 < f 102) ↔ ((u 2) ≤ (1/20000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r102 E) (l10 E) (n101 E))))
theorem g14 (E : Eqs s u f) : ¬(f 31 < f 106) ↔ ((1/100:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r106 E) (n105 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 31 < f 110) ↔ ((u 3) ≤ (3/10:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r110 E) (l11 E) (n109 E))))
theorem g16 (E : Eqs s u f) : ¬(f 31 < f 114) ↔ ((500:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r114 E) (n113 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 31 < f 118) ↔ ((u 4) ≤ (3000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r118 E) (l12 E) (n117 E))))
theorem g18 (E : Eqs s u f) : ¬(f 31 < f 122) ↔ ((3/200000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r122 E) (n121 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 31 < f 126) ↔ ((u 5) ≤ (1/40000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r126 E) (l13 E) (n125 E))))
theorem g20 (E : Eqs s u f) : ¬(f 31 < f 130) ↔ ((40:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r130 E) (n129 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 31 < f 134) ↔ ((u 6) ≤ (90:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r134 E) (l14 E) (n133 E))))
theorem g22 (E : Eqs s u f) : ¬(f 31 < f 138) ↔ ((1/10:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r138 E) (n137 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 31 < f 142) ↔ ((u 7) ≤ (999/1000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r142 E) (l15 E) (n141 E))))
theorem g24 (E : Eqs s u f) : ¬(f 31 < f 145) ↔ ((0:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r145 E) (l16 E)).trans (e0 (u 8)))))
theorem g25 (E : Eqs s u f) : ¬(f 31 < f 148) ↔ ((u 8) ≤ (2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r148 E) (l16 E) (n86 E))))
theorem g26 (E : Eqs s u f) : ¬(f 31 < f 152) ↔ ((200:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r152 E) (n151 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 31 < f 156) ↔ ((u 9) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r156 E) (l17 E) (n155 E))))
theorem g28 (E : Eqs s u f) : ¬(f 31 < f 159) ↔ ((1/100:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r159 E) (n105 E) (l18 E))))
theorem g29 (E : Eqs s u f) : ¬(f 31 < f 163) ↔ ((u 10) ≤ (60:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r163 E) (l18 E) (n162 E))))
theorem g30 (E : Eqs s u f) : ¬(f 31 < f 166) ↔ ((1/100:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r166 E) (n105 E) (l19 E))))
theorem g31 (E : Eqs s u f) : ¬(f 31 < f 170) ↔ ((u 11) ≤ (5:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r170 E) (l19 E) (n169 E))))
theorem g32 (E : Eqs s u f) : ¬(f 31 < f 173) ↔ ((0:ℝ) ≤ (u 12)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r173 E) (l20 E)).trans (e0 (u 12)))))
theorem g33 (E : Eqs s u f) : ¬(f 31 < f 176) ↔ ((u 12) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r176 E) (l20 E) (n93 E))))
theorem g34 (E : Eqs s u f) : ¬(f 31 < f 251) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r251 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 31 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem t21 (E : Eqs s u f) : f 21 = (c0 s u) := (mul_of (r21 E) (l8 E) (l9 E))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := (((u 4) * (c0 s u))⁻¹)
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (rcp_of (r23 E) (mul_of (r22 E) (l12 E) (t21 E)))
theorem e2 (x0 x1 x2 x3 : ℝ) : (x0 + (x1 * ((x2 * x3)⁻¹))) = (x0 + (x1 / (x2 * x3))) := by field_identity
theorem t25 (E : Eqs s u f) : f 25 = (c1 s u) := ((add_of (r25 E) (l11 E) (mul_of (r24 E) (l0 E) (t23 E))).trans (e2 (u 3) (s 0) (u 4) (c0 s u)))
theorem g36 (E : Eqs s u f) : ¬(f 31 < f 180) ↔ ((c1 s u) ≤ (9/20:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r180 E) (t25 E) (n179 E))))
noncomputable def p28 (s u : ℕ → ℝ) : ℝ := ((u 7) + ((u 8) * ((c1 s u) - (u 3))))
theorem t28 (E : Eqs s u f) : f 28 = (p28 s u) := (add_of (r28 E) (l15 E) (mul_of (r27 E) (l16 E) (sub_of (r26 E) (t25 E) (l11 E))))
theorem t32 (E : Eqs s u f) : f 32 = (c2 s u) := ((min_sel (r32 E) (n31 E) (sub_of (r30 E) (t28 E) (n29 E)) (n29 E) (t28 E)))
theorem t33 (E : Eqs s u f) : f 33 = (c3 s u) := (mul_of (r33 E) (l8 E) (l19 E))
theorem e3 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x1 * x2) * x0) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c4 s u) := ((mul_of (r35 E) (l20 E) (mul_of (r34 E) (l18 E) (t33 E))).trans (e3 (u 12) (u 10) (c3 s u)))
theorem t36 (E : Eqs s u f) : f 36 = (c5 s u) := (mul_of (r36 E) (t32 E) (t35 E))
theorem t37 (E : Eqs s u f) : f 37 = (c7 s u) := (add_of (r37 E) (l0 E) (t36 E))
theorem e4 (x0 x1 x2 x3 : ℝ) : (x0 + (((x1 * x2)⁻¹) * x3)) = (x0 + (x3 / (x1 * x2))) := by field_identity
theorem t182 (E : Eqs s u f) : f 182 = (c9 s u) := ((add_of (r182 E) (l11 E) (mul_of (r181 E) (t23 E) (t37 E))).trans (e4 (u 3) (u 4) (c0 s u) (c7 s u)))
theorem g37 (E : Eqs s u f) : ¬(f 31 < f 183) ↔ ((c9 s u) ≤ (9/20:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r183 E) (t182 E) (n179 E))))
theorem e5 (x0 : ℝ) : ((x0 * (4:ℝ)) - (1/2:ℝ)) = (((4:ℝ) * x0) - (1/2:ℝ)) := by field_identity
theorem g38 (E : Eqs s u f) : ¬(f 31 < f 190) ↔ (((4:ℝ) * (c5 s u)) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((sub_of (r190 E) (mul_of (r189 E) (t36 E) (n188 E)) (n60 E)).trans (e5 (c5 s u)))))
theorem g39 (E : Eqs s u f) : ¬(f 31 < f 192) ↔ ((c5 s u) ≤ ((1/2:ℝ) - (s 0))) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r192 E) (t36 E) (sub_of (r191 E) (n60 E) (l0 E)))))
theorem t38 (E : Eqs s u f) : f 38 = (c6 s u) := (sub_of (r38 E) (t35 E) (t36 E))
theorem g40 (E : Eqs s u f) : ¬(f 31 < f 198) ↔ (((4:ℝ) * (c6 s u)) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((sub_of (r198 E) (mul_of (r197 E) (t38 E) (n188 E)) (n60 E)).trans (e5 (c6 s u)))))
theorem g41 (E : Eqs s u f) : ¬(f 31 < f 200) ↔ ((c6 s u) ≤ ((1/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r200 E) (t38 E) (sub_of (r199 E) (n60 E) (l1 E)))))
theorem t45 (E : Eqs s u f) : f 45 = (Real.sqrt (c1 s u)) := (sqrt_of (r45 E) (t25 E))
theorem t46 (E : Eqs s u f) : f 46 = (c10 s u) := (mul_of (r46 E) (t25 E) (t45 E))
theorem e6 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : (((x0 * ((x1 * (x2 * x3)) * ((x4 * x4)⁻¹))) * x5) * ((1:ℝ) + ((56:ℝ) * (x6 * (x6 * x6))))) = ((((((x3 * x2) * x1) / (x4 ^ 2)) * x0) * x5) * ((1:ℝ) + ((56:ℝ) * (x6 ^ 3)))) := by field_identity
theorem t54 (E : Eqs s u f) : f 54 = (c11 s u) := ((mul_of (r54 E) (mul_of (r47 E) (mul_of (r44 E) (l14 E) (mul_of (r43 E) (mul_of (r40 E) (l19 E) (mul_of (r39 E) (l9 E) (l13 E))) (rcp_of (r42 E) (mul_of (r41 E) (l10 E) (l10 E))))) (t46 E)) (add_of (r53 E) (n48 E) (mul_of (r52 E) (n49 E) (mul_of (r51 E) (t25 E) (mul_of (r50 E) (t25 E) (t25 E)))))).trans (e6 (u 6) (u 11) (u 1) (u 5) (u 2) (c10 s u) (c1 s u)))
theorem e7 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t55 (E : Eqs s u f) : f 55 = (c12 s u) := ((mul_of (r55 E) (t33 E) (t54 E)).trans (e7 (c3 s u) (c11 s u)))
theorem t56 (E : Eqs s u f) : f 56 = (c13 s u) := (mul_of (r56 E) (l18 E) (t55 E))
theorem e8 (x0 : ℝ) : ((x0 * (4:ℝ)) - (10000000:ℝ)) = (((4:ℝ) * x0) - (10000000:ℝ)) := by field_identity
theorem g42 (E : Eqs s u f) : ¬(f 31 < f 206) ↔ (((4:ℝ) * (c13 s u)) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((sub_of (r206 E) (mul_of (r205 E) (t56 E) (n188 E)) (n72 E)).trans (e8 (c13 s u)))))
theorem g43 (E : Eqs s u f) : ¬(f 31 < f 208) ↔ ((c13 s u) ≤ ((10000000:ℝ) - (s 2))) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r208 E) (t56 E) (sub_of (r207 E) (n72 E) (l2 E)))))
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (1/2:ℝ) := abs_le_of (r213 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (1/2:ℝ) := abs_le_of (r214 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (1:ℝ) := add_bound (r215 E) (m213 E h) (m214 E h) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (10000000:ℝ) := abs_le_of (r216 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (10000001:ℝ) := add_bound (r217 E) (m215 E h) (m216 E h) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (1:ℝ) := abs_le_of (r218 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (10000002:ℝ) := add_bound (r219 E) (m217 E h) (m218 E h) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (0:ℝ) := abs_le_of (r220 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (10000002:ℝ) := add_bound (r221 E) (m219 E h) (m220 E h) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (2:ℝ) := abs_le_of (r222 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (10000004:ℝ) := add_bound (r223 E) (m221 E h) (m222 E h) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (1/20:ℝ) := abs_le_of (r224 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (200000081/20:ℝ) := add_bound (r225 E) (m223 E h) (m224 E h) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (1/20000:ℝ) := abs_le_of (r226 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (200000081001/20000:ℝ) := add_bound (r227 E) (m225 E h) (m226 E h) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (3/10:ℝ) := abs_le_of (r228 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (200000087001/20000:ℝ) := add_bound (r229 E) (m227 E h) (m228 E h) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (3000:ℝ) := abs_le_of (r230 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (200060087001/20000:ℝ) := add_bound (r231 E) (m229 E h) (m230 E h) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (1/40000:ℝ) := abs_le_of (r232 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (400120174003/40000:ℝ) := add_bound (r233 E) (m231 E h) (m232 E h) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (90:ℝ) := abs_le_of (r234 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (400123774003/40000:ℝ) := add_bound (r235 E) (m233 E h) (m234 E h) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (999/1000:ℝ) := abs_le_of (r236 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (400123813963/40000:ℝ) := add_bound (r237 E) (m235 E h) (m236 E h) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (2:ℝ) := abs_le_of (r238 E) (l16 E) h.1.2.2.2.1.1 h.1.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (400123893963/40000:ℝ) := add_bound (r239 E) (m237 E h) (m238 E h) (by norm_num)
theorem m240 (E : Eqs s u f) (h : Valid s u) : f 240 ≤ (5000:ℝ) := abs_le_of (r240 E) (l17 E) h.1.2.2.2.1.2.2.1 h.1.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m241 (E : Eqs s u f) (h : Valid s u) : f 241 ≤ (400323893963/40000:ℝ) := add_bound (r241 E) (m239 E h) (m240 E h) (by norm_num)
theorem m242 (E : Eqs s u f) (h : Valid s u) : f 242 ≤ (60:ℝ) := abs_le_of (r242 E) (l18 E) h.1.2.2.2.1.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m243 (E : Eqs s u f) (h : Valid s u) : f 243 ≤ (400326293963/40000:ℝ) := add_bound (r243 E) (m241 E h) (m242 E h) (by norm_num)
theorem m244 (E : Eqs s u f) (h : Valid s u) : f 244 ≤ (5:ℝ) := abs_le_of (r244 E) (l19 E) h.1.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m245 (E : Eqs s u f) (h : Valid s u) : f 245 ≤ (400326493963/40000:ℝ) := add_bound (r245 E) (m243 E h) (m244 E h) (by norm_num)
theorem m246 (E : Eqs s u f) (h : Valid s u) : f 246 ≤ (1/20:ℝ) := abs_le_of (r246 E) (l20 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m247 (E : Eqs s u f) (h : Valid s u) : f 247 ≤ (400326495963/40000:ℝ) := add_bound (r247 E) (m245 E h) (m246 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P254 f) : Valid s u := by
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
  have q44 := q42.1
  have q45 := q42.2
  have q46 := q44.1
  have q47 := q44.2
  have q48 := q45.1
  have q49 := q45.2
  have q50 := q43.1
  have q51 := q43.2
  have q52 := q41.1
  have q53 := q41.2
  have q54 := q39.1
  have q55 := q39.2
  have q56 := q37.1
  have q57 := q37.2
  have q58 := q35.1
  have q59 := q35.2
  have q60 := q33.1
  have q61 := q33.2
  have q62 := q31.1
  have q63 := q31.2
  have q64 := q29.1
  have q65 := q29.2
  have q66 := q27.1
  have q67 := q27.2
  have q68 := q25.1
  have q69 := q25.2
  have q70 := q23.1
  have q71 := q23.2
  have q72 := q21.1
  have q73 := q21.2
  have q74 := q19.1
  have q75 := q19.2
  have q76 := q17.1
  have q77 := q17.2
  have q78 := q15.1
  have q79 := q15.2
  have q80 := q13.1
  have q81 := q13.2
  have q82 := q11.1
  have q83 := q11.2
  have q84 := q9.1
  have q85 := q9.2
  have q86 := q7.1
  have q87 := q7.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q49) (And.intro ((g3 E).1 q48) (And.intro ((g4 E).1 q51) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q53) ((g7 E).1 q52)))))))) (And.intro (And.intro ((g8 E).1 q55) (And.intro ((g9 E).1 q54) (And.intro ((g10 E).1 q57) (And.intro ((g11 E).1 q56) (And.intro ((g12 E).1 q59) (And.intro ((g13 E).1 q58) (And.intro ((g14 E).1 q61) ((g15 E).1 q60)))))))) (And.intro (And.intro ((g16 E).1 q63) (And.intro ((g17 E).1 q62) (And.intro ((g18 E).1 q65) (And.intro ((g19 E).1 q64) (And.intro ((g20 E).1 q67) (And.intro ((g21 E).1 q66) (And.intro ((g22 E).1 q69) ((g23 E).1 q68)))))))) (And.intro (And.intro ((g24 E).1 q71) (And.intro ((g25 E).1 q70) (And.intro ((g26 E).1 q73) (And.intro ((g27 E).1 q72) (And.intro ((g28 E).1 q75) (And.intro ((g29 E).1 q74) (And.intro ((g30 E).1 q77) ((g31 E).1 q76)))))))) (And.intro ((g32 E).1 q79) ((g33 E).1 q78)))))) (And.intro (And.intro ((g34 E).1 q4) (And.intro ((g35 E).1 q2) (And.intro ((g36 E).1 q80) (And.intro ((g37 E).1 q81) (And.intro ((g38 E).1 q82) (And.intro ((g39 E).1 q83) (And.intro ((g40 E).1 q84) ((g41 E).1 q85)))))))) (And.intro ((g42 E).1 q86) ((g43 E).1 q87))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P254 f := by
  have v62 : P62 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v67 : P67 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v68 : P68 f := And.intro v62 v67
  have v74 : P74 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v75 : P75 f := And.intro v68 v74
  have v80 : P80 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v81 : P81 f := And.intro v75 v80
  have v88 : P88 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v89 : P89 f := And.intro v81 v88
  have v95 : P95 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v96 : P96 f := And.intro v89 v95
  have v103 : P103 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v104 : P104 f := And.intro v96 v103
  have v111 : P111 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v112 : P112 f := And.intro v104 v111
  have v119 : P119 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v120 : P120 f := And.intro v112 v119
  have v127 : P127 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v128 : P128 f := And.intro v120 v127
  have v135 : P135 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v136 : P136 f := And.intro v128 v135
  have v143 : P143 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v144 : P144 f := And.intro v136 v143
  have v149 : P149 f := And.intro ((g25 E).2 h.1.2.2.2.1.2.1) ((g24 E).2 h.1.2.2.2.1.1)
  have v150 : P150 f := And.intro v144 v149
  have v157 : P157 f := And.intro ((g27 E).2 h.1.2.2.2.1.2.2.2.1) ((g26 E).2 h.1.2.2.2.1.2.2.1)
  have v158 : P158 f := And.intro v150 v157
  have v164 : P164 f := And.intro ((g29 E).2 h.1.2.2.2.1.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.1.2.2.2.2.1)
  have v165 : P165 f := And.intro v158 v164
  have v171 : P171 f := And.intro ((g31 E).2 h.1.2.2.2.1.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.1.2.2.2.2.2.2.1)
  have v172 : P172 f := And.intro v165 v171
  have v177 : P177 f := And.intro ((g33 E).2 h.1.2.2.2.2.2) ((g32 E).2 h.1.2.2.2.2.1)
  have v178 : P178 f := And.intro v172 v177
  have v186 : P186 f := And.intro ((g36 E).2 h.2.1.2.2.1) ((g37 E).2 h.2.1.2.2.2.1)
  have v187 : P187 f := And.intro v178 v186
  have v195 : P195 f := And.intro ((g38 E).2 h.2.1.2.2.2.2.1) ((g39 E).2 h.2.1.2.2.2.2.2.1)
  have v196 : P196 f := And.intro v187 v195
  have v203 : P203 f := And.intro ((g40 E).2 h.2.1.2.2.2.2.2.2.1) ((g41 E).2 h.2.1.2.2.2.2.2.2.2)
  have v204 : P204 f := And.intro v196 v203
  have v211 : P211 f := And.intro ((g42 E).2 h.2.2.1) ((g43 E).2 h.2.2.2)
  have v212 : P212 f := And.intro v204 v211
  have v252 : P252 f := And.intro ((g34 E).2 h.2.1.1) ((gt_zero (n31 E) rfl).2 (fits (r249 E) (n248 E) (m247 E h) (by norm_num)))
  have v253 : P253 f := And.intro ((g35 E).2 h.2.1.2.1) v252
  have v254 : P254 f := And.intro v253 v212
  exact v254
theorem valid (E : Eqs s u f) : f 31 < f 254 ↔ Valid s u :=
  ((gt_zero (n31 E) rfl).trans (says_pos (b254 E))).trans ⟨back E, forth E⟩
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 255 = (c15 s u) := (pick_yes (r255 E) (valid E) h).trans (t37 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 255 = (s 0) := (pick_no (r255 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t256 (E : Eqs s u f) : f 256 = (c8 s u) := (add_of (r256 E) (l1 E) (t38 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 257 = (c16 s u) := (pick_yes (r257 E) (valid E) h).trans (t256 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 257 = (s 1) := (pick_no (r257 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t258 (E : Eqs s u f) : f 258 = (c14 s u) := (add_of (r258 E) (l2 E) (t56 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 259 = (c17 s u) := (pick_yes (r259 E) (valid E) h).trans (t258 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 259 = (s 2) := (pick_no (r259 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t261 (E : Eqs s u f) : f 261 = (c21 s u) := (unless_of (r261 E) ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r260 E) (l17 E) (t54 E)))) (l3 E) (n48 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 262 = (c21 s u) := (pick_yes (r262 E) (valid E) h).trans (t261 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 262 = (s 3) := (pick_no (r262 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 263 = (c18 s u) := (pick_yes (r263 E) (valid E) h).trans (t25 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 263 = (s 4) := (pick_no (r263 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 264 = (c19 s u) := (pick_yes (r264 E) (valid E) h).trans (t54 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 264 = (s 5) := (pick_no (r264 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 265 = (c20 s u) := (pick_yes (r265 E) (valid E) h).trans (t55 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 265 = (s 6) := (pick_no (r265 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 266 = (0:ℝ) := (pick_yes (r266 E) (valid E) h).trans (n31 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 266 = (1:ℝ) := (pick_no (r266 E) (valid E) h).trans (n48 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 242596498277480419612796579480908176276035528454815307627489636350393691293146415104 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 6136980729577758357449262205460459116223309187278949894091252096534583944675328 k = true → prog.defR s u k := closed_sound (C := 6136980729577758357449262205460459116223309187278949894091252096534583944675328) (K := []) (N := [22, 41]) (R := [25]) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r22 (eqs s u)) (l12 (eqs s u)) (t21 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.2.1.1) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.2.2.1)))))) (And.intro (ne_of (mul_of (r41 (eqs s u)) (l10 (eqs s u)) (l10 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) h.1.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) h.1.2.1.2.2.2.2.1)))) trivial)) (And.intro (nn_of (t25 (eqs s u)) (le_of_lt (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (div_nonneg (le_trans (le_refl (0:ℝ)) h.1.1.1) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.2.1.1) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.2.2.1)))))))))) trivial)
theorem d187 (s u : ℕ → ℝ) : prog.defR s u 187 := (defR_ite (k := 166) (c := .gt) (a := 178) (b := 31) (x := 186) (y := 31) wf (by decide +kernel) (by decide +kernel) (dU s u 178 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 195393181460400829440689245961664420911389519828261797888) (K := []) (N := [22]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r22 (eqs s u)) (l12 (eqs s u)) (t21 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2))))))) trivial) trivial 186 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 31 (by decide +kernel) (by decide +kernel))))
theorem d196 (s u : ℕ → ℝ) : prog.defR s u 196 := (defR_ite (k := 175) (c := .gt) (a := 187) (b := 31) (x := 195) (y := 31) wf (by decide +kernel) (by decide +kernel) (d187 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 100041308907725224673632893932372183506632443099262570463232) (K := []) (N := [22]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r22 (eqs s u)) (l12 (eqs s u)) (t21 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))) trivial) trivial 195 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 31 (by decide +kernel) (by decide +kernel))))
theorem d204 (s u : ℕ → ℝ) : prog.defR s u 204 := (defR_ite (k := 183) (c := .gt) (a := 196) (b := 31) (x := 203) (y := 31) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 25510533771469932291776387952754906794190980076720507160887296) (K := []) (N := [22]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r22 (eqs s u)) (l12 (eqs s u)) (t21 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))) trivial) trivial 203 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 31 (by decide +kernel) (by decide +kernel))))
theorem d212 (s u : ℕ → ℝ) : prog.defR s u 212 := (defR_ite (k := 191) (c := .gt) (a := 204) (b := 31) (x := 211) (y := 31) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 6530596604187394941470081683011323767129388695641082880434634752) (K := []) (N := [22, 41]) (R := [25]) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r22 (eqs s u)) (l12 (eqs s u)) (t21 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (mul_of (r41 (eqs s u)) (l10 (eqs s u)) (l10 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))) trivial)) (And.intro (nn_of (t25 (eqs s u)) (le_of_lt (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (div_nonneg (le_trans (le_refl (0:ℝ)) ((g0 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n31 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))))))) trivial) 211 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 31 (by decide +kernel) (by decide +kernel))))
theorem d254 (s u : ℕ → ℝ) : prog.defR s u 254 := (defR_ite (k := 233) (c := .gt) (a := 253) (b := 31) (x := 212) (y := 31) wf (by decide +kernel) (by decide +kernel) (dU s u 253 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t0 => (d212 s u)) (fun t0 => (dU s u 31 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 37 := dV h 37 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 234) (c := .gt) (a := 254) (b := 31) (x := 37) (y := 0) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 256 := dV h 256 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 236) (c := .gt) (a := 254) (b := 31) (x := 256) (y := 1) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 258 := dV h 258 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 238) (c := .gt) (a := 254) (b := 31) (x := 258) (y := 2) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 261 := dV h 261 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 241) (c := .gt) (a := 254) (b := 31) (x := 261) (y := 3) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 25 := dV h 25 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 242) (c := .gt) (a := 254) (b := 31) (x := 25) (y := 4) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 54 := dV h 54 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 243) (c := .gt) (a := 254) (b := 31) (x := 54) (y := 5) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 55 := dV h 55 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 244) (c := .gt) (a := 254) (b := 31) (x := 55) (y := 6) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 31 := dV h 31 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 245) (c := .gt) (a := 254) (b := 31) (x := 31) (y := 48) wf (by decide +kernel) (by decide +kernel) (d254 s u) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 48 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 13 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 13 7 Valid next := judged

#print axioms verdict
