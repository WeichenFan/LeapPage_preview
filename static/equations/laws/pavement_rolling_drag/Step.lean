import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract pavement_rolling_drag, SHA-256 5b7eefeb02bf70e94ecb3d1f78ef16c89b71c238a07b92be3a13f7624e32b71f. `s j` are the states, `u k` the inputs:
(s 0) v_wheel
(s 1) T_tire
(s 2) E_cool
(s 3) warm_tire
(s 4) F_rr_tot
(s 5) C_rr_kgt
(s 6) invalid
(u 0) m_load
(u 1) kappa_rot
(u 2) c_rr_ref
(u 3) alpha_T
(u 4) T_ref
(u 5) T_amb
(u 6) T_warm
(u 7) C_tire
(u 8) hA_conv
(u 9) c_susp
(u 10) cos_phi
(u 11) a_joint
(u 12) L_joint
(u 13) dt
(u 14) F_drive
(u 15) grade_sin
-/

/-- m_eff -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) * ((1:ℝ) + (u 1)))
/-- c_rr_T -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 2) - ((u 3) * ((s 1) - (u 4))))
/-- F_hyst -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) * (981/100:ℝ)) * (c1 s u))
/-- k_damp -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 9) * (u 10)) * (((u 11) / (u 12)) ^ 2))
/-- F_grade -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 0) * (981/100:ℝ)) * (u 15))
/-- dv -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((u 13) * ((((u 14) - (c2 s u)) - (c4 s u)) - ((c3 s u) * (s 0)))) / ((c0 s u) + (((1/2:ℝ) * (u 13)) * (c3 s u))))
/-- v_next -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c5 s u))
/-- v_mid -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((1/2:ℝ) * (c5 s u)))
/-- F_damp_m -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((c3 s u) * (c7 s u))
/-- F_rr -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((c2 s u) + (c8 s u))
/-- C_kgt -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((1000:ℝ) * (c9 s u)) / ((u 0) * (981/100:ℝ)))
/-- P_hyst -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((c2 s u) * (c7 s u))
/-- Q_air -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((u 8) * ((s 1) - (u 5)))
/-- dT -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (((u 13) * ((c11 s u) - (c12 s u))) / (u 7))
/-- T_next -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c13 s u))
/-- dE -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := ((u 13) * (c12 s u))
/-- E_next -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c15 s u))
/-- next.v_wheel -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.T_tire -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c14 s u)
/-- next.E_cool -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (c16 s u)
/-- next.F_rr_tot -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.C_rr_kgt -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := (c10 s u)
/-- next.warm_tire -/
noncomputable def c22 (s u : ℕ → ℝ) : ℝ := (sel ((u 6) ≤ (c18 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (45:ℝ)) ∧ ((270:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (355:ℝ)) ∧ ((-1000000:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (10000000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((10:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (10000:ℝ)) ∧ ((0:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (3/10:ℝ)) ∧ ((1/500:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (3/100:ℝ)) ∧ ((0:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/5000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((290:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (325:ℝ)) ∧ ((270:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (325:ℝ)) ∧ ((305:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (340:ℝ)) ∧ ((100:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (100000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (500:ℝ)) ∧ ((0:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (100000:ℝ)) ∧ ((1/10:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1:ℝ)) ∧ ((0:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (2/25:ℝ))
def Ranges4 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 12)) ∧ ((u 12) ≤ (20:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 13)) ∧ ((u 13) ≤ (2:ℝ)) ∧ ((-5000:ℝ) ≤ (u 14)) ∧ ((u 14) ≤ (5000:ℝ)) ∧ ((-1/5:ℝ) ≤ (u 15)) ∧ ((u 15) ≤ (1/5:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u ∧ Ranges4 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ ((1/1000:ℝ) ≤ (c1 s u)) ∧ (((u 13) * (u 8)) ≤ (u 7)) ∧ (((0:ℝ) - (s 0)) ≤ (c5 s u)) ∧ ((c5 s u) ≤ ((45:ℝ) - (s 0))) ∧ (((270:ℝ) - (s 1)) ≤ (c13 s u)) ∧ ((c13 s u) ≤ ((355:ℝ) - (s 1)))
def Requires1 (s u : ℕ → ℝ) : Prop := (((-1000000:ℝ) - (s 2)) ≤ (c15 s u)) ∧ ((c15 s u) ≤ ((10000000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c17 s u), (c18 s u), (c19 s u), (c22 s u), (c20 s u), (c21 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 16, [
    .lit 0x40239eb851eb851f (981) 100,
    .bin .mul 7 23,
    .bin .sub 1 11,
    .bin .mul 10 25,
    .bin .sub 9 26,
    .bin .mul 24 27,
    .bin .sub 21 28,
    .bin .mul 22 24,
    .bin .sub 29 30,
    .bin .mul 16 17,
    .una .rcp 19,
    .bin .mul 18 33,
    .bin .mul 34 34,
    .bin .mul 32 35,
    .bin .mul 0 36,
    .bin .sub 31 37,
    .bin .mul 20 38,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 8 40,
    .bin .mul 7 41,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 20 43,
    .bin .mul 36 44,
    .bin .add 42 45,
    .una .rcp 46,
    .bin .mul 39 47,
    .bin .add 0 48,
    .bin .mul 43 48,
    .bin .add 0 50,
    .bin .mul 28 51,
    .bin .sub 1 12,
    .bin .mul 15 53,
    .bin .sub 52 54,
    .bin .mul 20 55,
    .una .rcp 14,
    .bin .mul 56 57,
    .bin .mul 20 54,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 61 60 40 60,
    .bin .sub 40 62,
    .lit 0x4046800000000000 (45) 1,
    .bin .sub 0 64,
    .ite .gt 65 60 60 63,
    .lit 0x4070e00000000000 (270) 1,
    .bin .sub 67 1,
    .ite .gt 68 60 40 60,
    .bin .sub 40 69,
    .lit 0x4076300000000000 (355) 1,
    .bin .sub 1 71,
    .ite .gt 72 60 60 70,
    .ite .gt 66 60 73 60,
    .lit 0xc12e848000000000 (-1000000) 1,
    .bin .sub 75 2,
    .ite .gt 76 60 40 60,
    .bin .sub 40 77,
    .lit 0x416312d000000000 (10000000) 1,
    .bin .sub 2 79,
    .ite .gt 80 60 60 78,
    .ite .gt 74 60 81 60,
    .una .neg 3,
    .ite .gt 83 60 40 60,
    .bin .sub 40 84,
    .bin .sub 3 40,
    .ite .gt 86 60 60 85,
    .ite .gt 82 60 87 60,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 89 7,
    .ite .gt 90 60 40 60,
    .bin .sub 40 91,
    .lit 0x40c3880000000000 (10000) 1,
    .bin .sub 7 93,
    .ite .gt 94 60 60 92,
    .ite .gt 88 60 95 60,
    .una .neg 8,
    .ite .gt 97 60 40 60,
    .bin .sub 40 98,
    .lit 0x3fd3333333333333 (3) 10,
    .bin .sub 8 100,
    .ite .gt 101 60 60 99,
    .ite .gt 96 60 102 60,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 104 9,
    .ite .gt 105 60 40 60,
    .bin .sub 40 106,
    .lit 0x3f9eb851eb851eb8 (3) 100,
    .bin .sub 9 108,
    .ite .gt 109 60 60 107,
    .ite .gt 103 60 110 60,
    .una .neg 10,
    .ite .gt 112 60 40 60,
    .bin .sub 40 113,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 10 115,
    .ite .gt 116 60 60 114,
    .ite .gt 111 60 117 60,
    .lit 0x4072200000000000 (290) 1,
    .bin .sub 119 11,
    .ite .gt 120 60 40 60,
    .bin .sub 40 121,
    .lit 0x4074500000000000 (325) 1,
    .bin .sub 11 123,
    .ite .gt 124 60 60 122,
    .ite .gt 118 60 125 60,
    .bin .sub 67 12,
    .ite .gt 127 60 40 60,
    .bin .sub 40 128,
    .bin .sub 12 123,
    .ite .gt 130 60 60 129,
    .ite .gt 126 60 131 60,
    .lit 0x4073100000000000 (305) 1,
    .bin .sub 133 13,
    .ite .gt 134 60 40 60,
    .bin .sub 40 135,
    .lit 0x4075400000000000 (340) 1,
    .bin .sub 13 137,
    .ite .gt 138 60 60 136,
    .ite .gt 132 60 139 60,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 141 14,
    .ite .gt 142 60 40 60,
    .bin .sub 40 143,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 14 145,
    .ite .gt 146 60 60 144,
    .ite .gt 140 60 147 60,
    .bin .sub 43 15,
    .ite .gt 149 60 40 60,
    .bin .sub 40 150,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 15 152,
    .ite .gt 153 60 60 151,
    .ite .gt 148 60 154 60,
    .una .neg 16,
    .ite .gt 156 60 40 60,
    .bin .sub 40 157,
    .bin .sub 16 145,
    .ite .gt 159 60 60 158,
    .ite .gt 155 60 160 60,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 162 17,
    .ite .gt 163 60 40 60,
    .bin .sub 40 164,
    .bin .sub 17 40,
    .ite .gt 166 60 60 165,
    .ite .gt 161 60 167 60,
    .una .neg 18,
    .ite .gt 169 60 40 60,
    .bin .sub 40 170,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 18 172,
    .ite .gt 173 60 60 171,
    .ite .gt 168 60 174 60,
    .bin .sub 40 19,
    .ite .gt 176 60 40 60,
    .bin .sub 40 177,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 19 179,
    .ite .gt 180 60 60 178,
    .ite .gt 175 60 181 60,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 183 20,
    .ite .gt 184 60 40 60,
    .bin .sub 40 185,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 20 187,
    .ite .gt 188 60 60 186,
    .ite .gt 182 60 189 60,
    .lit 0x40b3880000000000 (5000) 1,
    .lit 0xc0b3880000000000 (-5000) 1,
    .bin .sub 192 21,
    .ite .gt 193 60 40 60,
    .bin .sub 40 194,
    .bin .sub 21 191,
    .ite .gt 196 60 60 195,
    .ite .gt 190 60 197 60,
    .lit 0x3fc999999999999a (1) 5,
    .lit 0xbfc999999999999a (-1) 5,
    .bin .sub 200 22,
    .ite .gt 201 60 40 60,
    .bin .sub 40 202,
    .bin .sub 22 199,
    .ite .gt 204 60 60 203,
    .ite .gt 198 60 205 60,
    .bin .sub 183 27,
    .ite .gt 207 60 60 206,
    .bin .mul 15 20,
    .bin .sub 209 14,
    .ite .gt 210 60 60 208,
    .bin .sub 61 48,
    .bin .sub 64 0,
    .bin .sub 48 213,
    .ite .gt 214 60 40 60,
    .bin .sub 40 215,
    .ite .gt 212 60 60 216,
    .ite .gt 211 60 217 60,
    .bin .sub 68 58,
    .bin .sub 71 1,
    .bin .sub 58 220,
    .ite .gt 221 60 40 60,
    .bin .sub 40 222,
    .ite .gt 219 60 60 223,
    .ite .gt 218 60 224 60,
    .bin .sub 76 59,
    .ite .gt 226 60 40 60,
    .bin .sub 40 227,
    .bin .sub 79 2,
    .bin .sub 59 229,
    .ite .gt 230 60 60 228,
    .ite .gt 225 60 231 60,
    .una .abs 0,
    .una .abs 1,
    .bin .add 233 234,
    .una .abs 2,
    .bin .add 235 236,
    .una .abs 3,
    .bin .add 237 238,
    .una .abs 6,
    .bin .add 239 240,
    .una .abs 7,
    .bin .add 241 242,
    .una .abs 8,
    .bin .add 243 244,
    .una .abs 9,
    .bin .add 245 246,
    .una .abs 10,
    .bin .add 247 248,
    .una .abs 11,
    .bin .add 249 250,
    .una .abs 12,
    .bin .add 251 252,
    .una .abs 13,
    .bin .add 253 254,
    .una .abs 14,
    .bin .add 255 256,
    .una .abs 15,
    .bin .add 257 258,
    .una .abs 16,
    .bin .add 259 260,
    .una .abs 17,
    .bin .add 261 262,
    .una .abs 18,
    .bin .add 263 264,
    .una .abs 19,
    .bin .add 265 266,
    .una .abs 20,
    .bin .add 267 268,
    .una .abs 21,
    .bin .add 269 270,
    .una .abs 22,
    .bin .add 271 272,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 274 273,
    .ite .gt 275 60 40 60,
    .una .neg 6,
    .ite .gt 277 60 60 276,
    .ite .gt 6 60 60 278,
    .ite .gt 279 60 232 60,
    .ite .gt 280 60 49 0,
    .bin .add 1 58,
    .ite .gt 280 60 282 1,
    .bin .add 2 59,
    .ite .gt 280 60 284 2,
    .bin .sub 13 282,
    .ite .gt 286 60 3 40,
    .ite .gt 280 60 287 3,
    .bin .mul 36 51,
    .bin .add 28 289,
    .ite .gt 280 60 290 4,
    .lit 0x408f400000000000 (1000) 1,
    .bin .mul 290 292,
    .una .rcp 24,
    .bin .mul 293 294,
    .ite .gt 280 60 295 5,
    .ite .gt 280 60 60 40,
    .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3f9eb851eb851eb8 (1080863910568919) 36028797018963968,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0xbfc999999999999a (-3602879701896397) 18014398509481984,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984],
  [281, 283, 285, 288, 291, 296, 297], [⟨.ge, 0, 60⟩, ⟨.le, 0, 64⟩, ⟨.ge, 1, 67⟩, ⟨.le, 1, 71⟩, ⟨.ge, 2, 75⟩, ⟨.le, 2, 79⟩, ⟨.ge, 3, 60⟩, ⟨.le, 3, 40⟩, ⟨.ge, 6, 60⟩, ⟨.le, 6, 60⟩, ⟨.ge, 7, 89⟩, ⟨.le, 7, 93⟩, ⟨.ge, 8, 60⟩, ⟨.le, 8, 298⟩, ⟨.ge, 9, 299⟩, ⟨.le, 9, 300⟩, ⟨.ge, 10, 60⟩, ⟨.le, 10, 301⟩, ⟨.ge, 11, 119⟩, ⟨.le, 11, 123⟩, ⟨.ge, 12, 67⟩, ⟨.le, 12, 123⟩, ⟨.ge, 13, 133⟩, ⟨.le, 13, 137⟩, ⟨.ge, 14, 141⟩, ⟨.le, 14, 145⟩, ⟨.ge, 15, 43⟩, ⟨.le, 15, 152⟩, ⟨.ge, 16, 60⟩, ⟨.le, 16, 145⟩, ⟨.ge, 17, 302⟩, ⟨.le, 17, 40⟩, ⟨.ge, 18, 60⟩, ⟨.le, 18, 303⟩, ⟨.ge, 19, 40⟩, ⟨.le, 19, 179⟩, ⟨.ge, 20, 304⟩, ⟨.le, 20, 187⟩, ⟨.ge, 21, 192⟩, ⟨.le, 21, 191⟩, ⟨.ge, 22, 305⟩, ⟨.le, 22, 306⟩]⟩

def B0 : List Node := [.lit 0x40239eb851eb851f (981) 100, .bin .mul 7 23, .bin .sub 1 11, .bin .mul 10 25, .bin .sub 9 26, .bin .mul 24 27, .bin .sub 21 28, .bin .mul 22 24, .bin .sub 29 30, .bin .mul 16 17, .una .rcp 19, .bin .mul 18 33, .bin .mul 34 34, .bin .mul 32 35, .bin .mul 0 36, .bin .sub 31 37, .bin .mul 20 38, .lit 0x3ff0000000000000 (1) 1, .bin .add 8 40, .bin .mul 7 41, .lit 0x3fe0000000000000 (1) 2, .bin .mul 20 43, .bin .mul 36 44, .bin .add 42 45, .una .rcp 46]
def B1 : List Node := [.bin .mul 39 47, .bin .add 0 48, .bin .mul 43 48, .bin .add 0 50, .bin .mul 28 51, .bin .sub 1 12, .bin .mul 15 53, .bin .sub 52 54, .bin .mul 20 55, .una .rcp 14, .bin .mul 56 57, .bin .mul 20 54, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 61 60 40 60, .bin .sub 40 62, .lit 0x4046800000000000 (45) 1, .bin .sub 0 64, .ite .gt 65 60 60 63, .lit 0x4070e00000000000 (270) 1, .bin .sub 67 1, .ite .gt 68 60 40 60, .bin .sub 40 69, .lit 0x4076300000000000 (355) 1, .bin .sub 1 71]
def B2 : List Node := [.ite .gt 72 60 60 70, .ite .gt 66 60 73 60, .lit 0xc12e848000000000 (-1000000) 1, .bin .sub 75 2, .ite .gt 76 60 40 60, .bin .sub 40 77, .lit 0x416312d000000000 (10000000) 1, .bin .sub 2 79, .ite .gt 80 60 60 78, .ite .gt 74 60 81 60, .una .neg 3, .ite .gt 83 60 40 60, .bin .sub 40 84, .bin .sub 3 40, .ite .gt 86 60 60 85, .ite .gt 82 60 87 60, .lit 0x4024000000000000 (10) 1, .bin .sub 89 7, .ite .gt 90 60 40 60, .bin .sub 40 91, .lit 0x40c3880000000000 (10000) 1, .bin .sub 7 93, .ite .gt 94 60 60 92, .ite .gt 88 60 95 60, .una .neg 8]
def B3 : List Node := [.ite .gt 97 60 40 60, .bin .sub 40 98, .lit 0x3fd3333333333333 (3) 10, .bin .sub 8 100, .ite .gt 101 60 60 99, .ite .gt 96 60 102 60, .lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 104 9, .ite .gt 105 60 40 60, .bin .sub 40 106, .lit 0x3f9eb851eb851eb8 (3) 100, .bin .sub 9 108, .ite .gt 109 60 60 107, .ite .gt 103 60 110 60, .una .neg 10, .ite .gt 112 60 40 60, .bin .sub 40 113, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 10 115, .ite .gt 116 60 60 114, .ite .gt 111 60 117 60, .lit 0x4072200000000000 (290) 1, .bin .sub 119 11, .ite .gt 120 60 40 60, .bin .sub 40 121]
def B4 : List Node := [.lit 0x4074500000000000 (325) 1, .bin .sub 11 123, .ite .gt 124 60 60 122, .ite .gt 118 60 125 60, .bin .sub 67 12, .ite .gt 127 60 40 60, .bin .sub 40 128, .bin .sub 12 123, .ite .gt 130 60 60 129, .ite .gt 126 60 131 60, .lit 0x4073100000000000 (305) 1, .bin .sub 133 13, .ite .gt 134 60 40 60, .bin .sub 40 135, .lit 0x4075400000000000 (340) 1, .bin .sub 13 137, .ite .gt 138 60 60 136, .ite .gt 132 60 139 60, .lit 0x4059000000000000 (100) 1, .bin .sub 141 14, .ite .gt 142 60 40 60, .bin .sub 40 143, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 14 145, .ite .gt 146 60 60 144]
def B5 : List Node := [.ite .gt 140 60 147 60, .bin .sub 43 15, .ite .gt 149 60 40 60, .bin .sub 40 150, .lit 0x407f400000000000 (500) 1, .bin .sub 15 152, .ite .gt 153 60 60 151, .ite .gt 148 60 154 60, .una .neg 16, .ite .gt 156 60 40 60, .bin .sub 40 157, .bin .sub 16 145, .ite .gt 159 60 60 158, .ite .gt 155 60 160 60, .lit 0x3fb999999999999a (1) 10, .bin .sub 162 17, .ite .gt 163 60 40 60, .bin .sub 40 164, .bin .sub 17 40, .ite .gt 166 60 60 165, .ite .gt 161 60 167 60, .una .neg 18, .ite .gt 169 60 40 60, .bin .sub 40 170, .lit 0x3fb47ae147ae147b (2) 25]
def B6 : List Node := [.bin .sub 18 172, .ite .gt 173 60 60 171, .ite .gt 168 60 174 60, .bin .sub 40 19, .ite .gt 176 60 40 60, .bin .sub 40 177, .lit 0x4034000000000000 (20) 1, .bin .sub 19 179, .ite .gt 180 60 60 178, .ite .gt 175 60 181 60, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 183 20, .ite .gt 184 60 40 60, .bin .sub 40 185, .lit 0x4000000000000000 (2) 1, .bin .sub 20 187, .ite .gt 188 60 60 186, .ite .gt 182 60 189 60, .lit 0x40b3880000000000 (5000) 1, .lit 0xc0b3880000000000 (-5000) 1, .bin .sub 192 21, .ite .gt 193 60 40 60, .bin .sub 40 194, .bin .sub 21 191, .ite .gt 196 60 60 195]
def B7 : List Node := [.ite .gt 190 60 197 60, .lit 0x3fc999999999999a (1) 5, .lit 0xbfc999999999999a (-1) 5, .bin .sub 200 22, .ite .gt 201 60 40 60, .bin .sub 40 202, .bin .sub 22 199, .ite .gt 204 60 60 203, .ite .gt 198 60 205 60, .bin .sub 183 27, .ite .gt 207 60 60 206, .bin .mul 15 20, .bin .sub 209 14, .ite .gt 210 60 60 208, .bin .sub 61 48, .bin .sub 64 0, .bin .sub 48 213, .ite .gt 214 60 40 60, .bin .sub 40 215, .ite .gt 212 60 60 216, .ite .gt 211 60 217 60, .bin .sub 68 58, .bin .sub 71 1, .bin .sub 58 220, .ite .gt 221 60 40 60]
def B8 : List Node := [.bin .sub 40 222, .ite .gt 219 60 60 223, .ite .gt 218 60 224 60, .bin .sub 76 59, .ite .gt 226 60 40 60, .bin .sub 40 227, .bin .sub 79 2, .bin .sub 59 229, .ite .gt 230 60 60 228, .ite .gt 225 60 231 60, .una .abs 0, .una .abs 1, .bin .add 233 234, .una .abs 2, .bin .add 235 236, .una .abs 3, .bin .add 237 238, .una .abs 6, .bin .add 239 240, .una .abs 7, .bin .add 241 242, .una .abs 8, .bin .add 243 244, .una .abs 9, .bin .add 245 246]
def B9 : List Node := [.una .abs 10, .bin .add 247 248, .una .abs 11, .bin .add 249 250, .una .abs 12, .bin .add 251 252, .una .abs 13, .bin .add 253 254, .una .abs 14, .bin .add 255 256, .una .abs 15, .bin .add 257 258, .una .abs 16, .bin .add 259 260, .una .abs 17, .bin .add 261 262, .una .abs 18, .bin .add 263 264, .una .abs 19, .bin .add 265 266, .una .abs 20, .bin .add 267 268, .una .abs 21, .bin .add 269 270, .una .abs 22]
def B10 : List Node := [.bin .add 271 272, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 274 273, .ite .gt 275 60 40 60, .una .neg 6, .ite .gt 277 60 60 276, .ite .gt 6 60 60 278, .ite .gt 279 60 232 60, .ite .gt 280 60 49 0, .bin .add 1 58, .ite .gt 280 60 282 1, .bin .add 2 59, .ite .gt 280 60 284 2, .bin .sub 13 282, .ite .gt 286 60 3 40, .ite .gt 280 60 287 3, .bin .mul 36 51, .bin .add 28 289, .ite .gt 280 60 290 4, .lit 0x408f400000000000 (1000) 1, .bin .mul 290 292, .una .rcp 24, .bin .mul 293 294, .ite .gt 280 60 295 5, .ite .gt 280 60 60 40]
def B11 : List Node := [.lit 0x3fd3333333333333 (5404319552844595) 18014398509481984, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3f9eb851eb851eb8 (1080863910568919) 36028797018963968, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0xbfc999999999999a (-3602879701896397) 18014398509481984, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984]
def T11 : List Node := B11
def T10 : List Node := B10 ++ T11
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
  state : ∀ k < 7, f k = s k
  input : ∀ k < 16, f (7 + k) = u k
  rows : Rows f T0 23
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 23 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 23 ∧ Rows f T1 48 := rows_append B0 T1 23 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 48 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 48 ∧ Rows f T2 73 := rows_append B1 T2 48 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 73 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 73 ∧ Rows f T3 98 := rows_append B2 T3 73 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 98 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 98 ∧ Rows f T4 123 := rows_append B3 T4 98 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 123 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 123 ∧ Rows f T5 148 := rows_append B4 T5 123 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 148 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 148 ∧ Rows f T6 173 := rows_append B5 T6 148 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 173 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 173 ∧ Rows f T7 198 := rows_append B6 T7 173 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 198 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 198 ∧ Rows f T8 223 := rows_append B7 T8 198 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 223 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 223 ∧ Rows f T9 248 := rows_append B8 T9 223 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 248 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 248 ∧ Rows f T10 273 := rows_append B9 T10 248 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 273 := (k9 E).2
theorem k10 (E : Eqs s u f) : Rows f B10 273 ∧ Rows f T11 298 := rows_append B10 T11 273 (a10 E)
theorem a11 (E : Eqs s u f) : Rows f T11 298 := (k10 E).2
theorem S0 (E : Eqs s u f) : f 23 = (((981) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 24 = f 7 * f 23 ∧ f 25 = f 1 - f 11 ∧ f 26 = f 10 * f 25 ∧ f 27 = f 9 - f 26 ∧ f 28 = f 24 * f 27 ∧ f 29 = f 21 - f 28 ∧ f 30 = f 22 * f 24 ∧ f 31 = f 29 - f 30 ∧ f 32 = f 16 * f 17 ∧ f 33 = (f 19)⁻¹ ∧ f 34 = f 18 * f 33 ∧ f 35 = f 34 * f 34 ∧ f 36 = f 32 * f 35 ∧ f 37 = f 0 * f 36 ∧ f 38 = f 31 - f 37 ∧ f 39 = f 20 * f 38 ∧ f 40 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 41 = f 8 + f 40 ∧ f 42 = f 7 * f 41 ∧ f 43 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 44 = f 20 * f 43 ∧ f 45 = f 36 * f 44 ∧ f 46 = f 42 + f 45 ∧ f 47 = (f 46)⁻¹ ∧ True := (k0 E).1
theorem r23 (E : Eqs s u f) : f 23 = (((981) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S0 E).1
theorem r24 (E : Eqs s u f) : f 24 = f 7 * f 23 := (S0 E).2.1
theorem r25 (E : Eqs s u f) : f 25 = f 1 - f 11 := (S0 E).2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 10 * f 25 := (S0 E).2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 9 - f 26 := (S0 E).2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 24 * f 27 := (S0 E).2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 21 - f 28 := (S0 E).2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 22 * f 24 := (S0 E).2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 29 - f 30 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 16 * f 17 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = (f 19)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 18 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 34 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 32 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 0 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 31 - f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 20 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 8 + f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 7 * f 41 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 20 * f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 36 * f 44 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 42 + f 45 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (f 46)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 48 = f 39 * f 47 ∧ f 49 = f 0 + f 48 ∧ f 50 = f 43 * f 48 ∧ f 51 = f 0 + f 50 ∧ f 52 = f 28 * f 51 ∧ f 53 = f 1 - f 12 ∧ f 54 = f 15 * f 53 ∧ f 55 = f 52 - f 54 ∧ f 56 = f 20 * f 55 ∧ f 57 = (f 14)⁻¹ ∧ f 58 = f 56 * f 57 ∧ f 59 = f 20 * f 54 ∧ f 60 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 61 = -f 0 ∧ f 62 = sel (f 60 < f 61) (f 40) (f 60) ∧ f 63 = f 40 - f 62 ∧ f 64 = (((45) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 65 = f 0 - f 64 ∧ f 66 = sel (f 60 < f 65) (f 60) (f 63) ∧ f 67 = (((270) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 68 = f 67 - f 1 ∧ f 69 = sel (f 60 < f 68) (f 40) (f 60) ∧ f 70 = f 40 - f 69 ∧ f 71 = (((355) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 72 = f 1 - f 71 ∧ True := (k1 E).1
theorem r48 (E : Eqs s u f) : f 48 = f 39 * f 47 := (S1 E).1
theorem r49 (E : Eqs s u f) : f 49 = f 0 + f 48 := (S1 E).2.1
theorem r50 (E : Eqs s u f) : f 50 = f 43 * f 48 := (S1 E).2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 0 + f 50 := (S1 E).2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 28 * f 51 := (S1 E).2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 1 - f 12 := (S1 E).2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 15 * f 53 := (S1 E).2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 52 - f 54 := (S1 E).2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 20 * f 55 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (f 14)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 56 * f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 20 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 60 < f 61) (f 40) (f 60) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 40 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = (((45) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 0 - f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 60 < f 65) (f 60) (f 63) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((270) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 67 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 60 < f 68) (f 40) (f 60) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 40 - f 69 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((355) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 1 - f 71 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 73 = sel (f 60 < f 72) (f 60) (f 70) ∧ f 74 = sel (f 60 < f 66) (f 73) (f 60) ∧ f 75 = (((-1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 76 = f 75 - f 2 ∧ f 77 = sel (f 60 < f 76) (f 40) (f 60) ∧ f 78 = f 40 - f 77 ∧ f 79 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 80 = f 2 - f 79 ∧ f 81 = sel (f 60 < f 80) (f 60) (f 78) ∧ f 82 = sel (f 60 < f 74) (f 81) (f 60) ∧ f 83 = -f 3 ∧ f 84 = sel (f 60 < f 83) (f 40) (f 60) ∧ f 85 = f 40 - f 84 ∧ f 86 = f 3 - f 40 ∧ f 87 = sel (f 60 < f 86) (f 60) (f 85) ∧ f 88 = sel (f 60 < f 82) (f 87) (f 60) ∧ f 89 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 90 = f 89 - f 7 ∧ f 91 = sel (f 60 < f 90) (f 40) (f 60) ∧ f 92 = f 40 - f 91 ∧ f 93 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 94 = f 7 - f 93 ∧ f 95 = sel (f 60 < f 94) (f 60) (f 92) ∧ f 96 = sel (f 60 < f 88) (f 95) (f 60) ∧ f 97 = -f 8 ∧ True := (k2 E).1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 60 < f 72) (f 60) (f 70) := (S2 E).1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 60 < f 66) (f 73) (f 60) := (S2 E).2.1
theorem r75 (E : Eqs s u f) : f 75 = (((-1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 75 - f 2 := (S2 E).2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 60 < f 76) (f 40) (f 60) := (S2 E).2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 40 - f 77 := (S2 E).2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 2 - f 79 := (S2 E).2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 60 < f 80) (f 60) (f 78) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 60 < f 74) (f 81) (f 60) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 60 < f 83) (f 40) (f 60) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 40 - f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 3 - f 40 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 60 < f 86) (f 60) (f 85) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 60 < f 82) (f 87) (f 60) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 89 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 60 < f 90) (f 40) (f 60) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 40 - f 91 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 7 - f 93 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 60 < f 94) (f 60) (f 92) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 60 < f 88) (f 95) (f 60) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = -f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 98 = sel (f 60 < f 97) (f 40) (f 60) ∧ f 99 = f 40 - f 98 ∧ f 100 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 101 = f 8 - f 100 ∧ f 102 = sel (f 60 < f 101) (f 60) (f 99) ∧ f 103 = sel (f 60 < f 96) (f 102) (f 60) ∧ f 104 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 105 = f 104 - f 9 ∧ f 106 = sel (f 60 < f 105) (f 40) (f 60) ∧ f 107 = f 40 - f 106 ∧ f 108 = (((3) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 109 = f 9 - f 108 ∧ f 110 = sel (f 60 < f 109) (f 60) (f 107) ∧ f 111 = sel (f 60 < f 103) (f 110) (f 60) ∧ f 112 = -f 10 ∧ f 113 = sel (f 60 < f 112) (f 40) (f 60) ∧ f 114 = f 40 - f 113 ∧ f 115 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 116 = f 10 - f 115 ∧ f 117 = sel (f 60 < f 116) (f 60) (f 114) ∧ f 118 = sel (f 60 < f 111) (f 117) (f 60) ∧ f 119 = (((290) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 120 = f 119 - f 11 ∧ f 121 = sel (f 60 < f 120) (f 40) (f 60) ∧ f 122 = f 40 - f 121 ∧ True := (k3 E).1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 60 < f 97) (f 40) (f 60) := (S3 E).1
theorem r99 (E : Eqs s u f) : f 99 = f 40 - f 98 := (S3 E).2.1
theorem r100 (E : Eqs s u f) : f 100 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 8 - f 100 := (S3 E).2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 60 < f 101) (f 60) (f 99) := (S3 E).2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 60 < f 96) (f 102) (f 60) := (S3 E).2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 104 - f 9 := (S3 E).2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 60 < f 105) (f 40) (f 60) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 40 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = (((3) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 9 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 60 < f 109) (f 60) (f 107) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 60 < f 103) (f 110) (f 60) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = -f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 60 < f 112) (f 40) (f 60) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 40 - f 113 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 10 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 60 < f 116) (f 60) (f 114) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 60 < f 111) (f 117) (f 60) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = (((290) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 119 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 60 < f 120) (f 40) (f 60) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 40 - f 121 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 123 = (((325) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 124 = f 11 - f 123 ∧ f 125 = sel (f 60 < f 124) (f 60) (f 122) ∧ f 126 = sel (f 60 < f 118) (f 125) (f 60) ∧ f 127 = f 67 - f 12 ∧ f 128 = sel (f 60 < f 127) (f 40) (f 60) ∧ f 129 = f 40 - f 128 ∧ f 130 = f 12 - f 123 ∧ f 131 = sel (f 60 < f 130) (f 60) (f 129) ∧ f 132 = sel (f 60 < f 126) (f 131) (f 60) ∧ f 133 = (((305) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 134 = f 133 - f 13 ∧ f 135 = sel (f 60 < f 134) (f 40) (f 60) ∧ f 136 = f 40 - f 135 ∧ f 137 = (((340) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 138 = f 13 - f 137 ∧ f 139 = sel (f 60 < f 138) (f 60) (f 136) ∧ f 140 = sel (f 60 < f 132) (f 139) (f 60) ∧ f 141 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 142 = f 141 - f 14 ∧ f 143 = sel (f 60 < f 142) (f 40) (f 60) ∧ f 144 = f 40 - f 143 ∧ f 145 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 146 = f 14 - f 145 ∧ f 147 = sel (f 60 < f 146) (f 60) (f 144) ∧ True := (k4 E).1
theorem r123 (E : Eqs s u f) : f 123 = (((325) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).1
theorem r124 (E : Eqs s u f) : f 124 = f 11 - f 123 := (S4 E).2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 60 < f 124) (f 60) (f 122) := (S4 E).2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 60 < f 118) (f 125) (f 60) := (S4 E).2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 67 - f 12 := (S4 E).2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 60 < f 127) (f 40) (f 60) := (S4 E).2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 40 - f 128 := (S4 E).2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 12 - f 123 := (S4 E).2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 60 < f 130) (f 60) (f 129) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 60 < f 126) (f 131) (f 60) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((305) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 133 - f 13 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 60 < f 134) (f 40) (f 60) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 40 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((340) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 13 - f 137 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 60 < f 138) (f 60) (f 136) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 60 < f 132) (f 139) (f 60) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 141 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 60 < f 142) (f 40) (f 60) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 40 - f 143 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 14 - f 145 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 60 < f 146) (f 60) (f 144) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 148 = sel (f 60 < f 140) (f 147) (f 60) ∧ f 149 = f 43 - f 15 ∧ f 150 = sel (f 60 < f 149) (f 40) (f 60) ∧ f 151 = f 40 - f 150 ∧ f 152 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 153 = f 15 - f 152 ∧ f 154 = sel (f 60 < f 153) (f 60) (f 151) ∧ f 155 = sel (f 60 < f 148) (f 154) (f 60) ∧ f 156 = -f 16 ∧ f 157 = sel (f 60 < f 156) (f 40) (f 60) ∧ f 158 = f 40 - f 157 ∧ f 159 = f 16 - f 145 ∧ f 160 = sel (f 60 < f 159) (f 60) (f 158) ∧ f 161 = sel (f 60 < f 155) (f 160) (f 60) ∧ f 162 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 163 = f 162 - f 17 ∧ f 164 = sel (f 60 < f 163) (f 40) (f 60) ∧ f 165 = f 40 - f 164 ∧ f 166 = f 17 - f 40 ∧ f 167 = sel (f 60 < f 166) (f 60) (f 165) ∧ f 168 = sel (f 60 < f 161) (f 167) (f 60) ∧ f 169 = -f 18 ∧ f 170 = sel (f 60 < f 169) (f 40) (f 60) ∧ f 171 = f 40 - f 170 ∧ f 172 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ True := (k5 E).1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 60 < f 140) (f 147) (f 60) := (S5 E).1
theorem r149 (E : Eqs s u f) : f 149 = f 43 - f 15 := (S5 E).2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 60 < f 149) (f 40) (f 60) := (S5 E).2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 40 - f 150 := (S5 E).2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 15 - f 152 := (S5 E).2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 60 < f 153) (f 60) (f 151) := (S5 E).2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 60 < f 148) (f 154) (f 60) := (S5 E).2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = -f 16 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 60 < f 156) (f 40) (f 60) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 40 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 16 - f 145 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 60 < f 159) (f 60) (f 158) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 60 < f 155) (f 160) (f 60) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 162 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 60 < f 163) (f 40) (f 60) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 40 - f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 17 - f 40 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 60 < f 166) (f 60) (f 165) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 60 < f 161) (f 167) (f 60) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = -f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 60 < f 169) (f 40) (f 60) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 40 - f 170 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 173 = f 18 - f 172 ∧ f 174 = sel (f 60 < f 173) (f 60) (f 171) ∧ f 175 = sel (f 60 < f 168) (f 174) (f 60) ∧ f 176 = f 40 - f 19 ∧ f 177 = sel (f 60 < f 176) (f 40) (f 60) ∧ f 178 = f 40 - f 177 ∧ f 179 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 180 = f 19 - f 179 ∧ f 181 = sel (f 60 < f 180) (f 60) (f 178) ∧ f 182 = sel (f 60 < f 175) (f 181) (f 60) ∧ f 183 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 184 = f 183 - f 20 ∧ f 185 = sel (f 60 < f 184) (f 40) (f 60) ∧ f 186 = f 40 - f 185 ∧ f 187 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 188 = f 20 - f 187 ∧ f 189 = sel (f 60 < f 188) (f 60) (f 186) ∧ f 190 = sel (f 60 < f 182) (f 189) (f 60) ∧ f 191 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 192 = (((-5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 193 = f 192 - f 21 ∧ f 194 = sel (f 60 < f 193) (f 40) (f 60) ∧ f 195 = f 40 - f 194 ∧ f 196 = f 21 - f 191 ∧ f 197 = sel (f 60 < f 196) (f 60) (f 195) ∧ True := (k6 E).1
theorem r173 (E : Eqs s u f) : f 173 = f 18 - f 172 := (S6 E).1
theorem r174 (E : Eqs s u f) : f 174 = sel (f 60 < f 173) (f 60) (f 171) := (S6 E).2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 60 < f 168) (f 174) (f 60) := (S6 E).2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 40 - f 19 := (S6 E).2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 60 < f 176) (f 40) (f 60) := (S6 E).2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 40 - f 177 := (S6 E).2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 19 - f 179 := (S6 E).2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = sel (f 60 < f 180) (f 60) (f 178) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 60 < f 175) (f 181) (f 60) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 183 - f 20 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 60 < f 184) (f 40) (f 60) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 40 - f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 20 - f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 60 < f 188) (f 60) (f 186) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 60 < f 182) (f 189) (f 60) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = (((-5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 192 - f 21 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 60 < f 193) (f 40) (f 60) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = f 40 - f 194 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 21 - f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 60 < f 196) (f 60) (f 195) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 198 = sel (f 60 < f 190) (f 197) (f 60) ∧ f 199 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 200 = (((-1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 201 = f 200 - f 22 ∧ f 202 = sel (f 60 < f 201) (f 40) (f 60) ∧ f 203 = f 40 - f 202 ∧ f 204 = f 22 - f 199 ∧ f 205 = sel (f 60 < f 204) (f 60) (f 203) ∧ f 206 = sel (f 60 < f 198) (f 205) (f 60) ∧ f 207 = f 183 - f 27 ∧ f 208 = sel (f 60 < f 207) (f 60) (f 206) ∧ f 209 = f 15 * f 20 ∧ f 210 = f 209 - f 14 ∧ f 211 = sel (f 60 < f 210) (f 60) (f 208) ∧ f 212 = f 61 - f 48 ∧ f 213 = f 64 - f 0 ∧ f 214 = f 48 - f 213 ∧ f 215 = sel (f 60 < f 214) (f 40) (f 60) ∧ f 216 = f 40 - f 215 ∧ f 217 = sel (f 60 < f 212) (f 60) (f 216) ∧ f 218 = sel (f 60 < f 211) (f 217) (f 60) ∧ f 219 = f 68 - f 58 ∧ f 220 = f 71 - f 1 ∧ f 221 = f 58 - f 220 ∧ f 222 = sel (f 60 < f 221) (f 40) (f 60) ∧ True := (k7 E).1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 60 < f 190) (f 197) (f 60) := (S7 E).1
theorem r199 (E : Eqs s u f) : f 199 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S7 E).2.1
theorem r200 (E : Eqs s u f) : f 200 = (((-1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S7 E).2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 200 - f 22 := (S7 E).2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 60 < f 201) (f 40) (f 60) := (S7 E).2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 40 - f 202 := (S7 E).2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 22 - f 199 := (S7 E).2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 60 < f 204) (f 60) (f 203) := (S7 E).2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 60 < f 198) (f 205) (f 60) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 183 - f 27 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 60 < f 207) (f 60) (f 206) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 15 * f 20 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 209 - f 14 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 60 < f 210) (f 60) (f 208) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 61 - f 48 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 64 - f 0 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 48 - f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 60 < f 214) (f 40) (f 60) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 40 - f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 60 < f 212) (f 60) (f 216) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = sel (f 60 < f 211) (f 217) (f 60) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = f 68 - f 58 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = f 71 - f 1 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = f 58 - f 220 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = sel (f 60 < f 221) (f 40) (f 60) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 223 = f 40 - f 222 ∧ f 224 = sel (f 60 < f 219) (f 60) (f 223) ∧ f 225 = sel (f 60 < f 218) (f 224) (f 60) ∧ f 226 = f 76 - f 59 ∧ f 227 = sel (f 60 < f 226) (f 40) (f 60) ∧ f 228 = f 40 - f 227 ∧ f 229 = f 79 - f 2 ∧ f 230 = f 59 - f 229 ∧ f 231 = sel (f 60 < f 230) (f 60) (f 228) ∧ f 232 = sel (f 60 < f 225) (f 231) (f 60) ∧ f 233 = |f 0| ∧ f 234 = |f 1| ∧ f 235 = f 233 + f 234 ∧ f 236 = |f 2| ∧ f 237 = f 235 + f 236 ∧ f 238 = |f 3| ∧ f 239 = f 237 + f 238 ∧ f 240 = |f 6| ∧ f 241 = f 239 + f 240 ∧ f 242 = |f 7| ∧ f 243 = f 241 + f 242 ∧ f 244 = |f 8| ∧ f 245 = f 243 + f 244 ∧ f 246 = |f 9| ∧ f 247 = f 245 + f 246 ∧ True := (k8 E).1
theorem r223 (E : Eqs s u f) : f 223 = f 40 - f 222 := (S8 E).1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 60 < f 219) (f 60) (f 223) := (S8 E).2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 60 < f 218) (f 224) (f 60) := (S8 E).2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 76 - f 59 := (S8 E).2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = sel (f 60 < f 226) (f 40) (f 60) := (S8 E).2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 40 - f 227 := (S8 E).2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 79 - f 2 := (S8 E).2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 59 - f 229 := (S8 E).2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = sel (f 60 < f 230) (f 60) (f 228) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = sel (f 60 < f 225) (f 231) (f 60) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = |f 0| := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = |f 1| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 233 + f 234 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = |f 2| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 235 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = |f 3| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 237 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = |f 6| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 239 + f 240 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = |f 7| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = f 241 + f 242 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = |f 8| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = f 243 + f 244 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r246 (E : Eqs s u f) : f 246 = |f 9| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = f 245 + f 246 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 248 = |f 10| ∧ f 249 = f 247 + f 248 ∧ f 250 = |f 11| ∧ f 251 = f 249 + f 250 ∧ f 252 = |f 12| ∧ f 253 = f 251 + f 252 ∧ f 254 = |f 13| ∧ f 255 = f 253 + f 254 ∧ f 256 = |f 14| ∧ f 257 = f 255 + f 256 ∧ f 258 = |f 15| ∧ f 259 = f 257 + f 258 ∧ f 260 = |f 16| ∧ f 261 = f 259 + f 260 ∧ f 262 = |f 17| ∧ f 263 = f 261 + f 262 ∧ f 264 = |f 18| ∧ f 265 = f 263 + f 264 ∧ f 266 = |f 19| ∧ f 267 = f 265 + f 266 ∧ f 268 = |f 20| ∧ f 269 = f 267 + f 268 ∧ f 270 = |f 21| ∧ f 271 = f 269 + f 270 ∧ f 272 = |f 22| ∧ True := (k9 E).1
theorem r248 (E : Eqs s u f) : f 248 = |f 10| := (S9 E).1
theorem r249 (E : Eqs s u f) : f 249 = f 247 + f 248 := (S9 E).2.1
theorem r250 (E : Eqs s u f) : f 250 = |f 11| := (S9 E).2.2.1
theorem r251 (E : Eqs s u f) : f 251 = f 249 + f 250 := (S9 E).2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = |f 12| := (S9 E).2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = f 251 + f 252 := (S9 E).2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = |f 13| := (S9 E).2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = f 253 + f 254 := (S9 E).2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = |f 14| := (S9 E).2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = f 255 + f 256 := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = |f 15| := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = f 257 + f 258 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = |f 16| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = f 259 + f 260 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = |f 17| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = f 261 + f 262 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = |f 18| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = f 263 + f 264 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = |f 19| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = f 265 + f 266 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = |f 20| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = f 267 + f 268 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r270 (E : Eqs s u f) : f 270 = |f 21| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r271 (E : Eqs s u f) : f 271 = f 269 + f 270 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r272 (E : Eqs s u f) : f 272 = |f 22| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 273 = f 271 + f 272 ∧ f 274 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 275 = f 274 - f 273 ∧ f 276 = sel (f 60 < f 275) (f 40) (f 60) ∧ f 277 = -f 6 ∧ f 278 = sel (f 60 < f 277) (f 60) (f 276) ∧ f 279 = sel (f 60 < f 6) (f 60) (f 278) ∧ f 280 = sel (f 60 < f 279) (f 232) (f 60) ∧ f 281 = sel (f 60 < f 280) (f 49) (f 0) ∧ f 282 = f 1 + f 58 ∧ f 283 = sel (f 60 < f 280) (f 282) (f 1) ∧ f 284 = f 2 + f 59 ∧ f 285 = sel (f 60 < f 280) (f 284) (f 2) ∧ f 286 = f 13 - f 282 ∧ f 287 = sel (f 60 < f 286) (f 3) (f 40) ∧ f 288 = sel (f 60 < f 280) (f 287) (f 3) ∧ f 289 = f 36 * f 51 ∧ f 290 = f 28 + f 289 ∧ f 291 = sel (f 60 < f 280) (f 290) (f 4) ∧ f 292 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 293 = f 290 * f 292 ∧ f 294 = (f 24)⁻¹ ∧ f 295 = f 293 * f 294 ∧ f 296 = sel (f 60 < f 280) (f 295) (f 5) ∧ f 297 = sel (f 60 < f 280) (f 60) (f 40) ∧ True := (k10 E).1
theorem r273 (E : Eqs s u f) : f 273 = f 271 + f 272 := (S10 E).1
theorem r274 (E : Eqs s u f) : f 274 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S10 E).2.1
theorem r275 (E : Eqs s u f) : f 275 = f 274 - f 273 := (S10 E).2.2.1
theorem r276 (E : Eqs s u f) : f 276 = sel (f 60 < f 275) (f 40) (f 60) := (S10 E).2.2.2.1
theorem r277 (E : Eqs s u f) : f 277 = -f 6 := (S10 E).2.2.2.2.1
theorem r278 (E : Eqs s u f) : f 278 = sel (f 60 < f 277) (f 60) (f 276) := (S10 E).2.2.2.2.2.1
theorem r279 (E : Eqs s u f) : f 279 = sel (f 60 < f 6) (f 60) (f 278) := (S10 E).2.2.2.2.2.2.1
theorem r280 (E : Eqs s u f) : f 280 = sel (f 60 < f 279) (f 232) (f 60) := (S10 E).2.2.2.2.2.2.2.1
theorem r281 (E : Eqs s u f) : f 281 = sel (f 60 < f 280) (f 49) (f 0) := (S10 E).2.2.2.2.2.2.2.2.1
theorem r282 (E : Eqs s u f) : f 282 = f 1 + f 58 := (S10 E).2.2.2.2.2.2.2.2.2.1
theorem r283 (E : Eqs s u f) : f 283 = sel (f 60 < f 280) (f 282) (f 1) := (S10 E).2.2.2.2.2.2.2.2.2.2.1
theorem r284 (E : Eqs s u f) : f 284 = f 2 + f 59 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r285 (E : Eqs s u f) : f 285 = sel (f 60 < f 280) (f 284) (f 2) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r286 (E : Eqs s u f) : f 286 = f 13 - f 282 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r287 (E : Eqs s u f) : f 287 = sel (f 60 < f 286) (f 3) (f 40) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r288 (E : Eqs s u f) : f 288 = sel (f 60 < f 280) (f 287) (f 3) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r289 (E : Eqs s u f) : f 289 = f 36 * f 51 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r290 (E : Eqs s u f) : f 290 = f 28 + f 289 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r291 (E : Eqs s u f) : f 291 = sel (f 60 < f 280) (f 290) (f 4) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r292 (E : Eqs s u f) : f 292 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r293 (E : Eqs s u f) : f 293 = f 290 * f 292 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r294 (E : Eqs s u f) : f 294 = (f 24)⁻¹ := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r295 (E : Eqs s u f) : f 295 = f 293 * f 294 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r296 (E : Eqs s u f) : f 296 = sel (f 60 < f 280) (f 295) (f 5) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r297 (E : Eqs s u f) : f 297 = sel (f 60 < f 280) (f 60) (f 40) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S11 (E : Eqs s u f) : f 298 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 299 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 300 = (((1080863910568919) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 301 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ f 302 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 303 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 304 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 305 = (((-3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 306 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ True := a11 E
theorem r298 (E : Eqs s u f) : f 298 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S11 E).1
theorem r299 (E : Eqs s u f) : f 299 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S11 E).2.1
theorem r300 (E : Eqs s u f) : f 300 = (((1080863910568919) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S11 E).2.2.1
theorem r301 (E : Eqs s u f) : f 301 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S11 E).2.2.2.1
theorem r302 (E : Eqs s u f) : f 302 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S11 E).2.2.2.2.1
theorem r303 (E : Eqs s u f) : f 303 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S11 E).2.2.2.2.2.1
theorem r304 (E : Eqs s u f) : f 304 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S11 E).2.2.2.2.2.2.1
theorem r305 (E : Eqs s u f) : f 305 = (((-3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S11 E).2.2.2.2.2.2.2.1
theorem r306 (E : Eqs s u f) : f 306 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S11 E).2.2.2.2.2.2.2.2.1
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
theorem l17 (E : Eqs s u f) : f 17 = (u 10) := E.input 10 (by decide)
theorem l18 (E : Eqs s u f) : f 18 = (u 11) := E.input 11 (by decide)
theorem l19 (E : Eqs s u f) : f 19 = (u 12) := E.input 12 (by decide)
theorem l20 (E : Eqs s u f) : f 20 = (u 13) := E.input 13 (by decide)
theorem l21 (E : Eqs s u f) : f 21 = (u 14) := E.input 14 (by decide)
theorem l22 (E : Eqs s u f) : f 22 = (u 15) := E.input 15 (by decide)
theorem n23 (E : Eqs s u f) : f 23 = (981/100:ℝ) := lit_of (r23 E) (by norm_num)
theorem n40 (E : Eqs s u f) : f 40 = (1:ℝ) := lit_of (r40 E) (by norm_num)
theorem n43 (E : Eqs s u f) : f 43 = (1/2:ℝ) := lit_of (r43 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (0:ℝ) := lit_of (r60 E) (by norm_num)
theorem n64 (E : Eqs s u f) : f 64 = (45:ℝ) := lit_of (r64 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (270:ℝ) := lit_of (r67 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (355:ℝ) := lit_of (r71 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (-1000000:ℝ) := lit_of (r75 E) (by norm_num)
theorem n79 (E : Eqs s u f) : f 79 = (10000000:ℝ) := lit_of (r79 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (10:ℝ) := lit_of (r89 E) (by norm_num)
theorem n93 (E : Eqs s u f) : f 93 = (10000:ℝ) := lit_of (r93 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (3/10:ℝ) := lit_of (r100 E) (by norm_num)
theorem n104 (E : Eqs s u f) : f 104 = (1/500:ℝ) := lit_of (r104 E) (by norm_num)
theorem n108 (E : Eqs s u f) : f 108 = (3/100:ℝ) := lit_of (r108 E) (by norm_num)
theorem n115 (E : Eqs s u f) : f 115 = (1/5000:ℝ) := lit_of (r115 E) (by norm_num)
theorem n119 (E : Eqs s u f) : f 119 = (290:ℝ) := lit_of (r119 E) (by norm_num)
theorem n123 (E : Eqs s u f) : f 123 = (325:ℝ) := lit_of (r123 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (305:ℝ) := lit_of (r133 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (340:ℝ) := lit_of (r137 E) (by norm_num)
theorem n141 (E : Eqs s u f) : f 141 = (100:ℝ) := lit_of (r141 E) (by norm_num)
theorem n145 (E : Eqs s u f) : f 145 = (100000:ℝ) := lit_of (r145 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (500:ℝ) := lit_of (r152 E) (by norm_num)
theorem n162 (E : Eqs s u f) : f 162 = (1/10:ℝ) := lit_of (r162 E) (by norm_num)
theorem n172 (E : Eqs s u f) : f 172 = (2/25:ℝ) := lit_of (r172 E) (by norm_num)
theorem n179 (E : Eqs s u f) : f 179 = (20:ℝ) := lit_of (r179 E) (by norm_num)
theorem n183 (E : Eqs s u f) : f 183 = (1/1000:ℝ) := lit_of (r183 E) (by norm_num)
theorem n187 (E : Eqs s u f) : f 187 = (2:ℝ) := lit_of (r187 E) (by norm_num)
theorem n191 (E : Eqs s u f) : f 191 = (5000:ℝ) := lit_of (r191 E) (by norm_num)
theorem n192 (E : Eqs s u f) : f 192 = (-5000:ℝ) := lit_of (r192 E) (by norm_num)
theorem n199 (E : Eqs s u f) : f 199 = (1/5:ℝ) := lit_of (r199 E) (by norm_num)
theorem n200 (E : Eqs s u f) : f 200 = (-1/5:ℝ) := lit_of (r200 E) (by norm_num)
theorem n274 (E : Eqs s u f) : f 274 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r274 E) (by norm_num)
theorem n292 (E : Eqs s u f) : f 292 = (1000:ℝ) := lit_of (r292 E) (by norm_num)
theorem n298 (E : Eqs s u f) : f 298 = (5404319552844595/18014398509481984:ℝ) := lit_of (r298 E) (by norm_num)
theorem n299 (E : Eqs s u f) : f 299 = (1152921504606847/576460752303423488:ℝ) := lit_of (r299 E) (by norm_num)
theorem n300 (E : Eqs s u f) : f 300 = (1080863910568919/36028797018963968:ℝ) := lit_of (r300 E) (by norm_num)
theorem n301 (E : Eqs s u f) : f 301 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r301 E) (by norm_num)
theorem n302 (E : Eqs s u f) : f 302 = (3602879701896397/36028797018963968:ℝ) := lit_of (r302 E) (by norm_num)
theorem n303 (E : Eqs s u f) : f 303 = (5764607523034235/72057594037927936:ℝ) := lit_of (r303 E) (by norm_num)
theorem n304 (E : Eqs s u f) : f 304 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r304 E) (by norm_num)
theorem n305 (E : Eqs s u f) : f 305 = (-3602879701896397/18014398509481984:ℝ) := lit_of (r305 E) (by norm_num)
theorem n306 (E : Eqs s u f) : f 306 = (3602879701896397/18014398509481984:ℝ) := lit_of (r306 E) (by norm_num)
def P62 (f : ℕ → ℝ) : Prop := (f 60 < f 61)
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_if (r62 E) (n40 E) (n60 E) Iff.rfl
def P63 (f : ℕ → ℝ) : Prop := ¬P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_not (r63 E) (n40 E) (b62 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 65) ∧ P63 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n60 E) (b63 E)
def P69 (f : ℕ → ℝ) : Prop := (f 60 < f 68)
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_if (r69 E) (n40 E) (n60 E) Iff.rfl
def P70 (f : ℕ → ℝ) : Prop := ¬P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_not (r70 E) (n40 E) (b69 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 72) ∧ P70 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n60 E) (b70 E)
def P74 (f : ℕ → ℝ) : Prop := P66 f ∧ P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and (r74 E) ((gt_zero (n60 E) rfl).trans (says_pos (b66 E))) (b73 E) (n60 E)
def P77 (f : ℕ → ℝ) : Prop := (f 60 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n40 E) (n60 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n40 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 80) ∧ P78 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n60 E) (b78 E)
def P82 (f : ℕ → ℝ) : Prop := P74 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n60 E) rfl).trans (says_pos (b74 E))) (b81 E) (n60 E)
def P84 (f : ℕ → ℝ) : Prop := (f 60 < f 83)
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_if (r84 E) (n40 E) (n60 E) Iff.rfl
def P85 (f : ℕ → ℝ) : Prop := ¬P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_not (r85 E) (n40 E) (b84 E)
def P87 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 86) ∧ P85 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and_not (r87 E) Iff.rfl (n60 E) (b85 E)
def P88 (f : ℕ → ℝ) : Prop := P82 f ∧ P87 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and (r88 E) ((gt_zero (n60 E) rfl).trans (says_pos (b82 E))) (b87 E) (n60 E)
def P91 (f : ℕ → ℝ) : Prop := (f 60 < f 90)
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_if (r91 E) (n40 E) (n60 E) Iff.rfl
def P92 (f : ℕ → ℝ) : Prop := ¬P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_not (r92 E) (n40 E) (b91 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 94) ∧ P92 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n60 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := P88 f ∧ P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and (r96 E) ((gt_zero (n60 E) rfl).trans (says_pos (b88 E))) (b95 E) (n60 E)
def P98 (f : ℕ → ℝ) : Prop := (f 60 < f 97)
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_if (r98 E) (n40 E) (n60 E) Iff.rfl
def P99 (f : ℕ → ℝ) : Prop := ¬P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_not (r99 E) (n40 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 101) ∧ P99 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n60 E) (b99 E)
def P103 (f : ℕ → ℝ) : Prop := P96 f ∧ P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and (r103 E) ((gt_zero (n60 E) rfl).trans (says_pos (b96 E))) (b102 E) (n60 E)
def P106 (f : ℕ → ℝ) : Prop := (f 60 < f 105)
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_if (r106 E) (n40 E) (n60 E) Iff.rfl
def P107 (f : ℕ → ℝ) : Prop := ¬P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_not (r107 E) (n40 E) (b106 E)
def P110 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 109) ∧ P107 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_and_not (r110 E) Iff.rfl (n60 E) (b107 E)
def P111 (f : ℕ → ℝ) : Prop := P103 f ∧ P110 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and (r111 E) ((gt_zero (n60 E) rfl).trans (says_pos (b103 E))) (b110 E) (n60 E)
def P113 (f : ℕ → ℝ) : Prop := (f 60 < f 112)
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_if (r113 E) (n40 E) (n60 E) Iff.rfl
def P114 (f : ℕ → ℝ) : Prop := ¬P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_not (r114 E) (n40 E) (b113 E)
def P117 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 116) ∧ P114 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_and_not (r117 E) Iff.rfl (n60 E) (b114 E)
def P118 (f : ℕ → ℝ) : Prop := P111 f ∧ P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and (r118 E) ((gt_zero (n60 E) rfl).trans (says_pos (b111 E))) (b117 E) (n60 E)
def P121 (f : ℕ → ℝ) : Prop := (f 60 < f 120)
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_if (r121 E) (n40 E) (n60 E) Iff.rfl
def P122 (f : ℕ → ℝ) : Prop := ¬P121 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_not (r122 E) (n40 E) (b121 E)
def P125 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 124) ∧ P122 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and_not (r125 E) Iff.rfl (n60 E) (b122 E)
def P126 (f : ℕ → ℝ) : Prop := P118 f ∧ P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and (r126 E) ((gt_zero (n60 E) rfl).trans (says_pos (b118 E))) (b125 E) (n60 E)
def P128 (f : ℕ → ℝ) : Prop := (f 60 < f 127)
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_if (r128 E) (n40 E) (n60 E) Iff.rfl
def P129 (f : ℕ → ℝ) : Prop := ¬P128 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_not (r129 E) (n40 E) (b128 E)
def P131 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 130) ∧ P129 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and_not (r131 E) Iff.rfl (n60 E) (b129 E)
def P132 (f : ℕ → ℝ) : Prop := P126 f ∧ P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and (r132 E) ((gt_zero (n60 E) rfl).trans (says_pos (b126 E))) (b131 E) (n60 E)
def P135 (f : ℕ → ℝ) : Prop := (f 60 < f 134)
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_if (r135 E) (n40 E) (n60 E) Iff.rfl
def P136 (f : ℕ → ℝ) : Prop := ¬P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_not (r136 E) (n40 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 138) ∧ P136 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and_not (r139 E) Iff.rfl (n60 E) (b136 E)
def P140 (f : ℕ → ℝ) : Prop := P132 f ∧ P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and (r140 E) ((gt_zero (n60 E) rfl).trans (says_pos (b132 E))) (b139 E) (n60 E)
def P143 (f : ℕ → ℝ) : Prop := (f 60 < f 142)
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_if (r143 E) (n40 E) (n60 E) Iff.rfl
def P144 (f : ℕ → ℝ) : Prop := ¬P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_not (r144 E) (n40 E) (b143 E)
def P147 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 146) ∧ P144 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and_not (r147 E) Iff.rfl (n60 E) (b144 E)
def P148 (f : ℕ → ℝ) : Prop := P140 f ∧ P147 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and (r148 E) ((gt_zero (n60 E) rfl).trans (says_pos (b140 E))) (b147 E) (n60 E)
def P150 (f : ℕ → ℝ) : Prop := (f 60 < f 149)
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_if (r150 E) (n40 E) (n60 E) Iff.rfl
def P151 (f : ℕ → ℝ) : Prop := ¬P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_not (r151 E) (n40 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 153) ∧ P151 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and_not (r154 E) Iff.rfl (n60 E) (b151 E)
def P155 (f : ℕ → ℝ) : Prop := P148 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n60 E) rfl).trans (says_pos (b148 E))) (b154 E) (n60 E)
def P157 (f : ℕ → ℝ) : Prop := (f 60 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n40 E) (n60 E) Iff.rfl
def P158 (f : ℕ → ℝ) : Prop := ¬P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_not (r158 E) (n40 E) (b157 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 159) ∧ P158 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n60 E) (b158 E)
def P161 (f : ℕ → ℝ) : Prop := P155 f ∧ P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n60 E) rfl).trans (says_pos (b155 E))) (b160 E) (n60 E)
def P164 (f : ℕ → ℝ) : Prop := (f 60 < f 163)
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_if (r164 E) (n40 E) (n60 E) Iff.rfl
def P165 (f : ℕ → ℝ) : Prop := ¬P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_not (r165 E) (n40 E) (b164 E)
def P167 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 166) ∧ P165 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_and_not (r167 E) Iff.rfl (n60 E) (b165 E)
def P168 (f : ℕ → ℝ) : Prop := P161 f ∧ P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and (r168 E) ((gt_zero (n60 E) rfl).trans (says_pos (b161 E))) (b167 E) (n60 E)
def P170 (f : ℕ → ℝ) : Prop := (f 60 < f 169)
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_if (r170 E) (n40 E) (n60 E) Iff.rfl
def P171 (f : ℕ → ℝ) : Prop := ¬P170 f
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_not (r171 E) (n40 E) (b170 E)
def P174 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 173) ∧ P171 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_and_not (r174 E) Iff.rfl (n60 E) (b171 E)
def P175 (f : ℕ → ℝ) : Prop := P168 f ∧ P174 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and (r175 E) ((gt_zero (n60 E) rfl).trans (says_pos (b168 E))) (b174 E) (n60 E)
def P177 (f : ℕ → ℝ) : Prop := (f 60 < f 176)
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_if (r177 E) (n40 E) (n60 E) Iff.rfl
def P178 (f : ℕ → ℝ) : Prop := ¬P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_not (r178 E) (n40 E) (b177 E)
def P181 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 180) ∧ P178 f
theorem b181 (E : Eqs s u f) : Says (f 181) (P181 f) := says_and_not (r181 E) Iff.rfl (n60 E) (b178 E)
def P182 (f : ℕ → ℝ) : Prop := P175 f ∧ P181 f
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_and (r182 E) ((gt_zero (n60 E) rfl).trans (says_pos (b175 E))) (b181 E) (n60 E)
def P185 (f : ℕ → ℝ) : Prop := (f 60 < f 184)
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_if (r185 E) (n40 E) (n60 E) Iff.rfl
def P186 (f : ℕ → ℝ) : Prop := ¬P185 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_not (r186 E) (n40 E) (b185 E)
def P189 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 188) ∧ P186 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_and_not (r189 E) Iff.rfl (n60 E) (b186 E)
def P190 (f : ℕ → ℝ) : Prop := P182 f ∧ P189 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_and (r190 E) ((gt_zero (n60 E) rfl).trans (says_pos (b182 E))) (b189 E) (n60 E)
def P194 (f : ℕ → ℝ) : Prop := (f 60 < f 193)
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_if (r194 E) (n40 E) (n60 E) Iff.rfl
def P195 (f : ℕ → ℝ) : Prop := ¬P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_not (r195 E) (n40 E) (b194 E)
def P197 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 196) ∧ P195 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_and_not (r197 E) Iff.rfl (n60 E) (b195 E)
def P198 (f : ℕ → ℝ) : Prop := P190 f ∧ P197 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_and (r198 E) ((gt_zero (n60 E) rfl).trans (says_pos (b190 E))) (b197 E) (n60 E)
def P202 (f : ℕ → ℝ) : Prop := (f 60 < f 201)
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_if (r202 E) (n40 E) (n60 E) Iff.rfl
def P203 (f : ℕ → ℝ) : Prop := ¬P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_not (r203 E) (n40 E) (b202 E)
def P205 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 204) ∧ P203 f
theorem b205 (E : Eqs s u f) : Says (f 205) (P205 f) := says_and_not (r205 E) Iff.rfl (n60 E) (b203 E)
def P206 (f : ℕ → ℝ) : Prop := P198 f ∧ P205 f
theorem b206 (E : Eqs s u f) : Says (f 206) (P206 f) := says_and (r206 E) ((gt_zero (n60 E) rfl).trans (says_pos (b198 E))) (b205 E) (n60 E)
def P208 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 207) ∧ P206 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_and_not (r208 E) Iff.rfl (n60 E) (b206 E)
def P211 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 210) ∧ P208 f
theorem b211 (E : Eqs s u f) : Says (f 211) (P211 f) := says_and_not (r211 E) Iff.rfl (n60 E) (b208 E)
def P215 (f : ℕ → ℝ) : Prop := (f 60 < f 214)
theorem b215 (E : Eqs s u f) : Says (f 215) (P215 f) := says_if (r215 E) (n40 E) (n60 E) Iff.rfl
def P216 (f : ℕ → ℝ) : Prop := ¬P215 f
theorem b216 (E : Eqs s u f) : Says (f 216) (P216 f) := says_not (r216 E) (n40 E) (b215 E)
def P217 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 212) ∧ P216 f
theorem b217 (E : Eqs s u f) : Says (f 217) (P217 f) := says_and_not (r217 E) Iff.rfl (n60 E) (b216 E)
def P218 (f : ℕ → ℝ) : Prop := P211 f ∧ P217 f
theorem b218 (E : Eqs s u f) : Says (f 218) (P218 f) := says_and (r218 E) ((gt_zero (n60 E) rfl).trans (says_pos (b211 E))) (b217 E) (n60 E)
def P222 (f : ℕ → ℝ) : Prop := (f 60 < f 221)
theorem b222 (E : Eqs s u f) : Says (f 222) (P222 f) := says_if (r222 E) (n40 E) (n60 E) Iff.rfl
def P223 (f : ℕ → ℝ) : Prop := ¬P222 f
theorem b223 (E : Eqs s u f) : Says (f 223) (P223 f) := says_not (r223 E) (n40 E) (b222 E)
def P224 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 219) ∧ P223 f
theorem b224 (E : Eqs s u f) : Says (f 224) (P224 f) := says_and_not (r224 E) Iff.rfl (n60 E) (b223 E)
def P225 (f : ℕ → ℝ) : Prop := P218 f ∧ P224 f
theorem b225 (E : Eqs s u f) : Says (f 225) (P225 f) := says_and (r225 E) ((gt_zero (n60 E) rfl).trans (says_pos (b218 E))) (b224 E) (n60 E)
def P227 (f : ℕ → ℝ) : Prop := (f 60 < f 226)
theorem b227 (E : Eqs s u f) : Says (f 227) (P227 f) := says_if (r227 E) (n40 E) (n60 E) Iff.rfl
def P228 (f : ℕ → ℝ) : Prop := ¬P227 f
theorem b228 (E : Eqs s u f) : Says (f 228) (P228 f) := says_not (r228 E) (n40 E) (b227 E)
def P231 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 230) ∧ P228 f
theorem b231 (E : Eqs s u f) : Says (f 231) (P231 f) := says_and_not (r231 E) Iff.rfl (n60 E) (b228 E)
def P232 (f : ℕ → ℝ) : Prop := P225 f ∧ P231 f
theorem b232 (E : Eqs s u f) : Says (f 232) (P232 f) := says_and (r232 E) ((gt_zero (n60 E) rfl).trans (says_pos (b225 E))) (b231 E) (n60 E)
def P276 (f : ℕ → ℝ) : Prop := (f 60 < f 275)
theorem b276 (E : Eqs s u f) : Says (f 276) (P276 f) := says_if (r276 E) (n40 E) (n60 E) Iff.rfl
def P278 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 277) ∧ P276 f
theorem b278 (E : Eqs s u f) : Says (f 278) (P278 f) := says_and_not (r278 E) Iff.rfl (n60 E) (b276 E)
def P279 (f : ℕ → ℝ) : Prop := ¬(f 60 < f 6) ∧ P278 f
theorem b279 (E : Eqs s u f) : Says (f 279) (P279 f) := says_and_not (r279 E) Iff.rfl (n60 E) (b278 E)
def P280 (f : ℕ → ℝ) : Prop := P279 f ∧ P232 f
theorem b280 (E : Eqs s u f) : Says (f 280) (P280 f) := says_and (r280 E) ((gt_zero (n60 E) rfl).trans (says_pos (b279 E))) (b232 E) (n60 E)
def P297 (f : ℕ → ℝ) : Prop := ¬P280 f
theorem b297 (E : Eqs s u f) : Says (f 297) (P297 f) := says_unless (r297 E) (n60 E) (n40 E) ((gt_zero (n60 E) rfl).trans (says_pos (b280 E)))
noncomputable def p61 (s u : ℕ → ℝ) : ℝ := (-(s 0))
theorem t61 (E : Eqs s u f) : f 61 = (p61 s u) := (neg_of (r61 E) (l0 E))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 60 < f 61) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((t61 E).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 60 < f 65) ↔ ((s 0) ≤ (45:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r65 E) (l0 E) (n64 E))))
noncomputable def p68 (s u : ℕ → ℝ) : ℝ := ((270:ℝ) - (s 1))
theorem t68 (E : Eqs s u f) : f 68 = (p68 s u) := (sub_of (r68 E) (n67 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 60 < f 68) ↔ ((270:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (t68 E)))
theorem g3 (E : Eqs s u f) : ¬(f 60 < f 72) ↔ ((s 1) ≤ (355:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r72 E) (l1 E) (n71 E))))
noncomputable def p76 (s u : ℕ → ℝ) : ℝ := ((-1000000:ℝ) - (s 2))
theorem t76 (E : Eqs s u f) : f 76 = (p76 s u) := (sub_of (r76 E) (n75 E) (l2 E))
theorem g4 (E : Eqs s u f) : ¬(f 60 < f 76) ↔ ((-1000000:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (t76 E)))
theorem g5 (E : Eqs s u f) : ¬(f 60 < f 80) ↔ ((s 2) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r80 E) (l2 E) (n79 E))))
theorem g6 (E : Eqs s u f) : ¬(f 60 < f 83) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((neg_of (r83 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 60 < f 86) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r86 E) (l3 E) (n40 E))))
theorem g8 (E : Eqs s u f) : ¬(f 60 < f 90) ↔ ((10:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r90 E) (n89 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 60 < f 94) ↔ ((u 0) ≤ (10000:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r94 E) (l7 E) (n93 E))))
theorem g10 (E : Eqs s u f) : ¬(f 60 < f 97) ↔ ((0:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((neg_of (r97 E) (l8 E)).trans (e0 (u 1)))))
theorem g11 (E : Eqs s u f) : ¬(f 60 < f 101) ↔ ((u 1) ≤ (3/10:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r101 E) (l8 E) (n100 E))))
theorem g12 (E : Eqs s u f) : ¬(f 60 < f 105) ↔ ((1/500:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r105 E) (n104 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 60 < f 109) ↔ ((u 2) ≤ (3/100:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r109 E) (l9 E) (n108 E))))
theorem g14 (E : Eqs s u f) : ¬(f 60 < f 112) ↔ ((0:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((neg_of (r112 E) (l10 E)).trans (e0 (u 3)))))
theorem g15 (E : Eqs s u f) : ¬(f 60 < f 116) ↔ ((u 3) ≤ (1/5000:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r116 E) (l10 E) (n115 E))))
theorem g16 (E : Eqs s u f) : ¬(f 60 < f 120) ↔ ((290:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r120 E) (n119 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 60 < f 124) ↔ ((u 4) ≤ (325:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r124 E) (l11 E) (n123 E))))
theorem g18 (E : Eqs s u f) : ¬(f 60 < f 127) ↔ ((270:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r127 E) (n67 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 60 < f 130) ↔ ((u 5) ≤ (325:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r130 E) (l12 E) (n123 E))))
theorem g20 (E : Eqs s u f) : ¬(f 60 < f 134) ↔ ((305:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r134 E) (n133 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 60 < f 138) ↔ ((u 6) ≤ (340:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r138 E) (l13 E) (n137 E))))
theorem g22 (E : Eqs s u f) : ¬(f 60 < f 142) ↔ ((100:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r142 E) (n141 E) (l14 E))))
theorem g23 (E : Eqs s u f) : ¬(f 60 < f 146) ↔ ((u 7) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r146 E) (l14 E) (n145 E))))
theorem g24 (E : Eqs s u f) : ¬(f 60 < f 149) ↔ ((1/2:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r149 E) (n43 E) (l15 E))))
theorem g25 (E : Eqs s u f) : ¬(f 60 < f 153) ↔ ((u 8) ≤ (500:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r153 E) (l15 E) (n152 E))))
theorem g26 (E : Eqs s u f) : ¬(f 60 < f 156) ↔ ((0:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((neg_of (r156 E) (l16 E)).trans (e0 (u 9)))))
theorem g27 (E : Eqs s u f) : ¬(f 60 < f 159) ↔ ((u 9) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r159 E) (l16 E) (n145 E))))
theorem g28 (E : Eqs s u f) : ¬(f 60 < f 163) ↔ ((1/10:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r163 E) (n162 E) (l17 E))))
theorem g29 (E : Eqs s u f) : ¬(f 60 < f 166) ↔ ((u 10) ≤ (1:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r166 E) (l17 E) (n40 E))))
theorem g30 (E : Eqs s u f) : ¬(f 60 < f 169) ↔ ((0:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((neg_of (r169 E) (l18 E)).trans (e0 (u 11)))))
theorem g31 (E : Eqs s u f) : ¬(f 60 < f 173) ↔ ((u 11) ≤ (2/25:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r173 E) (l18 E) (n172 E))))
theorem g32 (E : Eqs s u f) : ¬(f 60 < f 176) ↔ ((1:ℝ) ≤ (u 12)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r176 E) (n40 E) (l19 E))))
theorem g33 (E : Eqs s u f) : ¬(f 60 < f 180) ↔ ((u 12) ≤ (20:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r180 E) (l19 E) (n179 E))))
theorem g34 (E : Eqs s u f) : ¬(f 60 < f 184) ↔ ((1/1000:ℝ) ≤ (u 13)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r184 E) (n183 E) (l20 E))))
theorem g35 (E : Eqs s u f) : ¬(f 60 < f 188) ↔ ((u 13) ≤ (2:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r188 E) (l20 E) (n187 E))))
theorem g36 (E : Eqs s u f) : ¬(f 60 < f 193) ↔ ((-5000:ℝ) ≤ (u 14)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r193 E) (n192 E) (l21 E))))
theorem g37 (E : Eqs s u f) : ¬(f 60 < f 196) ↔ ((u 14) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r196 E) (l21 E) (n191 E))))
theorem g38 (E : Eqs s u f) : ¬(f 60 < f 201) ↔ ((-1/5:ℝ) ≤ (u 15)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r201 E) (n200 E) (l22 E))))
theorem g39 (E : Eqs s u f) : ¬(f 60 < f 204) ↔ ((u 15) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r204 E) (l22 E) (n199 E))))
theorem g40 (E : Eqs s u f) : ¬(f 60 < f 277) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((neg_of (r277 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g41 (E : Eqs s u f) : ¬(f 60 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem t27 (E : Eqs s u f) : f 27 = (c1 s u) := (sub_of (r27 E) (l9 E) (mul_of (r26 E) (l10 E) (sub_of (r25 E) (l1 E) (l11 E))))
theorem g42 (E : Eqs s u f) : ¬(f 60 < f 207) ↔ ((1/1000:ℝ) ≤ (c1 s u)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r207 E) (n183 E) (t27 E))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g43 (E : Eqs s u f) : ¬(f 60 < f 210) ↔ (((u 13) * (u 8)) ≤ (u 7)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((sub_of (r210 E) (mul_of (r209 E) (l15 E) (l20 E)) (l14 E)).trans (e2 (u 8) (u 13) (u 7)))))
noncomputable def p24 (s u : ℕ → ℝ) : ℝ := ((u 0) * (981/100:ℝ))
theorem t24 (E : Eqs s u f) : f 24 = (p24 s u) := (mul_of (r24 E) (l7 E) (n23 E))
theorem t28 (E : Eqs s u f) : f 28 = (c2 s u) := (mul_of (r28 E) (t24 E) (t27 E))
theorem e3 (x0 x1 : ℝ) : (x0 * (x1 * (981/100:ℝ))) = ((x1 * (981/100:ℝ)) * x0) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c4 s u) := ((mul_of (r30 E) (l22 E) (t24 E)).trans (e3 (u 15) (u 0)))
noncomputable def p34 (s u : ℕ → ℝ) : ℝ := ((u 11) * ((u 12)⁻¹))
theorem t34 (E : Eqs s u f) : f 34 = (p34 s u) := (mul_of (r34 E) (l18 E) (rcp_of (r33 E) (l19 E)))
theorem e4 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) * ((x2 * (x3⁻¹)) * (x2 * (x3⁻¹)))) = ((x0 * x1) * ((x2 / x3) ^ 2)) := by field_identity
theorem t36 (E : Eqs s u f) : f 36 = (c3 s u) := ((mul_of (r36 E) (mul_of (r32 E) (l16 E) (l17 E)) (mul_of (r35 E) (t34 E) (t34 E))).trans (e4 (u 9) (u 10) (u 11) (u 12)))
theorem e5 (x0 x1 : ℝ) : (x0 * (x1 + (1:ℝ))) = (x0 * ((1:ℝ) + x1)) := by field_identity
theorem t42 (E : Eqs s u f) : f 42 = (c0 s u) := ((mul_of (r42 E) (l7 E) (add_of (r41 E) (l8 E) (n40 E))).trans (e5 (u 0) (u 1)))
theorem e6 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((x0 * (((x1 - x2) - x3) - (x4 * x5))) * ((x6 + (x5 * (x0 * (1/2:ℝ))))⁻¹)) = ((x0 * (((x1 - x2) - x3) - (x5 * x4))) / (x6 + (((1/2:ℝ) * x0) * x5))) := by field_identity
theorem t48 (E : Eqs s u f) : f 48 = (c5 s u) := ((mul_of (r48 E) (mul_of (r39 E) (l20 E) (sub_of (r38 E) (sub_of (r31 E) (sub_of (r29 E) (l21 E) (t28 E)) (t30 E)) (mul_of (r37 E) (l0 E) (t36 E)))) (rcp_of (r47 E) (add_of (r46 E) (t42 E) (mul_of (r45 E) (t36 E) (mul_of (r44 E) (l20 E) (n43 E)))))).trans (e6 (u 13) (u 14) (c2 s u) (c4 s u) (s 0) (c3 s u) (c0 s u)))
theorem e7 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g44 (E : Eqs s u f) : ¬(f 60 < f 212) ↔ (((0:ℝ) - (s 0)) ≤ (c5 s u)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff ((sub_of (r212 E) (t61 E) (t48 E)).trans (e7 (s 0) (c5 s u)))))
theorem g45 (E : Eqs s u f) : ¬(f 60 < f 214) ↔ ((c5 s u) ≤ ((45:ℝ) - (s 0))) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r214 E) (t48 E) (sub_of (r213 E) (n64 E) (l0 E)))))
theorem t51 (E : Eqs s u f) : f 51 = (c7 s u) := (add_of (r51 E) (l0 E) (mul_of (r50 E) (n43 E) (t48 E)))
theorem t52 (E : Eqs s u f) : f 52 = (c11 s u) := (mul_of (r52 E) (t28 E) (t51 E))
theorem t54 (E : Eqs s u f) : f 54 = (c12 s u) := (mul_of (r54 E) (l15 E) (sub_of (r53 E) (l1 E) (l12 E)))
theorem e8 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 - x2)) * (x3⁻¹)) = ((x0 * (x1 - x2)) / x3) := by field_identity
theorem t58 (E : Eqs s u f) : f 58 = (c13 s u) := ((mul_of (r58 E) (mul_of (r56 E) (l20 E) (sub_of (r55 E) (t52 E) (t54 E))) (rcp_of (r57 E) (l14 E))).trans (e8 (u 13) (c11 s u) (c12 s u) (u 7)))
theorem g46 (E : Eqs s u f) : ¬(f 60 < f 219) ↔ (((270:ℝ) - (s 1)) ≤ (c13 s u)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r219 E) (t68 E) (t58 E))))
theorem g47 (E : Eqs s u f) : ¬(f 60 < f 221) ↔ ((c13 s u) ≤ ((355:ℝ) - (s 1))) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r221 E) (t58 E) (sub_of (r220 E) (n71 E) (l1 E)))))
theorem t59 (E : Eqs s u f) : f 59 = (c15 s u) := (mul_of (r59 E) (l20 E) (t54 E))
theorem g48 (E : Eqs s u f) : ¬(f 60 < f 226) ↔ (((-1000000:ℝ) - (s 2)) ≤ (c15 s u)) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r226 E) (t76 E) (t59 E))))
theorem g49 (E : Eqs s u f) : ¬(f 60 < f 230) ↔ ((c15 s u) ≤ ((10000000:ℝ) - (s 2))) := ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r230 E) (t59 E) (sub_of (r229 E) (n79 E) (l2 E)))))
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (45:ℝ) := abs_le_of (r233 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (355:ℝ) := abs_le_of (r234 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (400:ℝ) := add_bound (r235 E) (m233 E h) (m234 E h) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (10000000:ℝ) := abs_le_of (r236 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (10000400:ℝ) := add_bound (r237 E) (m235 E h) (m236 E h) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (1:ℝ) := abs_le_of (r238 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (10000401:ℝ) := add_bound (r239 E) (m237 E h) (m238 E h) (by norm_num)
theorem m240 (E : Eqs s u f) (h : Valid s u) : f 240 ≤ (0:ℝ) := abs_le_of (r240 E) (l6 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m241 (E : Eqs s u f) (h : Valid s u) : f 241 ≤ (10000401:ℝ) := add_bound (r241 E) (m239 E h) (m240 E h) (by norm_num)
theorem m242 (E : Eqs s u f) (h : Valid s u) : f 242 ≤ (10000:ℝ) := abs_le_of (r242 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m243 (E : Eqs s u f) (h : Valid s u) : f 243 ≤ (10010401:ℝ) := add_bound (r243 E) (m241 E h) (m242 E h) (by norm_num)
theorem m244 (E : Eqs s u f) (h : Valid s u) : f 244 ≤ (3/10:ℝ) := abs_le_of (r244 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m245 (E : Eqs s u f) (h : Valid s u) : f 245 ≤ (100104013/10:ℝ) := add_bound (r245 E) (m243 E h) (m244 E h) (by norm_num)
theorem m246 (E : Eqs s u f) (h : Valid s u) : f 246 ≤ (3/100:ℝ) := abs_le_of (r246 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m247 (E : Eqs s u f) (h : Valid s u) : f 247 ≤ (1001040133/100:ℝ) := add_bound (r247 E) (m245 E h) (m246 E h) (by norm_num)
theorem m248 (E : Eqs s u f) (h : Valid s u) : f 248 ≤ (1/5000:ℝ) := abs_le_of (r248 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m249 (E : Eqs s u f) (h : Valid s u) : f 249 ≤ (50052006651/5000:ℝ) := add_bound (r249 E) (m247 E h) (m248 E h) (by norm_num)
theorem m250 (E : Eqs s u f) (h : Valid s u) : f 250 ≤ (325:ℝ) := abs_le_of (r250 E) (l11 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m251 (E : Eqs s u f) (h : Valid s u) : f 251 ≤ (50053631651/5000:ℝ) := add_bound (r251 E) (m249 E h) (m250 E h) (by norm_num)
theorem m252 (E : Eqs s u f) (h : Valid s u) : f 252 ≤ (325:ℝ) := abs_le_of (r252 E) (l12 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m253 (E : Eqs s u f) (h : Valid s u) : f 253 ≤ (50055256651/5000:ℝ) := add_bound (r253 E) (m251 E h) (m252 E h) (by norm_num)
theorem m254 (E : Eqs s u f) (h : Valid s u) : f 254 ≤ (340:ℝ) := abs_le_of (r254 E) (l13 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m255 (E : Eqs s u f) (h : Valid s u) : f 255 ≤ (50056956651/5000:ℝ) := add_bound (r255 E) (m253 E h) (m254 E h) (by norm_num)
theorem m256 (E : Eqs s u f) (h : Valid s u) : f 256 ≤ (100000:ℝ) := abs_le_of (r256 E) (l14 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m257 (E : Eqs s u f) (h : Valid s u) : f 257 ≤ (50556956651/5000:ℝ) := add_bound (r257 E) (m255 E h) (m256 E h) (by norm_num)
theorem m258 (E : Eqs s u f) (h : Valid s u) : f 258 ≤ (500:ℝ) := abs_le_of (r258 E) (l15 E) h.1.2.2.2.1.1 h.1.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m259 (E : Eqs s u f) (h : Valid s u) : f 259 ≤ (50559456651/5000:ℝ) := add_bound (r259 E) (m257 E h) (m258 E h) (by norm_num)
theorem m260 (E : Eqs s u f) (h : Valid s u) : f 260 ≤ (100000:ℝ) := abs_le_of (r260 E) (l16 E) h.1.2.2.2.1.2.2.1 h.1.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m261 (E : Eqs s u f) (h : Valid s u) : f 261 ≤ (51059456651/5000:ℝ) := add_bound (r261 E) (m259 E h) (m260 E h) (by norm_num)
theorem m262 (E : Eqs s u f) (h : Valid s u) : f 262 ≤ (1:ℝ) := abs_le_of (r262 E) (l17 E) h.1.2.2.2.1.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m263 (E : Eqs s u f) (h : Valid s u) : f 263 ≤ (51059461651/5000:ℝ) := add_bound (r263 E) (m261 E h) (m262 E h) (by norm_num)
theorem m264 (E : Eqs s u f) (h : Valid s u) : f 264 ≤ (2/25:ℝ) := abs_le_of (r264 E) (l18 E) h.1.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m265 (E : Eqs s u f) (h : Valid s u) : f 265 ≤ (51059462051/5000:ℝ) := add_bound (r265 E) (m263 E h) (m264 E h) (by norm_num)
theorem m266 (E : Eqs s u f) (h : Valid s u) : f 266 ≤ (20:ℝ) := abs_le_of (r266 E) (l19 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m267 (E : Eqs s u f) (h : Valid s u) : f 267 ≤ (51059562051/5000:ℝ) := add_bound (r267 E) (m265 E h) (m266 E h) (by norm_num)
theorem m268 (E : Eqs s u f) (h : Valid s u) : f 268 ≤ (2:ℝ) := abs_le_of (r268 E) (l20 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m269 (E : Eqs s u f) (h : Valid s u) : f 269 ≤ (51059572051/5000:ℝ) := add_bound (r269 E) (m267 E h) (m268 E h) (by norm_num)
theorem m270 (E : Eqs s u f) (h : Valid s u) : f 270 ≤ (5000:ℝ) := abs_le_of (r270 E) (l21 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m271 (E : Eqs s u f) (h : Valid s u) : f 271 ≤ (51084572051/5000:ℝ) := add_bound (r271 E) (m269 E h) (m270 E h) (by norm_num)
theorem m272 (E : Eqs s u f) (h : Valid s u) : f 272 ≤ (1/5:ℝ) := abs_le_of (r272 E) (l22 E) h.1.2.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m273 (E : Eqs s u f) (h : Valid s u) : f 273 ≤ (51084573051/5000:ℝ) := add_bound (r273 E) (m271 E h) (m272 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P280 f) : Valid s u := by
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
  have q14 := q13.1
  have q15 := q13.2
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
  have q44 := q42.1
  have q45 := q42.2
  have q46 := q44.1
  have q47 := q44.2
  have q48 := q46.1
  have q49 := q46.2
  have q50 := q48.1
  have q51 := q48.2
  have q52 := q50.1
  have q53 := q50.2
  have q54 := q52.1
  have q55 := q52.2
  have q56 := q53.1
  have q57 := q53.2
  have q58 := q51.1
  have q59 := q51.2
  have q60 := q49.1
  have q61 := q49.2
  have q62 := q47.1
  have q63 := q47.2
  have q64 := q45.1
  have q65 := q45.2
  have q66 := q43.1
  have q67 := q43.2
  have q68 := q41.1
  have q69 := q41.2
  have q70 := q39.1
  have q71 := q39.2
  have q72 := q37.1
  have q73 := q37.2
  have q74 := q35.1
  have q75 := q35.2
  have q76 := q33.1
  have q77 := q33.2
  have q78 := q31.1
  have q79 := q31.2
  have q80 := q29.1
  have q81 := q29.2
  have q82 := q27.1
  have q83 := q27.2
  have q84 := q25.1
  have q85 := q25.2
  have q86 := q23.1
  have q87 := q23.2
  have q88 := q21.1
  have q89 := q21.2
  have q90 := q19.1
  have q91 := q19.2
  have q92 := q17.1
  have q93 := q17.2
  have q94 := q11.1
  have q95 := q11.2
  have q96 := q9.1
  have q97 := q9.2
  have q98 := q7.1
  have q99 := q7.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q55) (And.intro ((g1 E).1 q54) (And.intro ((g2 E).1 q57) (And.intro ((g3 E).1 q56) (And.intro ((g4 E).1 q59) (And.intro ((g5 E).1 q58) (And.intro ((g6 E).1 q61) ((g7 E).1 q60)))))))) (And.intro (And.intro ((g8 E).1 q63) (And.intro ((g9 E).1 q62) (And.intro ((g10 E).1 q65) (And.intro ((g11 E).1 q64) (And.intro ((g12 E).1 q67) (And.intro ((g13 E).1 q66) (And.intro ((g14 E).1 q69) ((g15 E).1 q68)))))))) (And.intro (And.intro ((g16 E).1 q71) (And.intro ((g17 E).1 q70) (And.intro ((g18 E).1 q73) (And.intro ((g19 E).1 q72) (And.intro ((g20 E).1 q75) (And.intro ((g21 E).1 q74) (And.intro ((g22 E).1 q77) ((g23 E).1 q76)))))))) (And.intro (And.intro ((g24 E).1 q79) (And.intro ((g25 E).1 q78) (And.intro ((g26 E).1 q81) (And.intro ((g27 E).1 q80) (And.intro ((g28 E).1 q83) (And.intro ((g29 E).1 q82) (And.intro ((g30 E).1 q85) ((g31 E).1 q84)))))))) (And.intro ((g32 E).1 q87) (And.intro ((g33 E).1 q86) (And.intro ((g34 E).1 q89) (And.intro ((g35 E).1 q88) (And.intro ((g36 E).1 q91) (And.intro ((g37 E).1 q90) (And.intro ((g38 E).1 q93) ((g39 E).1 q92)))))))))))) (And.intro (And.intro ((g40 E).1 q4) (And.intro ((g41 E).1 q2) (And.intro ((g42 E).1 q14) (And.intro ((g43 E).1 q12) (And.intro ((g44 E).1 q94) (And.intro ((g45 E).1 q95) (And.intro ((g46 E).1 q96) ((g47 E).1 q97)))))))) (And.intro ((g48 E).1 q99) ((g49 E).1 q98))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P280 f := by
  have v66 : P66 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v73 : P73 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v74 : P74 f := And.intro v66 v73
  have v81 : P81 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v82 : P82 f := And.intro v74 v81
  have v87 : P87 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v88 : P88 f := And.intro v82 v87
  have v95 : P95 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v96 : P96 f := And.intro v88 v95
  have v102 : P102 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v103 : P103 f := And.intro v96 v102
  have v110 : P110 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v111 : P111 f := And.intro v103 v110
  have v117 : P117 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v118 : P118 f := And.intro v111 v117
  have v125 : P125 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v126 : P126 f := And.intro v118 v125
  have v131 : P131 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v132 : P132 f := And.intro v126 v131
  have v139 : P139 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v140 : P140 f := And.intro v132 v139
  have v147 : P147 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v148 : P148 f := And.intro v140 v147
  have v154 : P154 f := And.intro ((g25 E).2 h.1.2.2.2.1.2.1) ((g24 E).2 h.1.2.2.2.1.1)
  have v155 : P155 f := And.intro v148 v154
  have v160 : P160 f := And.intro ((g27 E).2 h.1.2.2.2.1.2.2.2.1) ((g26 E).2 h.1.2.2.2.1.2.2.1)
  have v161 : P161 f := And.intro v155 v160
  have v167 : P167 f := And.intro ((g29 E).2 h.1.2.2.2.1.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.1.2.2.2.2.1)
  have v168 : P168 f := And.intro v161 v167
  have v174 : P174 f := And.intro ((g31 E).2 h.1.2.2.2.1.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.1.2.2.2.2.2.2.1)
  have v175 : P175 f := And.intro v168 v174
  have v181 : P181 f := And.intro ((g33 E).2 h.1.2.2.2.2.2.1) ((g32 E).2 h.1.2.2.2.2.1)
  have v182 : P182 f := And.intro v175 v181
  have v189 : P189 f := And.intro ((g35 E).2 h.1.2.2.2.2.2.2.2.1) ((g34 E).2 h.1.2.2.2.2.2.2.1)
  have v190 : P190 f := And.intro v182 v189
  have v197 : P197 f := And.intro ((g37 E).2 h.1.2.2.2.2.2.2.2.2.2.1) ((g36 E).2 h.1.2.2.2.2.2.2.2.2.1)
  have v198 : P198 f := And.intro v190 v197
  have v205 : P205 f := And.intro ((g39 E).2 h.1.2.2.2.2.2.2.2.2.2.2.2) ((g38 E).2 h.1.2.2.2.2.2.2.2.2.2.2.1)
  have v206 : P206 f := And.intro v198 v205
  have v208 : P208 f := And.intro ((g42 E).2 h.2.1.2.2.1) v206
  have v211 : P211 f := And.intro ((g43 E).2 h.2.1.2.2.2.1) v208
  have v217 : P217 f := And.intro ((g44 E).2 h.2.1.2.2.2.2.1) ((g45 E).2 h.2.1.2.2.2.2.2.1)
  have v218 : P218 f := And.intro v211 v217
  have v224 : P224 f := And.intro ((g46 E).2 h.2.1.2.2.2.2.2.2.1) ((g47 E).2 h.2.1.2.2.2.2.2.2.2)
  have v225 : P225 f := And.intro v218 v224
  have v231 : P231 f := And.intro ((g49 E).2 h.2.2.2) ((g48 E).2 h.2.2.1)
  have v232 : P232 f := And.intro v225 v231
  have v278 : P278 f := And.intro ((g40 E).2 h.2.1.1) ((gt_zero (n60 E) rfl).2 (fits (r275 E) (n274 E) (m273 E h) (by norm_num)))
  have v279 : P279 f := And.intro ((g41 E).2 h.2.1.2.1) v278
  have v280 : P280 f := And.intro v279 v232
  exact v280
theorem valid (E : Eqs s u f) : f 60 < f 280 ↔ Valid s u :=
  ((gt_zero (n60 E) rfl).trans (says_pos (b280 E))).trans ⟨back E, forth E⟩
theorem t49 (E : Eqs s u f) : f 49 = (c6 s u) := (add_of (r49 E) (l0 E) (t48 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 281 = (c17 s u) := (pick_yes (r281 E) (valid E) h).trans (t49 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 281 = (s 0) := (pick_no (r281 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t282 (E : Eqs s u f) : f 282 = (c14 s u) := (add_of (r282 E) (l1 E) (t58 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 283 = (c18 s u) := (pick_yes (r283 E) (valid E) h).trans (t282 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 283 = (s 1) := (pick_no (r283 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t284 (E : Eqs s u f) : f 284 = (c16 s u) := (add_of (r284 E) (l2 E) (t59 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 285 = (c19 s u) := (pick_yes (r285 E) (valid E) h).trans (t284 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 285 = (s 2) := (pick_no (r285 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t287 (E : Eqs s u f) : f 287 = (c22 s u) := (unless_of (r287 E) ((not_congr (gt_zero (n60 E) rfl)).trans (le_iff (sub_of (r286 E) (l13 E) (t282 E)))) (l3 E) (n40 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 288 = (c22 s u) := (pick_yes (r288 E) (valid E) h).trans (t287 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 288 = (s 3) := (pick_no (r288 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t289 (E : Eqs s u f) : f 289 = (c8 s u) := (mul_of (r289 E) (t36 E) (t51 E))
theorem t290 (E : Eqs s u f) : f 290 = (c9 s u) := (add_of (r290 E) (t28 E) (t289 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 291 = (c20 s u) := (pick_yes (r291 E) (valid E) h).trans (t290 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 291 = (s 4) := (pick_no (r291 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e9 (x0 x1 : ℝ) : ((x0 * (1000:ℝ)) * ((x1 * (981/100:ℝ))⁻¹)) = (((1000:ℝ) * x0) / (x1 * (981/100:ℝ))) := by field_identity
theorem t295 (E : Eqs s u f) : f 295 = (c10 s u) := ((mul_of (r295 E) (mul_of (r293 E) (t290 E) (n292 E)) (rcp_of (r294 E) (t24 E))).trans (e9 (c9 s u) (u 0)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 296 = (c21 s u) := (pick_yes (r296 E) (valid E) h).trans (t295 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 296 = (s 5) := (pick_no (r296 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 297 = (0:ℝ) := (pick_yes (r297 E) (valid E) h).trans (n60 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 297 = (1:ℝ) := (pick_no (r297 E) (valid E) h).trans (n40 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 260239336173884321944455620559730087426010953758777825494057828614027963405085559666878971904 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 122722279259683756868124247577855336370414124836601757836519493548026063234365688148656128 k = true → prog.defR s u k := closed_sound (C := 122722279259683756868124247577855336370414124836601757836519493548026063234365688148656128) (K := []) (N := [14, 19, 24, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l14 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1))) (And.intro (ne_of (l19 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1))) (And.intro (ne_of (t24 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) h.1.2.1.1) (by norm_num : (0:ℝ) < (981/100:ℝ)))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t42 (eqs s u)) (mul_of (r45 (eqs s u)) (t36 (eqs s u)) (mul_of (r44 (eqs s u)) (l20 (eqs s u)) (n43 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) h.1.2.1.1) (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (le_trans (le_refl (0:ℝ)) h.1.2.1.2.2.1)))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (mul_nonneg (mul_nonneg (le_trans (le_refl (0:ℝ)) h.1.2.2.2.1.2.2.1) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.2.2.1.2.2.2.2.1))) (pow_nonneg (div_nonneg (le_trans (le_refl (0:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1))) 2))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial)))) trivial
theorem d218 (s u : ℕ → ℝ) : prog.defR s u 218 := (defR_ite (k := 195) (c := .gt) (a := 211) (b := 60) (x := 217) (y := 60) wf (by decide +kernel) (by decide +kernel) (dU s u 211 (by decide +kernel) (by decide +kernel)) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 414667148444943922623052234004452327255649438161568197101324599296) (K := []) (N := [19, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l19 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.1.2.2)))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t42 (eqs s u)) (mul_of (r45 (eqs s u)) (t36 (eqs s u)) (mul_of (r44 (eqs s u)) (l20 (eqs s u)) (n43 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (le_trans (le_refl (0:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (mul_nonneg (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.1.1.1.2.2)))) (pow_nonneg (div_nonneg (le_trans (le_refl (0:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.1.1.2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.1.2.2)))) 2))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b211 (eqs s u)))).1 t0).2.2.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial)) trivial 217 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 60 (by decide +kernel) (by decide +kernel))))
theorem d225 (s u : ℕ → ℝ) : prog.defR s u 225 := (defR_ite (k := 202) (c := .gt) (a := 218) (b := 60) (x := 224) (y := 60) wf (by decide +kernel) (by decide +kernel) (d218 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 53077395000952822095750685952569897888723128084682385990683532984320) (K := []) (N := [14, 19, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l14 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.2.2))) ((g43 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.1)))) (And.intro (ne_of (l19 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.2.2)))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t42 (eqs s u)) (mul_of (r45 (eqs s u)) (t36 (eqs s u)) (mul_of (r44 (eqs s u)) (l20 (eqs s u)) (n43 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (le_trans (le_refl (0:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (mul_nonneg (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.2.2)))) (pow_nonneg (div_nonneg (le_trans (le_refl (0:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.1.2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.1.2.2)))) 2))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n60 (eqs s u)) rfl).trans (says_pos (b218 (eqs s u)))).1 t0).1.2.2.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial))) trivial 224 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 60 (by decide +kernel) (by decide +kernel))))
theorem d232 (s u : ℕ → ℝ) : prog.defR s u 232 := (defR_ite (k := 209) (c := .gt) (a := 225) (b := 60) (x := 231) (y := 60) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 231 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 60 (by decide +kernel) (by decide +kernel))))
theorem d280 (s u : ℕ → ℝ) : prog.defR s u 280 := (defR_ite (k := 257) (c := .gt) (a := 279) (b := 60) (x := 232) (y := 60) wf (by decide +kernel) (by decide +kernel) (dU s u 279 (by decide +kernel) (by decide +kernel)) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t0 => (d232 s u)) (fun t0 => (dU s u 60 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 49 := dV h 49 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 258) (c := .gt) (a := 280) (b := 60) (x := 49) (y := 0) wf (by decide +kernel) (by decide +kernel) (d280 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 282 := dV h 282 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 260) (c := .gt) (a := 280) (b := 60) (x := 282) (y := 1) wf (by decide +kernel) (by decide +kernel) (d280 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 284 := (dU s u 284 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 262) (c := .gt) (a := 280) (b := 60) (x := 284) (y := 2) wf (by decide +kernel) (by decide +kernel) (d280 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 287 := dV h 287 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 265) (c := .gt) (a := 280) (b := 60) (x := 287) (y := 3) wf (by decide +kernel) (by decide +kernel) (d280 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 290 := dV h 290 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 268) (c := .gt) (a := 280) (b := 60) (x := 290) (y := 4) wf (by decide +kernel) (by decide +kernel) (d280 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 295 := dV h 295 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 273) (c := .gt) (a := 280) (b := 60) (x := 295) (y := 5) wf (by decide +kernel) (by decide +kernel) (d280 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 60 := dV h 60 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 274) (c := .gt) (a := 280) (b := 60) (x := 60) (y := 40) wf (by decide +kernel) (by decide +kernel) (d280 s u) (dU s u 60 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 40 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 16 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 16 6 Valid next := judged

#print axioms verdict
