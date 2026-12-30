import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract threadless_rolling_nut, SHA-256 012bf5e76ecb74be4c6d82a517f3c24a23bcc905499b577e98d3b2acc885392c. `s j` are the states, `u k` the inputs:
(s 0) x_nut
(s 1) T_nut
(s 2) Q_cool
(s 3) thermal_derate
(s 4) lead_rev
(s 5) tau_in
(s 6) eta_mech
(s 7) invalid
(u 0) r_shaft
(u 1) tan_lead
(u 2) F_preload
(u 3) mu_static
(u 4) mu_roll
(u 5) C_th
(u 6) G_amb
(u 7) T_amb
(u 8) T_limit
(u 9) dt
(u 10) omega_shaft
(u 11) F_axial
-/

/-- sec_lead -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (Real.sqrt ((1:ℝ) + ((u 1) ^ 2)))
/-- v_nut -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 10) * (u 0)) * (u 1))
/-- dx -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c1 s u))
/-- x_next -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c2 s u))
/-- tau_ideal -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 11) * (u 0)) * (u 1))
/-- tau_obl -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((c4 s u) * (c0 s u))
/-- tau_rol -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((u 0) * (u 4)) * (u 2))
/-- tau_tot -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((c5 s u) + (c6 s u))
/-- tau_loss -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((c7 s u) - (c4 s u))
/-- P_fric -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((c8 s u) * (u 10))
/-- P_amb -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((u 6) * ((s 1) - (u 7)))
/-- dT -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (((u 9) * ((c9 s u) - (c10 s u))) / (u 5))
/-- T_next -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c11 s u))
/-- dQ -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c10 s u))
/-- Q_next -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c13 s u))
/-- L_rev -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (((3141592653589793/500000000000000:ℝ) * (u 0)) * (u 1))
/-- eta_m -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((c4 s u) / (c7 s u))
/-- next.x_nut -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.T_nut -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c12 s u)
/-- next.Q_cool -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (c14 s u)
/-- next.lead_rev -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := (c15 s u)
/-- next.tau_in -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.eta_mech -/
noncomputable def c22 (s u : ℕ → ℝ) : ℝ := (c16 s u)
/-- next.thermal_derate -/
noncomputable def c23 (s u : ℕ → ℝ) : ℝ := (sel ((u 8) ≤ (c18 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (2:ℝ)) ∧ ((270:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (390:ℝ)) ∧ ((-50000:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (500000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/2000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/20:ℝ)) ∧ ((1/20:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (4/5:ℝ)) ∧ ((5:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (5000:ℝ)) ∧ ((1/5:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (6/5:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (2/25:ℝ)) ∧ ((5:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (5000:ℝ)) ∧ ((1/10:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (200:ℝ)) ∧ ((275:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (330:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((330:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (385:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1:ℝ)) ∧ ((0:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (300:ℝ)) ∧ ((0:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (3000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((u 11) ≤ (((49/50:ℝ) * (u 3)) * (u 2))) ∧ (((u 9) * (u 6)) ≤ (u 5)) ∧ (((4:ℝ) * (c2 s u)) ≤ (2:ℝ)) ∧ (((0:ℝ) - (s 0)) ≤ (c2 s u)) ∧ ((c2 s u) ≤ ((2:ℝ) - (s 0))) ∧ (((1/2:ℝ) * (390:ℝ)) ≤ (s 1))
def Requires1 (s u : ℕ → ℝ) : Prop := ((s 1) ≤ ((2:ℝ) * (270:ℝ))) ∧ (((270:ℝ) - (s 1)) ≤ (c11 s u)) ∧ ((c11 s u) ≤ ((390:ℝ) - (s 1))) ∧ ((-50000:ℝ) ≤ ((4:ℝ) * (c13 s u))) ∧ (((4:ℝ) * (c13 s u)) ≤ (500000:ℝ)) ∧ (((-50000:ℝ) - (s 2)) ≤ (c13 s u)) ∧ ((c13 s u) ≤ ((500000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c17 s u), (c18 s u), (c19 s u), (c23 s u), (c20 s u), (c21 s u), (c22 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 12, [
    .bin .mul 8 18,
    .bin .mul 9 20,
    .bin .mul 17 21,
    .bin .add 0 22,
    .bin .mul 8 19,
    .bin .mul 9 24,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .mul 9 9,
    .bin .add 26 27,
    .una .sqrt 28,
    .bin .mul 25 29,
    .bin .mul 8 12,
    .bin .mul 10 31,
    .bin .add 30 32,
    .bin .sub 33 25,
    .bin .mul 18 34,
    .bin .sub 1 15,
    .bin .mul 14 36,
    .bin .sub 35 37,
    .bin .mul 17 38,
    .una .rcp 13,
    .bin .mul 39 40,
    .bin .mul 17 37,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 44 43 26 43,
    .bin .sub 26 45,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 0 47,
    .ite .gt 48 43 43 46,
    .lit 0x4070e00000000000 (270) 1,
    .bin .sub 50 1,
    .ite .gt 51 43 26 43,
    .bin .sub 26 52,
    .lit 0x4078600000000000 (390) 1,
    .bin .sub 1 54,
    .ite .gt 55 43 43 53,
    .ite .gt 49 43 56 43,
    .lit 0xc0e86a0000000000 (-50000) 1,
    .bin .sub 58 2,
    .ite .gt 59 43 26 43,
    .bin .sub 26 60,
    .lit 0x411e848000000000 (500000) 1,
    .bin .sub 2 62,
    .ite .gt 63 43 43 61,
    .ite .gt 57 43 64 43,
    .una .neg 3,
    .ite .gt 66 43 26 43,
    .bin .sub 26 67,
    .bin .sub 3 26,
    .ite .gt 69 43 43 68,
    .ite .gt 65 43 70 43,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 72 8,
    .ite .gt 73 43 26 43,
    .bin .sub 26 74,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 8 76,
    .ite .gt 77 43 43 75,
    .ite .gt 71 43 78 43,
    .bin .sub 76 9,
    .ite .gt 80 43 26 43,
    .bin .sub 26 81,
    .lit 0x3fe999999999999a (4) 5,
    .bin .sub 9 83,
    .ite .gt 84 43 43 82,
    .ite .gt 79 43 85 43,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 87 10,
    .ite .gt 88 43 26 43,
    .bin .sub 26 89,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 10 91,
    .ite .gt 92 43 43 90,
    .ite .gt 86 43 93 43,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 95 11,
    .ite .gt 96 43 26 43,
    .bin .sub 26 97,
    .lit 0x3ff3333333333333 (6) 5,
    .bin .sub 11 99,
    .ite .gt 100 43 43 98,
    .ite .gt 94 43 101 43,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 103 12,
    .ite .gt 104 43 26 43,
    .bin .sub 26 105,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 12 107,
    .ite .gt 108 43 43 106,
    .ite .gt 102 43 109 43,
    .bin .sub 87 13,
    .ite .gt 111 43 26 43,
    .bin .sub 26 112,
    .bin .sub 13 91,
    .ite .gt 114 43 43 113,
    .ite .gt 110 43 115 43,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 117 14,
    .ite .gt 118 43 26 43,
    .bin .sub 26 119,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 14 121,
    .ite .gt 122 43 43 120,
    .ite .gt 116 43 123 43,
    .lit 0x4071300000000000 (275) 1,
    .bin .sub 125 15,
    .ite .gt 126 43 26 43,
    .bin .sub 26 127,
    .lit 0x4074a00000000000 (330) 1,
    .bin .sub 15 129,
    .ite .gt 130 43 43 128,
    .ite .gt 124 43 131 43,
    .bin .sub 129 16,
    .ite .gt 133 43 26 43,
    .bin .sub 26 134,
    .lit 0x4078100000000000 (385) 1,
    .bin .sub 16 136,
    .ite .gt 137 43 43 135,
    .ite .gt 132 43 138 43,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 140 17,
    .ite .gt 141 43 26 43,
    .bin .sub 26 142,
    .bin .sub 17 26,
    .ite .gt 144 43 43 143,
    .ite .gt 139 43 145 43,
    .una .neg 18,
    .ite .gt 147 43 26 43,
    .bin .sub 26 148,
    .lit 0x4072c00000000000 (300) 1,
    .bin .sub 18 150,
    .ite .gt 151 43 43 149,
    .ite .gt 146 43 152 43,
    .una .neg 19,
    .ite .gt 154 43 26 43,
    .bin .sub 26 155,
    .lit 0x40a7700000000000 (3000) 1,
    .bin .sub 19 157,
    .ite .gt 158 43 43 156,
    .ite .gt 153 43 159 43,
    .lit 0x3fef5c28f5c28f5c (49) 50,
    .bin .mul 11 161,
    .bin .mul 10 162,
    .bin .sub 19 163,
    .ite .gt 164 43 43 160,
    .bin .mul 14 17,
    .bin .sub 166 13,
    .ite .gt 167 43 43 165,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 22 169,
    .bin .sub 170 47,
    .ite .gt 171 43 26 43,
    .bin .sub 26 172,
    .bin .sub 44 22,
    .ite .gt 174 43 43 173,
    .bin .sub 47 0,
    .bin .sub 22 176,
    .ite .gt 177 43 43 175,
    .ite .gt 168 43 178 43,
    .lit 0x4068600000000000 (195) 1,
    .bin .sub 180 1,
    .ite .gt 181 43 26 43,
    .bin .sub 26 182,
    .lit 0x4080e00000000000 (540) 1,
    .bin .sub 1 184,
    .ite .gt 185 43 43 183,
    .bin .sub 51 41,
    .ite .gt 187 43 26 43,
    .bin .sub 26 188,
    .ite .gt 186 43 189 43,
    .bin .sub 54 1,
    .bin .sub 41 191,
    .ite .gt 192 43 26 43,
    .bin .sub 26 193,
    .ite .gt 190 43 194 43,
    .ite .gt 179 43 195 43,
    .bin .mul 42 169,
    .bin .sub 58 197,
    .ite .gt 198 43 26 43,
    .bin .sub 26 199,
    .bin .sub 197 62,
    .ite .gt 201 43 43 200,
    .bin .sub 59 42,
    .ite .gt 203 43 43 202,
    .bin .sub 62 2,
    .bin .sub 42 205,
    .ite .gt 206 43 43 204,
    .ite .gt 196 43 207 43,
    .una .abs 0,
    .una .abs 1,
    .bin .add 209 210,
    .una .abs 2,
    .bin .add 211 212,
    .una .abs 3,
    .bin .add 213 214,
    .una .abs 7,
    .bin .add 215 216,
    .una .abs 8,
    .bin .add 217 218,
    .una .abs 9,
    .bin .add 219 220,
    .una .abs 10,
    .bin .add 221 222,
    .una .abs 11,
    .bin .add 223 224,
    .una .abs 12,
    .bin .add 225 226,
    .una .abs 13,
    .bin .add 227 228,
    .una .abs 14,
    .bin .add 229 230,
    .una .abs 15,
    .bin .add 231 232,
    .una .abs 16,
    .bin .add 233 234,
    .una .abs 17,
    .bin .add 235 236,
    .una .abs 18,
    .bin .add 237 238,
    .una .abs 19,
    .bin .add 239 240,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 242 241,
    .ite .gt 243 43 26 43,
    .una .neg 7,
    .ite .gt 245 43 43 244,
    .ite .gt 7 43 43 246,
    .ite .gt 247 43 208 43,
    .ite .gt 248 43 23 0,
    .bin .add 1 41,
    .ite .gt 248 43 250 1,
    .bin .add 2 42,
    .ite .gt 248 43 252 2,
    .bin .sub 16 250,
    .ite .gt 254 43 3 26,
    .ite .gt 248 43 255 3,
    .lit 0x401921fb54442d18 (3141592653589793) 500000000000000,
    .bin .mul 8 257,
    .bin .mul 9 258,
    .ite .gt 248 43 259 4,
    .ite .gt 248 43 33 5,
    .una .rcp 33,
    .bin .mul 25 262,
    .ite .gt 248 43 263 6,
    .ite .gt 248 43 43 26,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fe999999999999a (3602879701896397) 4503599627370496,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3ff3333333333333 (5404319552844595) 4503599627370496,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464],
  [249, 251, 253, 256, 260, 261, 264, 265], [⟨.ge, 0, 43⟩, ⟨.le, 0, 47⟩, ⟨.ge, 1, 50⟩, ⟨.le, 1, 54⟩, ⟨.ge, 2, 58⟩, ⟨.le, 2, 62⟩, ⟨.ge, 3, 43⟩, ⟨.le, 3, 26⟩, ⟨.ge, 7, 43⟩, ⟨.le, 7, 43⟩, ⟨.ge, 8, 266⟩, ⟨.le, 8, 267⟩, ⟨.ge, 9, 267⟩, ⟨.le, 9, 268⟩, ⟨.ge, 10, 87⟩, ⟨.le, 10, 91⟩, ⟨.ge, 11, 269⟩, ⟨.le, 11, 270⟩, ⟨.ge, 12, 271⟩, ⟨.le, 12, 272⟩, ⟨.ge, 13, 87⟩, ⟨.le, 13, 91⟩, ⟨.ge, 14, 273⟩, ⟨.le, 14, 121⟩, ⟨.ge, 15, 125⟩, ⟨.le, 15, 129⟩, ⟨.ge, 16, 129⟩, ⟨.le, 16, 136⟩, ⟨.ge, 17, 274⟩, ⟨.le, 17, 26⟩, ⟨.ge, 18, 43⟩, ⟨.le, 18, 150⟩, ⟨.ge, 19, 43⟩, ⟨.le, 19, 157⟩]⟩

def B0 : List Node := [.bin .mul 8 18, .bin .mul 9 20, .bin .mul 17 21, .bin .add 0 22, .bin .mul 8 19, .bin .mul 9 24, .lit 0x3ff0000000000000 (1) 1, .bin .mul 9 9, .bin .add 26 27, .una .sqrt 28, .bin .mul 25 29, .bin .mul 8 12, .bin .mul 10 31, .bin .add 30 32, .bin .sub 33 25, .bin .mul 18 34, .bin .sub 1 15, .bin .mul 14 36, .bin .sub 35 37, .bin .mul 17 38, .una .rcp 13, .bin .mul 39 40, .bin .mul 17 37, .lit 0x0000000000000000 (0) 1, .una .neg 0]
def B1 : List Node := [.ite .gt 44 43 26 43, .bin .sub 26 45, .lit 0x4000000000000000 (2) 1, .bin .sub 0 47, .ite .gt 48 43 43 46, .lit 0x4070e00000000000 (270) 1, .bin .sub 50 1, .ite .gt 51 43 26 43, .bin .sub 26 52, .lit 0x4078600000000000 (390) 1, .bin .sub 1 54, .ite .gt 55 43 43 53, .ite .gt 49 43 56 43, .lit 0xc0e86a0000000000 (-50000) 1, .bin .sub 58 2, .ite .gt 59 43 26 43, .bin .sub 26 60, .lit 0x411e848000000000 (500000) 1, .bin .sub 2 62, .ite .gt 63 43 43 61, .ite .gt 57 43 64 43, .una .neg 3, .ite .gt 66 43 26 43, .bin .sub 26 67, .bin .sub 3 26]
def B2 : List Node := [.ite .gt 69 43 43 68, .ite .gt 65 43 70 43, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 72 8, .ite .gt 73 43 26 43, .bin .sub 26 74, .lit 0x3fa999999999999a (1) 20, .bin .sub 8 76, .ite .gt 77 43 43 75, .ite .gt 71 43 78 43, .bin .sub 76 9, .ite .gt 80 43 26 43, .bin .sub 26 81, .lit 0x3fe999999999999a (4) 5, .bin .sub 9 83, .ite .gt 84 43 43 82, .ite .gt 79 43 85 43, .lit 0x4014000000000000 (5) 1, .bin .sub 87 10, .ite .gt 88 43 26 43, .bin .sub 26 89, .lit 0x40b3880000000000 (5000) 1, .bin .sub 10 91, .ite .gt 92 43 43 90, .ite .gt 86 43 93 43]
def B3 : List Node := [.lit 0x3fc999999999999a (1) 5, .bin .sub 95 11, .ite .gt 96 43 26 43, .bin .sub 26 97, .lit 0x3ff3333333333333 (6) 5, .bin .sub 11 99, .ite .gt 100 43 43 98, .ite .gt 94 43 101 43, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 103 12, .ite .gt 104 43 26 43, .bin .sub 26 105, .lit 0x3fb47ae147ae147b (2) 25, .bin .sub 12 107, .ite .gt 108 43 43 106, .ite .gt 102 43 109 43, .bin .sub 87 13, .ite .gt 111 43 26 43, .bin .sub 26 112, .bin .sub 13 91, .ite .gt 114 43 43 113, .ite .gt 110 43 115 43, .lit 0x3fb999999999999a (1) 10, .bin .sub 117 14, .ite .gt 118 43 26 43]
def B4 : List Node := [.bin .sub 26 119, .lit 0x4069000000000000 (200) 1, .bin .sub 14 121, .ite .gt 122 43 43 120, .ite .gt 116 43 123 43, .lit 0x4071300000000000 (275) 1, .bin .sub 125 15, .ite .gt 126 43 26 43, .bin .sub 26 127, .lit 0x4074a00000000000 (330) 1, .bin .sub 15 129, .ite .gt 130 43 43 128, .ite .gt 124 43 131 43, .bin .sub 129 16, .ite .gt 133 43 26 43, .bin .sub 26 134, .lit 0x4078100000000000 (385) 1, .bin .sub 16 136, .ite .gt 137 43 43 135, .ite .gt 132 43 138 43, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 140 17, .ite .gt 141 43 26 43, .bin .sub 26 142, .bin .sub 17 26]
def B5 : List Node := [.ite .gt 144 43 43 143, .ite .gt 139 43 145 43, .una .neg 18, .ite .gt 147 43 26 43, .bin .sub 26 148, .lit 0x4072c00000000000 (300) 1, .bin .sub 18 150, .ite .gt 151 43 43 149, .ite .gt 146 43 152 43, .una .neg 19, .ite .gt 154 43 26 43, .bin .sub 26 155, .lit 0x40a7700000000000 (3000) 1, .bin .sub 19 157, .ite .gt 158 43 43 156, .ite .gt 153 43 159 43, .lit 0x3fef5c28f5c28f5c (49) 50, .bin .mul 11 161, .bin .mul 10 162, .bin .sub 19 163, .ite .gt 164 43 43 160, .bin .mul 14 17, .bin .sub 166 13, .ite .gt 167 43 43 165, .lit 0x4010000000000000 (4) 1]
def B6 : List Node := [.bin .mul 22 169, .bin .sub 170 47, .ite .gt 171 43 26 43, .bin .sub 26 172, .bin .sub 44 22, .ite .gt 174 43 43 173, .bin .sub 47 0, .bin .sub 22 176, .ite .gt 177 43 43 175, .ite .gt 168 43 178 43, .lit 0x4068600000000000 (195) 1, .bin .sub 180 1, .ite .gt 181 43 26 43, .bin .sub 26 182, .lit 0x4080e00000000000 (540) 1, .bin .sub 1 184, .ite .gt 185 43 43 183, .bin .sub 51 41, .ite .gt 187 43 26 43, .bin .sub 26 188, .ite .gt 186 43 189 43, .bin .sub 54 1, .bin .sub 41 191, .ite .gt 192 43 26 43, .bin .sub 26 193]
def B7 : List Node := [.ite .gt 190 43 194 43, .ite .gt 179 43 195 43, .bin .mul 42 169, .bin .sub 58 197, .ite .gt 198 43 26 43, .bin .sub 26 199, .bin .sub 197 62, .ite .gt 201 43 43 200, .bin .sub 59 42, .ite .gt 203 43 43 202, .bin .sub 62 2, .bin .sub 42 205, .ite .gt 206 43 43 204, .ite .gt 196 43 207 43, .una .abs 0, .una .abs 1, .bin .add 209 210, .una .abs 2, .bin .add 211 212, .una .abs 3, .bin .add 213 214, .una .abs 7, .bin .add 215 216, .una .abs 8, .bin .add 217 218]
def B8 : List Node := [.una .abs 9, .bin .add 219 220, .una .abs 10, .bin .add 221 222, .una .abs 11, .bin .add 223 224, .una .abs 12, .bin .add 225 226, .una .abs 13, .bin .add 227 228, .una .abs 14, .bin .add 229 230, .una .abs 15, .bin .add 231 232, .una .abs 16, .bin .add 233 234, .una .abs 17, .bin .add 235 236, .una .abs 18, .bin .add 237 238, .una .abs 19, .bin .add 239 240, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 242 241, .ite .gt 243 43 26 43]
def B9 : List Node := [.una .neg 7, .ite .gt 245 43 43 244, .ite .gt 7 43 43 246, .ite .gt 247 43 208 43, .ite .gt 248 43 23 0, .bin .add 1 41, .ite .gt 248 43 250 1, .bin .add 2 42, .ite .gt 248 43 252 2, .bin .sub 16 250, .ite .gt 254 43 3 26, .ite .gt 248 43 255 3, .lit 0x401921fb54442d18 (3141592653589793) 500000000000000, .bin .mul 8 257, .bin .mul 9 258, .ite .gt 248 43 259 4, .ite .gt 248 43 33 5, .una .rcp 33, .bin .mul 25 262, .ite .gt 248 43 263 6, .ite .gt 248 43 43 26, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fe999999999999a (3602879701896397) 4503599627370496, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984]
def B10 : List Node := [.lit 0x3ff3333333333333 (5404319552844595) 4503599627370496, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464]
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
  input : ∀ k < 12, f (8 + k) = u k
  rows : Rows f T0 20
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 20 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 20 ∧ Rows f T1 45 := rows_append B0 T1 20 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 45 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 45 ∧ Rows f T2 70 := rows_append B1 T2 45 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 70 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 70 ∧ Rows f T3 95 := rows_append B2 T3 70 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 95 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 95 ∧ Rows f T4 120 := rows_append B3 T4 95 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 120 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 120 ∧ Rows f T5 145 := rows_append B4 T5 120 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 145 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 145 ∧ Rows f T6 170 := rows_append B5 T6 145 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 170 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 170 ∧ Rows f T7 195 := rows_append B6 T7 170 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 195 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 195 ∧ Rows f T8 220 := rows_append B7 T8 195 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 220 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 220 ∧ Rows f T9 245 := rows_append B8 T9 220 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 245 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 245 ∧ Rows f T10 270 := rows_append B9 T10 245 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 270 := (k9 E).2
theorem S0 (E : Eqs s u f) : f 20 = f 8 * f 18 ∧ f 21 = f 9 * f 20 ∧ f 22 = f 17 * f 21 ∧ f 23 = f 0 + f 22 ∧ f 24 = f 8 * f 19 ∧ f 25 = f 9 * f 24 ∧ f 26 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 9 * f 9 ∧ f 28 = f 26 + f 27 ∧ f 29 = √(f 28) ∧ f 30 = f 25 * f 29 ∧ f 31 = f 8 * f 12 ∧ f 32 = f 10 * f 31 ∧ f 33 = f 30 + f 32 ∧ f 34 = f 33 - f 25 ∧ f 35 = f 18 * f 34 ∧ f 36 = f 1 - f 15 ∧ f 37 = f 14 * f 36 ∧ f 38 = f 35 - f 37 ∧ f 39 = f 17 * f 38 ∧ f 40 = (f 13)⁻¹ ∧ f 41 = f 39 * f 40 ∧ f 42 = f 17 * f 37 ∧ f 43 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 44 = -f 0 ∧ True := (k0 E).1
theorem r20 (E : Eqs s u f) : f 20 = f 8 * f 18 := (S0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 9 * f 20 := (S0 E).2.1
theorem r22 (E : Eqs s u f) : f 22 = f 17 * f 21 := (S0 E).2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 0 + f 22 := (S0 E).2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 8 * f 19 := (S0 E).2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 9 * f 24 := (S0 E).2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 9 * f 9 := (S0 E).2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 26 + f 27 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = √(f 28) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 25 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 8 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 10 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 30 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 33 - f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 18 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 1 - f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 14 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 35 - f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 17 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (f 13)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 39 * f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 17 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = -f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 45 = sel (f 43 < f 44) (f 26) (f 43) ∧ f 46 = f 26 - f 45 ∧ f 47 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 48 = f 0 - f 47 ∧ f 49 = sel (f 43 < f 48) (f 43) (f 46) ∧ f 50 = (((270) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = f 50 - f 1 ∧ f 52 = sel (f 43 < f 51) (f 26) (f 43) ∧ f 53 = f 26 - f 52 ∧ f 54 = (((390) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 55 = f 1 - f 54 ∧ f 56 = sel (f 43 < f 55) (f 43) (f 53) ∧ f 57 = sel (f 43 < f 49) (f 56) (f 43) ∧ f 58 = (((-50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 59 = f 58 - f 2 ∧ f 60 = sel (f 43 < f 59) (f 26) (f 43) ∧ f 61 = f 26 - f 60 ∧ f 62 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = f 2 - f 62 ∧ f 64 = sel (f 43 < f 63) (f 43) (f 61) ∧ f 65 = sel (f 43 < f 57) (f 64) (f 43) ∧ f 66 = -f 3 ∧ f 67 = sel (f 43 < f 66) (f 26) (f 43) ∧ f 68 = f 26 - f 67 ∧ f 69 = f 3 - f 26 ∧ True := (k1 E).1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 43 < f 44) (f 26) (f 43) := (S1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 26 - f 45 := (S1 E).2.1
theorem r47 (E : Eqs s u f) : f 47 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 0 - f 47 := (S1 E).2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 43 < f 48) (f 43) (f 46) := (S1 E).2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((270) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 50 - f 1 := (S1 E).2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 43 < f 51) (f 26) (f 43) := (S1 E).2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 26 - f 52 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((390) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 1 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 43 < f 55) (f 43) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 43 < f 49) (f 56) (f 43) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((-50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 58 - f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 43 < f 59) (f 26) (f 43) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 26 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 2 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 43 < f 63) (f 43) (f 61) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 43 < f 57) (f 64) (f 43) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = -f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 43 < f 66) (f 26) (f 43) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 26 - f 67 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 3 - f 26 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 70 = sel (f 43 < f 69) (f 43) (f 68) ∧ f 71 = sel (f 43 < f 65) (f 70) (f 43) ∧ f 72 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 73 = f 72 - f 8 ∧ f 74 = sel (f 43 < f 73) (f 26) (f 43) ∧ f 75 = f 26 - f 74 ∧ f 76 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 77 = f 8 - f 76 ∧ f 78 = sel (f 43 < f 77) (f 43) (f 75) ∧ f 79 = sel (f 43 < f 71) (f 78) (f 43) ∧ f 80 = f 76 - f 9 ∧ f 81 = sel (f 43 < f 80) (f 26) (f 43) ∧ f 82 = f 26 - f 81 ∧ f 83 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 84 = f 9 - f 83 ∧ f 85 = sel (f 43 < f 84) (f 43) (f 82) ∧ f 86 = sel (f 43 < f 79) (f 85) (f 43) ∧ f 87 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 88 = f 87 - f 10 ∧ f 89 = sel (f 43 < f 88) (f 26) (f 43) ∧ f 90 = f 26 - f 89 ∧ f 91 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 10 - f 91 ∧ f 93 = sel (f 43 < f 92) (f 43) (f 90) ∧ f 94 = sel (f 43 < f 86) (f 93) (f 43) ∧ True := (k2 E).1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 43 < f 69) (f 43) (f 68) := (S2 E).1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 43 < f 65) (f 70) (f 43) := (S2 E).2.1
theorem r72 (E : Eqs s u f) : f 72 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 72 - f 8 := (S2 E).2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 43 < f 73) (f 26) (f 43) := (S2 E).2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 26 - f 74 := (S2 E).2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 8 - f 76 := (S2 E).2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 43 < f 77) (f 43) (f 75) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 43 < f 71) (f 78) (f 43) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 76 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 43 < f 80) (f 26) (f 43) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 26 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 9 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 43 < f 84) (f 43) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 43 < f 79) (f 85) (f 43) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 43 < f 88) (f 26) (f 43) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 26 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 10 - f 91 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 43 < f 92) (f 43) (f 90) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 43 < f 86) (f 93) (f 43) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 95 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 96 = f 95 - f 11 ∧ f 97 = sel (f 43 < f 96) (f 26) (f 43) ∧ f 98 = f 26 - f 97 ∧ f 99 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 100 = f 11 - f 99 ∧ f 101 = sel (f 43 < f 100) (f 43) (f 98) ∧ f 102 = sel (f 43 < f 94) (f 101) (f 43) ∧ f 103 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 104 = f 103 - f 12 ∧ f 105 = sel (f 43 < f 104) (f 26) (f 43) ∧ f 106 = f 26 - f 105 ∧ f 107 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 108 = f 12 - f 107 ∧ f 109 = sel (f 43 < f 108) (f 43) (f 106) ∧ f 110 = sel (f 43 < f 102) (f 109) (f 43) ∧ f 111 = f 87 - f 13 ∧ f 112 = sel (f 43 < f 111) (f 26) (f 43) ∧ f 113 = f 26 - f 112 ∧ f 114 = f 13 - f 91 ∧ f 115 = sel (f 43 < f 114) (f 43) (f 113) ∧ f 116 = sel (f 43 < f 110) (f 115) (f 43) ∧ f 117 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 118 = f 117 - f 14 ∧ f 119 = sel (f 43 < f 118) (f 26) (f 43) ∧ True := (k3 E).1
theorem r95 (E : Eqs s u f) : f 95 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).1
theorem r96 (E : Eqs s u f) : f 96 = f 95 - f 11 := (S3 E).2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 43 < f 96) (f 26) (f 43) := (S3 E).2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 26 - f 97 := (S3 E).2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 11 - f 99 := (S3 E).2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 43 < f 100) (f 43) (f 98) := (S3 E).2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 43 < f 94) (f 101) (f 43) := (S3 E).2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 103 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 43 < f 104) (f 26) (f 43) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 26 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 12 - f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 43 < f 108) (f 43) (f 106) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 43 < f 102) (f 109) (f 43) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 87 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 43 < f 111) (f 26) (f 43) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 26 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 13 - f 91 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 43 < f 114) (f 43) (f 113) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 43 < f 110) (f 115) (f 43) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 117 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 43 < f 118) (f 26) (f 43) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 120 = f 26 - f 119 ∧ f 121 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 122 = f 14 - f 121 ∧ f 123 = sel (f 43 < f 122) (f 43) (f 120) ∧ f 124 = sel (f 43 < f 116) (f 123) (f 43) ∧ f 125 = (((275) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 126 = f 125 - f 15 ∧ f 127 = sel (f 43 < f 126) (f 26) (f 43) ∧ f 128 = f 26 - f 127 ∧ f 129 = (((330) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 130 = f 15 - f 129 ∧ f 131 = sel (f 43 < f 130) (f 43) (f 128) ∧ f 132 = sel (f 43 < f 124) (f 131) (f 43) ∧ f 133 = f 129 - f 16 ∧ f 134 = sel (f 43 < f 133) (f 26) (f 43) ∧ f 135 = f 26 - f 134 ∧ f 136 = (((385) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 137 = f 16 - f 136 ∧ f 138 = sel (f 43 < f 137) (f 43) (f 135) ∧ f 139 = sel (f 43 < f 132) (f 138) (f 43) ∧ f 140 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 141 = f 140 - f 17 ∧ f 142 = sel (f 43 < f 141) (f 26) (f 43) ∧ f 143 = f 26 - f 142 ∧ f 144 = f 17 - f 26 ∧ True := (k4 E).1
theorem r120 (E : Eqs s u f) : f 120 = f 26 - f 119 := (S4 E).1
theorem r121 (E : Eqs s u f) : f 121 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.1
theorem r122 (E : Eqs s u f) : f 122 = f 14 - f 121 := (S4 E).2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 43 < f 122) (f 43) (f 120) := (S4 E).2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 43 < f 116) (f 123) (f 43) := (S4 E).2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((275) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 125 - f 15 := (S4 E).2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 43 < f 126) (f 26) (f 43) := (S4 E).2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 26 - f 127 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((330) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 15 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 43 < f 130) (f 43) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 43 < f 124) (f 131) (f 43) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 129 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 43 < f 133) (f 26) (f 43) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 26 - f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((385) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 16 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 43 < f 137) (f 43) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 43 < f 132) (f 138) (f 43) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 140 - f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 43 < f 141) (f 26) (f 43) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 26 - f 142 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 17 - f 26 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 145 = sel (f 43 < f 144) (f 43) (f 143) ∧ f 146 = sel (f 43 < f 139) (f 145) (f 43) ∧ f 147 = -f 18 ∧ f 148 = sel (f 43 < f 147) (f 26) (f 43) ∧ f 149 = f 26 - f 148 ∧ f 150 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 151 = f 18 - f 150 ∧ f 152 = sel (f 43 < f 151) (f 43) (f 149) ∧ f 153 = sel (f 43 < f 146) (f 152) (f 43) ∧ f 154 = -f 19 ∧ f 155 = sel (f 43 < f 154) (f 26) (f 43) ∧ f 156 = f 26 - f 155 ∧ f 157 = (((3000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 158 = f 19 - f 157 ∧ f 159 = sel (f 43 < f 158) (f 43) (f 156) ∧ f 160 = sel (f 43 < f 153) (f 159) (f 43) ∧ f 161 = (((49) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 162 = f 11 * f 161 ∧ f 163 = f 10 * f 162 ∧ f 164 = f 19 - f 163 ∧ f 165 = sel (f 43 < f 164) (f 43) (f 160) ∧ f 166 = f 14 * f 17 ∧ f 167 = f 166 - f 13 ∧ f 168 = sel (f 43 < f 167) (f 43) (f 165) ∧ f 169 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k5 E).1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 43 < f 144) (f 43) (f 143) := (S5 E).1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 43 < f 139) (f 145) (f 43) := (S5 E).2.1
theorem r147 (E : Eqs s u f) : f 147 = -f 18 := (S5 E).2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 43 < f 147) (f 26) (f 43) := (S5 E).2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 26 - f 148 := (S5 E).2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 18 - f 150 := (S5 E).2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 43 < f 151) (f 43) (f 149) := (S5 E).2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 43 < f 146) (f 152) (f 43) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = -f 19 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 43 < f 154) (f 26) (f 43) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 26 - f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = (((3000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 19 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 43 < f 158) (f 43) (f 156) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 43 < f 153) (f 159) (f 43) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = (((49) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 11 * f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 10 * f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 19 - f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 43 < f 164) (f 43) (f 160) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 14 * f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 166 - f 13 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 43 < f 167) (f 43) (f 165) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 170 = f 22 * f 169 ∧ f 171 = f 170 - f 47 ∧ f 172 = sel (f 43 < f 171) (f 26) (f 43) ∧ f 173 = f 26 - f 172 ∧ f 174 = f 44 - f 22 ∧ f 175 = sel (f 43 < f 174) (f 43) (f 173) ∧ f 176 = f 47 - f 0 ∧ f 177 = f 22 - f 176 ∧ f 178 = sel (f 43 < f 177) (f 43) (f 175) ∧ f 179 = sel (f 43 < f 168) (f 178) (f 43) ∧ f 180 = (((195) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 181 = f 180 - f 1 ∧ f 182 = sel (f 43 < f 181) (f 26) (f 43) ∧ f 183 = f 26 - f 182 ∧ f 184 = (((540) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 185 = f 1 - f 184 ∧ f 186 = sel (f 43 < f 185) (f 43) (f 183) ∧ f 187 = f 51 - f 41 ∧ f 188 = sel (f 43 < f 187) (f 26) (f 43) ∧ f 189 = f 26 - f 188 ∧ f 190 = sel (f 43 < f 186) (f 189) (f 43) ∧ f 191 = f 54 - f 1 ∧ f 192 = f 41 - f 191 ∧ f 193 = sel (f 43 < f 192) (f 26) (f 43) ∧ f 194 = f 26 - f 193 ∧ True := (k6 E).1
theorem r170 (E : Eqs s u f) : f 170 = f 22 * f 169 := (S6 E).1
theorem r171 (E : Eqs s u f) : f 171 = f 170 - f 47 := (S6 E).2.1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 43 < f 171) (f 26) (f 43) := (S6 E).2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 26 - f 172 := (S6 E).2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 44 - f 22 := (S6 E).2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 43 < f 174) (f 43) (f 173) := (S6 E).2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 47 - f 0 := (S6 E).2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 22 - f 176 := (S6 E).2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 43 < f 177) (f 43) (f 175) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 43 < f 168) (f 178) (f 43) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = (((195) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 180 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 43 < f 181) (f 26) (f 43) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 26 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = (((540) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 1 - f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 43 < f 185) (f 43) (f 183) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 51 - f 41 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 43 < f 187) (f 26) (f 43) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 26 - f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 43 < f 186) (f 189) (f 43) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 54 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 41 - f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 43 < f 192) (f 26) (f 43) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 26 - f 193 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 195 = sel (f 43 < f 190) (f 194) (f 43) ∧ f 196 = sel (f 43 < f 179) (f 195) (f 43) ∧ f 197 = f 42 * f 169 ∧ f 198 = f 58 - f 197 ∧ f 199 = sel (f 43 < f 198) (f 26) (f 43) ∧ f 200 = f 26 - f 199 ∧ f 201 = f 197 - f 62 ∧ f 202 = sel (f 43 < f 201) (f 43) (f 200) ∧ f 203 = f 59 - f 42 ∧ f 204 = sel (f 43 < f 203) (f 43) (f 202) ∧ f 205 = f 62 - f 2 ∧ f 206 = f 42 - f 205 ∧ f 207 = sel (f 43 < f 206) (f 43) (f 204) ∧ f 208 = sel (f 43 < f 196) (f 207) (f 43) ∧ f 209 = |f 0| ∧ f 210 = |f 1| ∧ f 211 = f 209 + f 210 ∧ f 212 = |f 2| ∧ f 213 = f 211 + f 212 ∧ f 214 = |f 3| ∧ f 215 = f 213 + f 214 ∧ f 216 = |f 7| ∧ f 217 = f 215 + f 216 ∧ f 218 = |f 8| ∧ f 219 = f 217 + f 218 ∧ True := (k7 E).1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 43 < f 190) (f 194) (f 43) := (S7 E).1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 43 < f 179) (f 195) (f 43) := (S7 E).2.1
theorem r197 (E : Eqs s u f) : f 197 = f 42 * f 169 := (S7 E).2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 58 - f 197 := (S7 E).2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 43 < f 198) (f 26) (f 43) := (S7 E).2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 26 - f 199 := (S7 E).2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 197 - f 62 := (S7 E).2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 43 < f 201) (f 43) (f 200) := (S7 E).2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 59 - f 42 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 43 < f 203) (f 43) (f 202) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 62 - f 2 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 42 - f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 43 < f 206) (f 43) (f 204) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 43 < f 196) (f 207) (f 43) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 209 + f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 211 + f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 213 + f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 215 + f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = f 217 + f 218 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 220 = |f 9| ∧ f 221 = f 219 + f 220 ∧ f 222 = |f 10| ∧ f 223 = f 221 + f 222 ∧ f 224 = |f 11| ∧ f 225 = f 223 + f 224 ∧ f 226 = |f 12| ∧ f 227 = f 225 + f 226 ∧ f 228 = |f 13| ∧ f 229 = f 227 + f 228 ∧ f 230 = |f 14| ∧ f 231 = f 229 + f 230 ∧ f 232 = |f 15| ∧ f 233 = f 231 + f 232 ∧ f 234 = |f 16| ∧ f 235 = f 233 + f 234 ∧ f 236 = |f 17| ∧ f 237 = f 235 + f 236 ∧ f 238 = |f 18| ∧ f 239 = f 237 + f 238 ∧ f 240 = |f 19| ∧ f 241 = f 239 + f 240 ∧ f 242 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 243 = f 242 - f 241 ∧ f 244 = sel (f 43 < f 243) (f 26) (f 43) ∧ True := (k8 E).1
theorem r220 (E : Eqs s u f) : f 220 = |f 9| := (S8 E).1
theorem r221 (E : Eqs s u f) : f 221 = f 219 + f 220 := (S8 E).2.1
theorem r222 (E : Eqs s u f) : f 222 = |f 10| := (S8 E).2.2.1
theorem r223 (E : Eqs s u f) : f 223 = f 221 + f 222 := (S8 E).2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = |f 11| := (S8 E).2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 223 + f 224 := (S8 E).2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 12| := (S8 E).2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 225 + f 226 := (S8 E).2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = |f 13| := (S8 E).2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 227 + f 228 := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = |f 14| := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 229 + f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 231 + f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 233 + f 234 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 235 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 237 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = |f 19| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 239 + f 240 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = f 242 - f 241 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 43 < f 243) (f 26) (f 43) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 245 = -f 7 ∧ f 246 = sel (f 43 < f 245) (f 43) (f 244) ∧ f 247 = sel (f 43 < f 7) (f 43) (f 246) ∧ f 248 = sel (f 43 < f 247) (f 208) (f 43) ∧ f 249 = sel (f 43 < f 248) (f 23) (f 0) ∧ f 250 = f 1 + f 41 ∧ f 251 = sel (f 43 < f 248) (f 250) (f 1) ∧ f 252 = f 2 + f 42 ∧ f 253 = sel (f 43 < f 248) (f 252) (f 2) ∧ f 254 = f 16 - f 250 ∧ f 255 = sel (f 43 < f 254) (f 3) (f 26) ∧ f 256 = sel (f 43 < f 248) (f 255) (f 3) ∧ f 257 = (((3141592653589793) : ℤ) : ℝ) / ((500000000000000 : ℕ) : ℝ) ∧ f 258 = f 8 * f 257 ∧ f 259 = f 9 * f 258 ∧ f 260 = sel (f 43 < f 248) (f 259) (f 4) ∧ f 261 = sel (f 43 < f 248) (f 33) (f 5) ∧ f 262 = (f 33)⁻¹ ∧ f 263 = f 25 * f 262 ∧ f 264 = sel (f 43 < f 248) (f 263) (f 6) ∧ f 265 = sel (f 43 < f 248) (f 43) (f 26) ∧ f 266 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 267 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 268 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 269 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ True := (k9 E).1
theorem r245 (E : Eqs s u f) : f 245 = -f 7 := (S9 E).1
theorem r246 (E : Eqs s u f) : f 246 = sel (f 43 < f 245) (f 43) (f 244) := (S9 E).2.1
theorem r247 (E : Eqs s u f) : f 247 = sel (f 43 < f 7) (f 43) (f 246) := (S9 E).2.2.1
theorem r248 (E : Eqs s u f) : f 248 = sel (f 43 < f 247) (f 208) (f 43) := (S9 E).2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = sel (f 43 < f 248) (f 23) (f 0) := (S9 E).2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = f 1 + f 41 := (S9 E).2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = sel (f 43 < f 248) (f 250) (f 1) := (S9 E).2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = f 2 + f 42 := (S9 E).2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = sel (f 43 < f 248) (f 252) (f 2) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = f 16 - f 250 := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = sel (f 43 < f 254) (f 3) (f 26) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = sel (f 43 < f 248) (f 255) (f 3) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = (((3141592653589793) : ℤ) : ℝ) / ((500000000000000 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = f 8 * f 257 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = f 9 * f 258 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = sel (f 43 < f 248) (f 259) (f 4) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = sel (f 43 < f 248) (f 33) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = (f 33)⁻¹ := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = f 25 * f 262 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = sel (f 43 < f 248) (f 263) (f 6) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = sel (f 43 < f 248) (f 43) (f 26) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 270 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 271 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 272 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 273 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 274 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ True := a10 E
theorem r270 (E : Eqs s u f) : f 270 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S10 E).1
theorem r271 (E : Eqs s u f) : f 271 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S10 E).2.1
theorem r272 (E : Eqs s u f) : f 272 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S10 E).2.2.1
theorem r273 (E : Eqs s u f) : f 273 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S10 E).2.2.2.1
theorem r274 (E : Eqs s u f) : f 274 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S10 E).2.2.2.2.1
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
theorem n26 (E : Eqs s u f) : f 26 = (1:ℝ) := lit_of (r26 E) (by norm_num)
theorem n43 (E : Eqs s u f) : f 43 = (0:ℝ) := lit_of (r43 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (2:ℝ) := lit_of (r47 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (270:ℝ) := lit_of (r50 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (390:ℝ) := lit_of (r54 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (-50000:ℝ) := lit_of (r58 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (500000:ℝ) := lit_of (r62 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (1/2000:ℝ) := lit_of (r72 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (1/20:ℝ) := lit_of (r76 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (4/5:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (5:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (5000:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (1/5:ℝ) := lit_of (r95 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (6/5:ℝ) := lit_of (r99 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (1/1000:ℝ) := lit_of (r103 E) (by norm_num)
theorem n107 (E : Eqs s u f) : f 107 = (2/25:ℝ) := lit_of (r107 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (1/10:ℝ) := lit_of (r117 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (200:ℝ) := lit_of (r121 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (275:ℝ) := lit_of (r125 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (330:ℝ) := lit_of (r129 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (385:ℝ) := lit_of (r136 E) (by norm_num)
theorem n140 (E : Eqs s u f) : f 140 = (1/10000:ℝ) := lit_of (r140 E) (by norm_num)
theorem n150 (E : Eqs s u f) : f 150 = (300:ℝ) := lit_of (r150 E) (by norm_num)
theorem n157 (E : Eqs s u f) : f 157 = (3000:ℝ) := lit_of (r157 E) (by norm_num)
theorem n161 (E : Eqs s u f) : f 161 = (49/50:ℝ) := lit_of (r161 E) (by norm_num)
theorem n169 (E : Eqs s u f) : f 169 = (4:ℝ) := lit_of (r169 E) (by norm_num)
theorem n180 (E : Eqs s u f) : f 180 = (195:ℝ) := lit_of (r180 E) (by norm_num)
theorem n184 (E : Eqs s u f) : f 184 = (540:ℝ) := lit_of (r184 E) (by norm_num)
theorem n242 (E : Eqs s u f) : f 242 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r242 E) (by norm_num)
theorem n257 (E : Eqs s u f) : f 257 = (3141592653589793/500000000000000:ℝ) := lit_of (r257 E) (by norm_num)
theorem n266 (E : Eqs s u f) : f 266 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r266 E) (by norm_num)
theorem n267 (E : Eqs s u f) : f 267 = (3602879701896397/72057594037927936:ℝ) := lit_of (r267 E) (by norm_num)
theorem n268 (E : Eqs s u f) : f 268 = (3602879701896397/4503599627370496:ℝ) := lit_of (r268 E) (by norm_num)
theorem n269 (E : Eqs s u f) : f 269 = (3602879701896397/18014398509481984:ℝ) := lit_of (r269 E) (by norm_num)
theorem n270 (E : Eqs s u f) : f 270 = (5404319552844595/4503599627370496:ℝ) := lit_of (r270 E) (by norm_num)
theorem n271 (E : Eqs s u f) : f 271 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r271 E) (by norm_num)
theorem n272 (E : Eqs s u f) : f 272 = (5764607523034235/72057594037927936:ℝ) := lit_of (r272 E) (by norm_num)
theorem n273 (E : Eqs s u f) : f 273 = (3602879701896397/36028797018963968:ℝ) := lit_of (r273 E) (by norm_num)
theorem n274 (E : Eqs s u f) : f 274 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r274 E) (by norm_num)
def P45 (f : ℕ → ℝ) : Prop := (f 43 < f 44)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n26 E) (n43 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n26 E) (b45 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 48) ∧ P46 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n43 E) (b46 E)
def P52 (f : ℕ → ℝ) : Prop := (f 43 < f 51)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n26 E) (n43 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n26 E) (b52 E)
def P56 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 55) ∧ P53 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and_not (r56 E) Iff.rfl (n43 E) (b53 E)
def P57 (f : ℕ → ℝ) : Prop := P49 f ∧ P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and (r57 E) ((gt_zero (n43 E) rfl).trans (says_pos (b49 E))) (b56 E) (n43 E)
def P60 (f : ℕ → ℝ) : Prop := (f 43 < f 59)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n26 E) (n43 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n26 E) (b60 E)
def P64 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 63) ∧ P61 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n43 E) (b61 E)
def P65 (f : ℕ → ℝ) : Prop := P57 f ∧ P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and (r65 E) ((gt_zero (n43 E) rfl).trans (says_pos (b57 E))) (b64 E) (n43 E)
def P67 (f : ℕ → ℝ) : Prop := (f 43 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n26 E) (n43 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n26 E) (b67 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 69) ∧ P68 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n43 E) (b68 E)
def P71 (f : ℕ → ℝ) : Prop := P65 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n43 E) rfl).trans (says_pos (b65 E))) (b70 E) (n43 E)
def P74 (f : ℕ → ℝ) : Prop := (f 43 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n26 E) (n43 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n26 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n43 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := P71 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n43 E) rfl).trans (says_pos (b71 E))) (b78 E) (n43 E)
def P81 (f : ℕ → ℝ) : Prop := (f 43 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n26 E) (n43 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n26 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n43 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := P79 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n43 E) rfl).trans (says_pos (b79 E))) (b85 E) (n43 E)
def P89 (f : ℕ → ℝ) : Prop := (f 43 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n26 E) (n43 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n26 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 92) ∧ P90 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n43 E) (b90 E)
def P94 (f : ℕ → ℝ) : Prop := P86 f ∧ P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and (r94 E) ((gt_zero (n43 E) rfl).trans (says_pos (b86 E))) (b93 E) (n43 E)
def P97 (f : ℕ → ℝ) : Prop := (f 43 < f 96)
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_if (r97 E) (n26 E) (n43 E) Iff.rfl
def P98 (f : ℕ → ℝ) : Prop := ¬P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_not (r98 E) (n26 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 100) ∧ P98 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and_not (r101 E) Iff.rfl (n43 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := P94 f ∧ P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and (r102 E) ((gt_zero (n43 E) rfl).trans (says_pos (b94 E))) (b101 E) (n43 E)
def P105 (f : ℕ → ℝ) : Prop := (f 43 < f 104)
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_if (r105 E) (n26 E) (n43 E) Iff.rfl
def P106 (f : ℕ → ℝ) : Prop := ¬P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_not (r106 E) (n26 E) (b105 E)
def P109 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 108) ∧ P106 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and_not (r109 E) Iff.rfl (n43 E) (b106 E)
def P110 (f : ℕ → ℝ) : Prop := P102 f ∧ P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_and (r110 E) ((gt_zero (n43 E) rfl).trans (says_pos (b102 E))) (b109 E) (n43 E)
def P112 (f : ℕ → ℝ) : Prop := (f 43 < f 111)
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_if (r112 E) (n26 E) (n43 E) Iff.rfl
def P113 (f : ℕ → ℝ) : Prop := ¬P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_not (r113 E) (n26 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 114) ∧ P113 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and_not (r115 E) Iff.rfl (n43 E) (b113 E)
def P116 (f : ℕ → ℝ) : Prop := P110 f ∧ P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and (r116 E) ((gt_zero (n43 E) rfl).trans (says_pos (b110 E))) (b115 E) (n43 E)
def P119 (f : ℕ → ℝ) : Prop := (f 43 < f 118)
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_if (r119 E) (n26 E) (n43 E) Iff.rfl
def P120 (f : ℕ → ℝ) : Prop := ¬P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_not (r120 E) (n26 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 122) ∧ P120 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and_not (r123 E) Iff.rfl (n43 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := P116 f ∧ P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and (r124 E) ((gt_zero (n43 E) rfl).trans (says_pos (b116 E))) (b123 E) (n43 E)
def P127 (f : ℕ → ℝ) : Prop := (f 43 < f 126)
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_if (r127 E) (n26 E) (n43 E) Iff.rfl
def P128 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_not (r128 E) (n26 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 130) ∧ P128 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and_not (r131 E) Iff.rfl (n43 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := P124 f ∧ P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and (r132 E) ((gt_zero (n43 E) rfl).trans (says_pos (b124 E))) (b131 E) (n43 E)
def P134 (f : ℕ → ℝ) : Prop := (f 43 < f 133)
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_if (r134 E) (n26 E) (n43 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_not (r135 E) (n26 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 137) ∧ P135 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n43 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := P132 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n43 E) rfl).trans (says_pos (b132 E))) (b138 E) (n43 E)
def P142 (f : ℕ → ℝ) : Prop := (f 43 < f 141)
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_if (r142 E) (n26 E) (n43 E) Iff.rfl
def P143 (f : ℕ → ℝ) : Prop := ¬P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_not (r143 E) (n26 E) (b142 E)
def P145 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 144) ∧ P143 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and_not (r145 E) Iff.rfl (n43 E) (b143 E)
def P146 (f : ℕ → ℝ) : Prop := P139 f ∧ P145 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and (r146 E) ((gt_zero (n43 E) rfl).trans (says_pos (b139 E))) (b145 E) (n43 E)
def P148 (f : ℕ → ℝ) : Prop := (f 43 < f 147)
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_if (r148 E) (n26 E) (n43 E) Iff.rfl
def P149 (f : ℕ → ℝ) : Prop := ¬P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_not (r149 E) (n26 E) (b148 E)
def P152 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 151) ∧ P149 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_and_not (r152 E) Iff.rfl (n43 E) (b149 E)
def P153 (f : ℕ → ℝ) : Prop := P146 f ∧ P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and (r153 E) ((gt_zero (n43 E) rfl).trans (says_pos (b146 E))) (b152 E) (n43 E)
def P155 (f : ℕ → ℝ) : Prop := (f 43 < f 154)
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_if (r155 E) (n26 E) (n43 E) Iff.rfl
def P156 (f : ℕ → ℝ) : Prop := ¬P155 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_not (r156 E) (n26 E) (b155 E)
def P159 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 158) ∧ P156 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_and_not (r159 E) Iff.rfl (n43 E) (b156 E)
def P160 (f : ℕ → ℝ) : Prop := P153 f ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and (r160 E) ((gt_zero (n43 E) rfl).trans (says_pos (b153 E))) (b159 E) (n43 E)
def P165 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 164) ∧ P160 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_and_not (r165 E) Iff.rfl (n43 E) (b160 E)
def P168 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 167) ∧ P165 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and_not (r168 E) Iff.rfl (n43 E) (b165 E)
def P172 (f : ℕ → ℝ) : Prop := (f 43 < f 171)
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_if (r172 E) (n26 E) (n43 E) Iff.rfl
def P173 (f : ℕ → ℝ) : Prop := ¬P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_not (r173 E) (n26 E) (b172 E)
def P175 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 174) ∧ P173 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and_not (r175 E) Iff.rfl (n43 E) (b173 E)
def P178 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 177) ∧ P175 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_and_not (r178 E) Iff.rfl (n43 E) (b175 E)
def P179 (f : ℕ → ℝ) : Prop := P168 f ∧ P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_and (r179 E) ((gt_zero (n43 E) rfl).trans (says_pos (b168 E))) (b178 E) (n43 E)
def P182 (f : ℕ → ℝ) : Prop := (f 43 < f 181)
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_if (r182 E) (n26 E) (n43 E) Iff.rfl
def P183 (f : ℕ → ℝ) : Prop := ¬P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_not (r183 E) (n26 E) (b182 E)
def P186 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 185) ∧ P183 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_and_not (r186 E) Iff.rfl (n43 E) (b183 E)
def P188 (f : ℕ → ℝ) : Prop := (f 43 < f 187)
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_if (r188 E) (n26 E) (n43 E) Iff.rfl
def P189 (f : ℕ → ℝ) : Prop := ¬P188 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_not (r189 E) (n26 E) (b188 E)
def P190 (f : ℕ → ℝ) : Prop := P186 f ∧ P189 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_and (r190 E) ((gt_zero (n43 E) rfl).trans (says_pos (b186 E))) (b189 E) (n43 E)
def P193 (f : ℕ → ℝ) : Prop := (f 43 < f 192)
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_if (r193 E) (n26 E) (n43 E) Iff.rfl
def P194 (f : ℕ → ℝ) : Prop := ¬P193 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_not (r194 E) (n26 E) (b193 E)
def P195 (f : ℕ → ℝ) : Prop := P190 f ∧ P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and (r195 E) ((gt_zero (n43 E) rfl).trans (says_pos (b190 E))) (b194 E) (n43 E)
def P196 (f : ℕ → ℝ) : Prop := P179 f ∧ P195 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and (r196 E) ((gt_zero (n43 E) rfl).trans (says_pos (b179 E))) (b195 E) (n43 E)
def P199 (f : ℕ → ℝ) : Prop := (f 43 < f 198)
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_if (r199 E) (n26 E) (n43 E) Iff.rfl
def P200 (f : ℕ → ℝ) : Prop := ¬P199 f
theorem b200 (E : Eqs s u f) : Says (f 200) (P200 f) := says_not (r200 E) (n26 E) (b199 E)
def P202 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 201) ∧ P200 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_and_not (r202 E) Iff.rfl (n43 E) (b200 E)
def P204 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 203) ∧ P202 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and_not (r204 E) Iff.rfl (n43 E) (b202 E)
def P207 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 206) ∧ P204 f
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_and_not (r207 E) Iff.rfl (n43 E) (b204 E)
def P208 (f : ℕ → ℝ) : Prop := P196 f ∧ P207 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_and (r208 E) ((gt_zero (n43 E) rfl).trans (says_pos (b196 E))) (b207 E) (n43 E)
def P244 (f : ℕ → ℝ) : Prop := (f 43 < f 243)
theorem b244 (E : Eqs s u f) : Says (f 244) (P244 f) := says_if (r244 E) (n26 E) (n43 E) Iff.rfl
def P246 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 245) ∧ P244 f
theorem b246 (E : Eqs s u f) : Says (f 246) (P246 f) := says_and_not (r246 E) Iff.rfl (n43 E) (b244 E)
def P247 (f : ℕ → ℝ) : Prop := ¬(f 43 < f 7) ∧ P246 f
theorem b247 (E : Eqs s u f) : Says (f 247) (P247 f) := says_and_not (r247 E) Iff.rfl (n43 E) (b246 E)
def P248 (f : ℕ → ℝ) : Prop := P247 f ∧ P208 f
theorem b248 (E : Eqs s u f) : Says (f 248) (P248 f) := says_and (r248 E) ((gt_zero (n43 E) rfl).trans (says_pos (b247 E))) (b208 E) (n43 E)
def P265 (f : ℕ → ℝ) : Prop := ¬P248 f
theorem b265 (E : Eqs s u f) : Says (f 265) (P265 f) := says_unless (r265 E) (n43 E) (n26 E) ((gt_zero (n43 E) rfl).trans (says_pos (b248 E)))
noncomputable def p44 (s u : ℕ → ℝ) : ℝ := (-(s 0))
theorem t44 (E : Eqs s u f) : f 44 = (p44 s u) := (neg_of (r44 E) (l0 E))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 43 < f 44) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((t44 E).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 43 < f 48) ↔ ((s 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r48 E) (l0 E) (n47 E))))
noncomputable def p51 (s u : ℕ → ℝ) : ℝ := ((270:ℝ) - (s 1))
theorem t51 (E : Eqs s u f) : f 51 = (p51 s u) := (sub_of (r51 E) (n50 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 43 < f 51) ↔ ((270:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (t51 E)))
theorem g3 (E : Eqs s u f) : ¬(f 43 < f 55) ↔ ((s 1) ≤ (390:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r55 E) (l1 E) (n54 E))))
noncomputable def p59 (s u : ℕ → ℝ) : ℝ := ((-50000:ℝ) - (s 2))
theorem t59 (E : Eqs s u f) : f 59 = (p59 s u) := (sub_of (r59 E) (n58 E) (l2 E))
theorem g4 (E : Eqs s u f) : ¬(f 43 < f 59) ↔ ((-50000:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (t59 E)))
theorem g5 (E : Eqs s u f) : ¬(f 43 < f 63) ↔ ((s 2) ≤ (500000:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r63 E) (l2 E) (n62 E))))
theorem g6 (E : Eqs s u f) : ¬(f 43 < f 66) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((neg_of (r66 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 43 < f 69) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r69 E) (l3 E) (n26 E))))
theorem g8 (E : Eqs s u f) : ¬(f 43 < f 73) ↔ ((1/2000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r73 E) (n72 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 43 < f 77) ↔ ((u 0) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r77 E) (l8 E) (n76 E))))
theorem g10 (E : Eqs s u f) : ¬(f 43 < f 80) ↔ ((1/20:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r80 E) (n76 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 43 < f 84) ↔ ((u 1) ≤ (4/5:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r84 E) (l9 E) (n83 E))))
theorem g12 (E : Eqs s u f) : ¬(f 43 < f 88) ↔ ((5:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 43 < f 92) ↔ ((u 2) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r92 E) (l10 E) (n91 E))))
theorem g14 (E : Eqs s u f) : ¬(f 43 < f 96) ↔ ((1/5:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r96 E) (n95 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 43 < f 100) ↔ ((u 3) ≤ (6/5:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r100 E) (l11 E) (n99 E))))
theorem g16 (E : Eqs s u f) : ¬(f 43 < f 104) ↔ ((1/1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r104 E) (n103 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 43 < f 108) ↔ ((u 4) ≤ (2/25:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r108 E) (l12 E) (n107 E))))
theorem g18 (E : Eqs s u f) : ¬(f 43 < f 111) ↔ ((5:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r111 E) (n87 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 43 < f 114) ↔ ((u 5) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r114 E) (l13 E) (n91 E))))
theorem g20 (E : Eqs s u f) : ¬(f 43 < f 118) ↔ ((1/10:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r118 E) (n117 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 43 < f 122) ↔ ((u 6) ≤ (200:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r122 E) (l14 E) (n121 E))))
theorem g22 (E : Eqs s u f) : ¬(f 43 < f 126) ↔ ((275:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r126 E) (n125 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 43 < f 130) ↔ ((u 7) ≤ (330:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r130 E) (l15 E) (n129 E))))
theorem g24 (E : Eqs s u f) : ¬(f 43 < f 133) ↔ ((330:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r133 E) (n129 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 43 < f 137) ↔ ((u 8) ≤ (385:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r137 E) (l16 E) (n136 E))))
theorem g26 (E : Eqs s u f) : ¬(f 43 < f 141) ↔ ((1/10000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r141 E) (n140 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 43 < f 144) ↔ ((u 9) ≤ (1:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r144 E) (l17 E) (n26 E))))
theorem g28 (E : Eqs s u f) : ¬(f 43 < f 147) ↔ ((0:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((neg_of (r147 E) (l18 E)).trans (e0 (u 10)))))
theorem g29 (E : Eqs s u f) : ¬(f 43 < f 151) ↔ ((u 10) ≤ (300:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r151 E) (l18 E) (n150 E))))
theorem g30 (E : Eqs s u f) : ¬(f 43 < f 154) ↔ ((0:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((neg_of (r154 E) (l19 E)).trans (e0 (u 11)))))
theorem g31 (E : Eqs s u f) : ¬(f 43 < f 158) ↔ ((u 11) ≤ (3000:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r158 E) (l19 E) (n157 E))))
theorem g32 (E : Eqs s u f) : ¬(f 43 < f 245) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((neg_of (r245 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 43 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem e2 (x0 x1 x2 : ℝ) : (x0 - (x1 * (x2 * (49/50:ℝ)))) = (x0 - (((49/50:ℝ) * x2) * x1)) := by field_identity
theorem g34 (E : Eqs s u f) : ¬(f 43 < f 164) ↔ ((u 11) ≤ (((49/50:ℝ) * (u 3)) * (u 2))) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r164 E) (l19 E) (mul_of (r163 E) (l10 E) (mul_of (r162 E) (l11 E) (n161 E)))).trans (e2 (u 11) (u 2) (u 3)))))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 43 < f 167) ↔ (((u 9) * (u 6)) ≤ (u 5)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r167 E) (mul_of (r166 E) (l14 E) (l17 E)) (l13 E)).trans (e3 (u 6) (u 9) (u 5)))))
theorem e4 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x2 * x1) * x0) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c1 s u) := ((mul_of (r21 E) (l9 E) (mul_of (r20 E) (l8 E) (l18 E))).trans (e4 (u 1) (u 0) (u 10)))
theorem t22 (E : Eqs s u f) : f 22 = (c2 s u) := (mul_of (r22 E) (l17 E) (t21 E))
theorem e5 (x0 : ℝ) : ((x0 * (4:ℝ)) - (2:ℝ)) = (((4:ℝ) * x0) - (2:ℝ)) := by field_identity
theorem g36 (E : Eqs s u f) : ¬(f 43 < f 171) ↔ (((4:ℝ) * (c2 s u)) ≤ (2:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r171 E) (mul_of (r170 E) (t22 E) (n169 E)) (n47 E)).trans (e5 (c2 s u)))))
theorem e6 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g37 (E : Eqs s u f) : ¬(f 43 < f 174) ↔ (((0:ℝ) - (s 0)) ≤ (c2 s u)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r174 E) (t44 E) (t22 E)).trans (e6 (s 0) (c2 s u)))))
theorem g38 (E : Eqs s u f) : ¬(f 43 < f 177) ↔ ((c2 s u) ≤ ((2:ℝ) - (s 0))) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r177 E) (t22 E) (sub_of (r176 E) (n47 E) (l0 E)))))
theorem e7 (x0 : ℝ) : ((195:ℝ) - x0) = (((1/2:ℝ) * (390:ℝ)) - x0) := by field_identity
theorem g39 (E : Eqs s u f) : ¬(f 43 < f 181) ↔ (((1/2:ℝ) * (390:ℝ)) ≤ (s 1)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r181 E) (n180 E) (l1 E)).trans (e7 (s 1)))))
theorem e8 (x0 : ℝ) : (x0 - (540:ℝ)) = (x0 - ((2:ℝ) * (270:ℝ))) := by field_identity
theorem g40 (E : Eqs s u f) : ¬(f 43 < f 185) ↔ ((s 1) ≤ ((2:ℝ) * (270:ℝ))) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r185 E) (l1 E) (n184 E)).trans (e8 (s 1)))))
theorem t25 (E : Eqs s u f) : f 25 = (c4 s u) := ((mul_of (r25 E) (l9 E) (mul_of (r24 E) (l8 E) (l19 E))).trans (e4 (u 1) (u 0) (u 11)))
theorem e9 (x0 : ℝ) : ((1:ℝ) + (x0 * x0)) = ((1:ℝ) + (x0 ^ 2)) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c0 s u) := (sqrt_of (r29 E) ((add_of (r28 E) (n26 E) (mul_of (r27 E) (l9 E) (l9 E))).trans (e9 (u 1))))
theorem t30 (E : Eqs s u f) : f 30 = (c5 s u) := (mul_of (r30 E) (t25 E) (t29 E))
theorem e10 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x1 * x2) * x0) := by field_identity
theorem t32 (E : Eqs s u f) : f 32 = (c6 s u) := ((mul_of (r32 E) (l10 E) (mul_of (r31 E) (l8 E) (l12 E))).trans (e10 (u 2) (u 0) (u 4)))
theorem t33 (E : Eqs s u f) : f 33 = (c7 s u) := (add_of (r33 E) (t30 E) (t32 E))
theorem t34 (E : Eqs s u f) : f 34 = (c8 s u) := (sub_of (r34 E) (t33 E) (t25 E))
theorem e11 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c9 s u) := ((mul_of (r35 E) (l18 E) (t34 E)).trans (e11 (u 10) (c8 s u)))
theorem t37 (E : Eqs s u f) : f 37 = (c10 s u) := (mul_of (r37 E) (l14 E) (sub_of (r36 E) (l1 E) (l15 E)))
theorem e12 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 - x2)) * (x3⁻¹)) = ((x0 * (x1 - x2)) / x3) := by field_identity
theorem t41 (E : Eqs s u f) : f 41 = (c11 s u) := ((mul_of (r41 E) (mul_of (r39 E) (l17 E) (sub_of (r38 E) (t35 E) (t37 E))) (rcp_of (r40 E) (l13 E))).trans (e12 (u 9) (c9 s u) (c10 s u) (u 5)))
theorem g41 (E : Eqs s u f) : ¬(f 43 < f 187) ↔ (((270:ℝ) - (s 1)) ≤ (c11 s u)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r187 E) (t51 E) (t41 E))))
theorem g42 (E : Eqs s u f) : ¬(f 43 < f 192) ↔ ((c11 s u) ≤ ((390:ℝ) - (s 1))) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r192 E) (t41 E) (sub_of (r191 E) (n54 E) (l1 E)))))
theorem t42 (E : Eqs s u f) : f 42 = (c13 s u) := (mul_of (r42 E) (l17 E) (t37 E))
noncomputable def p197 (s u : ℕ → ℝ) : ℝ := ((c13 s u) * (4:ℝ))
theorem t197 (E : Eqs s u f) : f 197 = (p197 s u) := (mul_of (r197 E) (t42 E) (n169 E))
theorem e13 (x0 : ℝ) : ((-50000:ℝ) - (x0 * (4:ℝ))) = ((-50000:ℝ) - ((4:ℝ) * x0)) := by field_identity
theorem g43 (E : Eqs s u f) : ¬(f 43 < f 198) ↔ ((-50000:ℝ) ≤ ((4:ℝ) * (c13 s u))) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r198 E) (n58 E) (t197 E)).trans (e13 (c13 s u)))))
theorem e14 (x0 : ℝ) : ((x0 * (4:ℝ)) - (500000:ℝ)) = (((4:ℝ) * x0) - (500000:ℝ)) := by field_identity
theorem g44 (E : Eqs s u f) : ¬(f 43 < f 201) ↔ (((4:ℝ) * (c13 s u)) ≤ (500000:ℝ)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff ((sub_of (r201 E) (t197 E) (n62 E)).trans (e14 (c13 s u)))))
theorem g45 (E : Eqs s u f) : ¬(f 43 < f 203) ↔ (((-50000:ℝ) - (s 2)) ≤ (c13 s u)) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r203 E) (t59 E) (t42 E))))
theorem g46 (E : Eqs s u f) : ¬(f 43 < f 206) ↔ ((c13 s u) ≤ ((500000:ℝ) - (s 2))) := ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r206 E) (t42 E) (sub_of (r205 E) (n62 E) (l2 E)))))
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (2:ℝ) := abs_le_of (r209 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (390:ℝ) := abs_le_of (r210 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (392:ℝ) := add_bound (r211 E) (m209 E h) (m210 E h) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (500000:ℝ) := abs_le_of (r212 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (500392:ℝ) := add_bound (r213 E) (m211 E h) (m212 E h) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (1:ℝ) := abs_le_of (r214 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (500393:ℝ) := add_bound (r215 E) (m213 E h) (m214 E h) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (0:ℝ) := abs_le_of (r216 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (500393:ℝ) := add_bound (r217 E) (m215 E h) (m216 E h) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (1/20:ℝ) := abs_le_of (r218 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (10007861/20:ℝ) := add_bound (r219 E) (m217 E h) (m218 E h) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (4/5:ℝ) := abs_le_of (r220 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (10007877/20:ℝ) := add_bound (r221 E) (m219 E h) (m220 E h) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (5000:ℝ) := abs_le_of (r222 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (10107877/20:ℝ) := add_bound (r223 E) (m221 E h) (m222 E h) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (6/5:ℝ) := abs_le_of (r224 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (10107901/20:ℝ) := add_bound (r225 E) (m223 E h) (m224 E h) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (2/25:ℝ) := abs_le_of (r226 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (50539513/100:ℝ) := add_bound (r227 E) (m225 E h) (m226 E h) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (5000:ℝ) := abs_le_of (r228 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (51039513/100:ℝ) := add_bound (r229 E) (m227 E h) (m228 E h) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (200:ℝ) := abs_le_of (r230 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (51059513/100:ℝ) := add_bound (r231 E) (m229 E h) (m230 E h) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (330:ℝ) := abs_le_of (r232 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (51092513/100:ℝ) := add_bound (r233 E) (m231 E h) (m232 E h) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (385:ℝ) := abs_le_of (r234 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (51131013/100:ℝ) := add_bound (r235 E) (m233 E h) (m234 E h) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (1:ℝ) := abs_le_of (r236 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (51131113/100:ℝ) := add_bound (r237 E) (m235 E h) (m236 E h) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (300:ℝ) := abs_le_of (r238 E) (l18 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (51161113/100:ℝ) := add_bound (r239 E) (m237 E h) (m238 E h) (by norm_num)
theorem m240 (E : Eqs s u f) (h : Valid s u) : f 240 ≤ (3000:ℝ) := abs_le_of (r240 E) (l19 E) h.1.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m241 (E : Eqs s u f) (h : Valid s u) : f 241 ≤ (51461113/100:ℝ) := add_bound (r241 E) (m239 E h) (m240 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P248 f) : Valid s u := by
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
  have q78 := q11.1
  have q79 := q11.2
  have q80 := q79.1
  have q81 := q79.2
  have q82 := q9.1
  have q83 := q9.2
  have q84 := q82.1
  have q85 := q82.2
  have q86 := q84.1
  have q87 := q84.2
  have q88 := q7.1
  have q89 := q7.2
  have q90 := q89.1
  have q91 := q89.2
  have q92 := q91.1
  have q93 := q91.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q49) (And.intro ((g3 E).1 q48) (And.intro ((g4 E).1 q51) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q53) ((g7 E).1 q52)))))))) (And.intro (And.intro ((g8 E).1 q55) (And.intro ((g9 E).1 q54) (And.intro ((g10 E).1 q57) (And.intro ((g11 E).1 q56) (And.intro ((g12 E).1 q59) (And.intro ((g13 E).1 q58) (And.intro ((g14 E).1 q61) ((g15 E).1 q60)))))))) (And.intro (And.intro ((g16 E).1 q63) (And.intro ((g17 E).1 q62) (And.intro ((g18 E).1 q65) (And.intro ((g19 E).1 q64) (And.intro ((g20 E).1 q67) (And.intro ((g21 E).1 q66) (And.intro ((g22 E).1 q69) ((g23 E).1 q68)))))))) (And.intro ((g24 E).1 q71) (And.intro ((g25 E).1 q70) (And.intro ((g26 E).1 q73) (And.intro ((g27 E).1 q72) (And.intro ((g28 E).1 q75) (And.intro ((g29 E).1 q74) (And.intro ((g30 E).1 q77) ((g31 E).1 q76))))))))))) (And.intro (And.intro ((g32 E).1 q4) (And.intro ((g33 E).1 q2) (And.intro ((g34 E).1 q14) (And.intro ((g35 E).1 q12) (And.intro ((g36 E).1 q81) (And.intro ((g37 E).1 q80) (And.intro ((g38 E).1 q78) ((g39 E).1 q87)))))))) (And.intro ((g40 E).1 q86) (And.intro ((g41 E).1 q85) (And.intro ((g42 E).1 q83) (And.intro ((g43 E).1 q93) (And.intro ((g44 E).1 q92) (And.intro ((g45 E).1 q90) ((g46 E).1 q88)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P248 f := by
  have v49 : P49 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v56 : P56 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v57 : P57 f := And.intro v49 v56
  have v64 : P64 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v65 : P65 f := And.intro v57 v64
  have v70 : P70 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v71 : P71 f := And.intro v65 v70
  have v78 : P78 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v79 : P79 f := And.intro v71 v78
  have v85 : P85 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v86 : P86 f := And.intro v79 v85
  have v93 : P93 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v94 : P94 f := And.intro v86 v93
  have v101 : P101 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v102 : P102 f := And.intro v94 v101
  have v109 : P109 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v110 : P110 f := And.intro v102 v109
  have v115 : P115 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v116 : P116 f := And.intro v110 v115
  have v123 : P123 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v124 : P124 f := And.intro v116 v123
  have v131 : P131 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v132 : P132 f := And.intro v124 v131
  have v138 : P138 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v139 : P139 f := And.intro v132 v138
  have v145 : P145 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v146 : P146 f := And.intro v139 v145
  have v152 : P152 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v153 : P153 f := And.intro v146 v152
  have v159 : P159 f := And.intro ((g31 E).2 h.1.2.2.2.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.2.2.2.2.2.2.1)
  have v160 : P160 f := And.intro v153 v159
  have v165 : P165 f := And.intro ((g34 E).2 h.2.1.2.2.1) v160
  have v168 : P168 f := And.intro ((g35 E).2 h.2.1.2.2.2.1) v165
  have v175 : P175 f := And.intro ((g37 E).2 h.2.1.2.2.2.2.2.1) ((g36 E).2 h.2.1.2.2.2.2.1)
  have v178 : P178 f := And.intro ((g38 E).2 h.2.1.2.2.2.2.2.2.1) v175
  have v179 : P179 f := And.intro v168 v178
  have v186 : P186 f := And.intro ((g40 E).2 h.2.2.1) ((g39 E).2 h.2.1.2.2.2.2.2.2.2)
  have v190 : P190 f := And.intro v186 ((g41 E).2 h.2.2.2.1)
  have v195 : P195 f := And.intro v190 ((g42 E).2 h.2.2.2.2.1)
  have v196 : P196 f := And.intro v179 v195
  have v202 : P202 f := And.intro ((g44 E).2 h.2.2.2.2.2.2.1) ((g43 E).2 h.2.2.2.2.2.1)
  have v204 : P204 f := And.intro ((g45 E).2 h.2.2.2.2.2.2.2.1) v202
  have v207 : P207 f := And.intro ((g46 E).2 h.2.2.2.2.2.2.2.2) v204
  have v208 : P208 f := And.intro v196 v207
  have v246 : P246 f := And.intro ((g32 E).2 h.2.1.1) ((gt_zero (n43 E) rfl).2 (fits (r243 E) (n242 E) (m241 E h) (by norm_num)))
  have v247 : P247 f := And.intro ((g33 E).2 h.2.1.2.1) v246
  have v248 : P248 f := And.intro v247 v208
  exact v248
theorem valid (E : Eqs s u f) : f 43 < f 248 ↔ Valid s u :=
  ((gt_zero (n43 E) rfl).trans (says_pos (b248 E))).trans ⟨back E, forth E⟩
theorem t23 (E : Eqs s u f) : f 23 = (c3 s u) := (add_of (r23 E) (l0 E) (t22 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 249 = (c17 s u) := (pick_yes (r249 E) (valid E) h).trans (t23 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 249 = (s 0) := (pick_no (r249 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t250 (E : Eqs s u f) : f 250 = (c12 s u) := (add_of (r250 E) (l1 E) (t41 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 251 = (c18 s u) := (pick_yes (r251 E) (valid E) h).trans (t250 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 251 = (s 1) := (pick_no (r251 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t252 (E : Eqs s u f) : f 252 = (c14 s u) := (add_of (r252 E) (l2 E) (t42 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 253 = (c19 s u) := (pick_yes (r253 E) (valid E) h).trans (t252 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 253 = (s 2) := (pick_no (r253 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t255 (E : Eqs s u f) : f 255 = (c23 s u) := (unless_of (r255 E) ((not_congr (gt_zero (n43 E) rfl)).trans (le_iff (sub_of (r254 E) (l16 E) (t250 E)))) (l3 E) (n26 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 256 = (c23 s u) := (pick_yes (r256 E) (valid E) h).trans (t255 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 256 = (s 3) := (pick_no (r256 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e15 (x0 x1 : ℝ) : (x0 * (x1 * (3141592653589793/500000000000000:ℝ))) = (((3141592653589793/500000000000000:ℝ) * x1) * x0) := by field_identity
theorem t259 (E : Eqs s u f) : f 259 = (c15 s u) := ((mul_of (r259 E) (l9 E) (mul_of (r258 E) (l8 E) (n257 E))).trans (e15 (u 1) (u 0)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 260 = (c20 s u) := (pick_yes (r260 E) (valid E) h).trans (t259 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 260 = (s 4) := (pick_no (r260 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 261 = (c21 s u) := (pick_yes (r261 E) (valid E) h).trans (t33 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 261 = (s 5) := (pick_no (r261 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e16 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t263 (E : Eqs s u f) : f 263 = (c16 s u) := ((mul_of (r263 E) (t25 E) (rcp_of (r262 E) (t33 E))).trans (e16 (c4 s u) (c7 s u)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 264 = (c22 s u) := (pick_yes (r264 E) (valid E) h).trans (t263 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 264 = (s 6) := (pick_no (r264 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 265 = (0:ℝ) := (pick_yes (r265 E) (valid E) h).trans (n43 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 265 = (1:ℝ) := (pick_no (r265 E) (valid E) h).trans (n26 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 60591460561242770023972406568011377318675762663939233079634775702316662548874657792 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 22320734451887029733446800657065354987277996887812619352418565842288573503504384 k = true → prog.defR s u k := closed_sound (C := 22320734451887029733446800657065354987277996887812619352418565842288573503504384) (K := []) (N := [13, 33]) (R := [28]) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5:ℝ)) h.1.2.2.1.2.2.1))) (And.intro (ne_of (t33 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c7 s u) from (add_pos_of_nonneg_of_pos (show (0:ℝ) ≤ (c5 s u) from (mul_nonneg (show (0:ℝ) ≤ (c4 s u) from (mul_nonneg (mul_nonneg (le_trans (le_refl (0:ℝ)) h.1.2.2.2.2.2.2.2.2.2.1) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.1))) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1)))) (le_of_lt (show (0:ℝ) < (c0 s u) from (Real.sqrt_pos.2 (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1) 2))))))) (show (0:ℝ) < (c6 s u) from (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5:ℝ)) h.1.2.1.2.2.2.2.1))))))) trivial)) (And.intro (nn_of (add_of (r28 (eqs s u)) (n26 (eqs s u)) (mul_of (r27 (eqs s u)) (l9 (eqs s u)) (l9 (eqs s u)))) (le_of_lt (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1))))) trivial)
theorem d196 (s u : ℕ → ℝ) : prog.defR s u 196 := (defR_ite (k := 176) (c := .gt) (a := 179) (b := 43) (x := 195) (y := 43) wf (by decide +kernel) (by decide +kernel) (dU s u 179 (by decide +kernel) (by decide +kernel)) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 100432095270646026332514272424295512348454089777594721370112) (K := []) (N := [13]) (R := [28]) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n43 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n43 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.2.2))) ((g35 (eqs s u)).1 (((gt_zero (n43 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1)))) trivial) (And.intro (nn_of (add_of (r28 (eqs s u)) (n26 (eqs s u)) (mul_of (r27 (eqs s u)) (l9 (eqs s u)) (l9 (eqs s u)))) (le_of_lt (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n43 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n43 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.1.1.1.2.2)))))) trivial) 195 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 43 (by decide +kernel) (by decide +kernel))))
theorem d208 (s u : ℕ → ℝ) : prog.defR s u 208 := (defR_ite (k := 188) (c := .gt) (a := 196) (b := 43) (x := 207) (y := 43) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 207 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 43 (by decide +kernel) (by decide +kernel))))
theorem d248 (s u : ℕ → ℝ) : prog.defR s u 248 := (defR_ite (k := 228) (c := .gt) (a := 247) (b := 43) (x := 208) (y := 43) wf (by decide +kernel) (by decide +kernel) (dU s u 247 (by decide +kernel) (by decide +kernel)) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t0 => (d208 s u)) (fun t0 => (dU s u 43 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 23 := (dU s u 23 (by decide +kernel) (by decide +kernel))
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 229) (c := .gt) (a := 248) (b := 43) (x := 23) (y := 0) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 250 := dV h 250 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 231) (c := .gt) (a := 248) (b := 43) (x := 250) (y := 1) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 252 := (dU s u 252 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 233) (c := .gt) (a := 248) (b := 43) (x := 252) (y := 2) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 255 := dV h 255 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 236) (c := .gt) (a := 248) (b := 43) (x := 255) (y := 3) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 259 := (dU s u 259 (by decide +kernel) (by decide +kernel))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 240) (c := .gt) (a := 248) (b := 43) (x := 259) (y := 4) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 33 := dV h 33 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 241) (c := .gt) (a := 248) (b := 43) (x := 33) (y := 5) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 263 := dV h 263 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 244) (c := .gt) (a := 248) (b := 43) (x := 263) (y := 6) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 43 := dV h 43 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 245) (c := .gt) (a := 248) (b := 43) (x := 43) (y := 26) wf (by decide +kernel) (by decide +kernel) (d248 s u) (dU s u 43 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 26 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 12 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 12 7 Valid next := judged

#print axioms verdict
