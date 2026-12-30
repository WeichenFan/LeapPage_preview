import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract screw_cap_torque_uncap, SHA-256 d8a3b56c8ba3e09a0c8bd138cc66c2a734ef219b11a37e908d688bbb749559d0. `s j` are the states, `u k` the inputs:
(s 0) theta_cap
(s 1) omega_cap
(s 2) u_gasket
(s 3) seal_broken
(s 4) F_preload
(s 5) T_motosh
(s 6) T_resist
(s 7) P_diss
(s 8) invalid
(u 0) I_cap
(u 1) k_gasket
(u 2) R_thread
(u 3) R_bear
(u 4) mu_Teff
(u 5) mu_B
(u 6) l_lead
(u 7) k_wrist
(u 8) c_rot
(u 9) dt
(u 10) T_wrist
-/

/-- F_cl -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) * (s 2))
/-- r_fric -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 4) * (u 2)) + ((u 5) * (u 3)))
/-- K_eff -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 7) + ((u 1) * ((u 6) ^ 2)))
/-- T_mot0 -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((c0 s u) * ((c1 s u) - (u 6)))
/-- r_om -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((((u 10) - ((u 7) * (s 0))) - (c3 s u)) - (((u 8) + ((u 9) * (c2 s u))) * (s 1))) / (((u 0) + ((u 9) * (u 8))) + (((u 9) ^ 2) * (c2 s u))))
/-- om_next -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c4 s u)))
/-- r_th -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- r_u -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((-(u 6)) * (c5 s u))
/-- th_next -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c6 s u)))
/-- u_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 9) * (c7 s u)))
/-- T_mot -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((c0 s u) * (c1 s u)) - (((u 1) * (c9 s u)) * (u 6)))
/-- next.theta_cap -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c6 s u)))
/-- next.omega_cap -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c4 s u)))
/-- next.u_gasket -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 9) * (c7 s u)))
/-- next.F_preload -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((u 1) * (c9 s u))
/-- next.T_motosh -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c10 s u)
/-- next.T_resist -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((((u 7) * (c8 s u)) + (c10 s u)) + ((u 8) * (c5 s u)))
/-- next.P_diss -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := ((((c0 s u) * (c1 s u)) + ((u 8) * (c5 s u))) * (c5 s u))
/-- next.seal_broken -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (sel ((c13 s u) ≤ (1/10000:ℝ)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (12:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (25:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (3/1000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/50:ℝ)) ∧ ((50000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (10000000:ℝ)) ∧ ((1/200:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (3/50:ℝ)) ∧ ((1/200:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (3/50:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((2/25:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (3/5:ℝ)) ∧ ((2/25:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (3/5:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/400:ℝ)) ∧ ((1/2:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (50:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/100:ℝ)) ∧ ((0:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (30:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 8)) ∧ ((s 8) ≤ (0:ℝ)) ∧ (((21/20:ℝ) * (u 6)) ≤ (c1 s u)) ∧ (((((21/20:ℝ) * (u 1)) * (u 6)) * ((c1 s u) - (u 6))) ≤ (u 7)) ∧ ((((4:ℝ) * ((u 9) ^ 2)) * ((u 7) + (((u 1) * (u 6)) * (c1 s u)))) ≤ (u 0)) ∧ ((((-(4:ℝ)) * (u 9)) * (c4 s u)) ≤ (25:ℝ)) ∧ (((-(u 9)) * (c4 s u)) ≤ (s 1)) ∧ ((((u 0) + ((u 9) * (u 8))) * (1/50:ℝ)) ≤ ((((u 0) + ((u 9) * (u 8))) * (c5 s u)) + ((((2:ℝ) * (u 9)) * (u 7)) * (s 0))))
def Requires1 (s u : ℕ → ℝ) : Prop := ((((4:ℝ) * (u 9)) * (c4 s u)) ≤ (25:ℝ)) ∧ (((u 9) * (c4 s u)) ≤ ((25:ℝ) - (s 1))) ∧ (((u 9) * (c6 s u)) ≤ ((12:ℝ) - (s 0))) ∧ (((-(u 9)) * (c7 s u)) ≤ (s 2))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c11 s u), (c12 s u), (c13 s u), (c18 s u), (c14 s u), (c15 s u), (c16 s u), (c17 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨9, 11, [
    .bin .mul 0 16,
    .bin .sub 19 20,
    .bin .mul 2 10,
    .bin .mul 11 13,
    .bin .mul 12 14,
    .bin .add 23 24,
    .bin .sub 25 15,
    .bin .mul 22 26,
    .bin .sub 21 27,
    .bin .mul 15 15,
    .bin .mul 10 29,
    .bin .add 16 30,
    .bin .mul 18 31,
    .bin .add 17 32,
    .bin .mul 1 33,
    .bin .sub 28 34,
    .bin .mul 17 18,
    .bin .add 9 36,
    .bin .mul 18 18,
    .bin .mul 31 38,
    .bin .add 37 39,
    .una .rcp 40,
    .bin .mul 35 41,
    .bin .mul 18 42,
    .bin .add 1 43,
    .bin .mul 18 44,
    .bin .add 0 45,
    .una .neg 15,
    .bin .mul 44 47,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 52 51 50 51,
    .bin .sub 50 53,
    .lit 0x4028000000000000 (12) 1,
    .bin .sub 0 55,
    .ite .gt 56 51 51 54,
    .una .neg 1,
    .ite .gt 58 51 50 51,
    .bin .sub 50 59,
    .lit 0x4039000000000000 (25) 1,
    .bin .sub 1 61,
    .ite .gt 62 51 51 60,
    .ite .gt 57 51 63 51,
    .una .neg 2,
    .ite .gt 65 51 50 51,
    .bin .sub 50 66,
    .lit 0x3f689374bc6a7efa (3) 1000,
    .bin .sub 2 68,
    .ite .gt 69 51 51 67,
    .ite .gt 64 51 70 51,
    .una .neg 3,
    .ite .gt 72 51 50 51,
    .bin .sub 50 73,
    .bin .sub 3 50,
    .ite .gt 75 51 51 74,
    .ite .gt 71 51 76 51,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 78 9,
    .ite .gt 79 51 50 51,
    .bin .sub 50 80,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 9 82,
    .ite .gt 83 51 51 81,
    .ite .gt 77 51 84 51,
    .lit 0x40e86a0000000000 (50000) 1,
    .bin .sub 86 10,
    .ite .gt 87 51 50 51,
    .bin .sub 50 88,
    .lit 0x416312d000000000 (10000000) 1,
    .bin .sub 10 90,
    .ite .gt 91 51 51 89,
    .ite .gt 85 51 92 51,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 94 11,
    .ite .gt 95 51 50 51,
    .bin .sub 50 96,
    .lit 0x3faeb851eb851eb8 (3) 50,
    .bin .sub 11 98,
    .ite .gt 99 51 51 97,
    .ite .gt 93 51 100 51,
    .bin .sub 94 12,
    .ite .gt 102 51 50 51,
    .bin .sub 50 103,
    .bin .sub 12 98,
    .ite .gt 105 51 51 104,
    .ite .gt 101 51 106 51,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 108 13,
    .ite .gt 109 51 50 51,
    .bin .sub 50 110,
    .lit 0x3fe3333333333333 (3) 5,
    .bin .sub 13 112,
    .ite .gt 113 51 51 111,
    .ite .gt 107 51 114 51,
    .bin .sub 108 14,
    .ite .gt 116 51 50 51,
    .bin .sub 50 117,
    .bin .sub 14 112,
    .ite .gt 119 51 51 118,
    .ite .gt 115 51 120 51,
    .bin .sub 49 15,
    .ite .gt 122 51 50 51,
    .bin .sub 50 123,
    .lit 0x3f647ae147ae147b (1) 400,
    .bin .sub 15 125,
    .ite .gt 126 51 51 124,
    .ite .gt 121 51 127 51,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 129 16,
    .ite .gt 130 51 50 51,
    .bin .sub 50 131,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 16 133,
    .ite .gt 134 51 51 132,
    .ite .gt 128 51 135 51,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 137 17,
    .ite .gt 138 51 50 51,
    .bin .sub 50 139,
    .bin .sub 17 50,
    .ite .gt 141 51 51 140,
    .ite .gt 136 51 142 51,
    .bin .sub 78 18,
    .ite .gt 144 51 50 51,
    .bin .sub 50 145,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 18 147,
    .ite .gt 148 51 51 146,
    .ite .gt 143 51 149 51,
    .una .neg 19,
    .ite .gt 151 51 50 51,
    .bin .sub 50 152,
    .lit 0x403e000000000000 (30) 1,
    .bin .sub 19 154,
    .ite .gt 155 51 51 153,
    .ite .gt 150 51 156 51,
    .lit 0x3ff0cccccccccccd (21) 20,
    .bin .mul 15 158,
    .bin .sub 159 25,
    .ite .gt 160 51 51 157,
    .bin .mul 10 158,
    .bin .mul 15 162,
    .bin .mul 26 163,
    .bin .sub 164 16,
    .ite .gt 165 51 51 161,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 38 167,
    .bin .mul 10 15,
    .bin .mul 25 169,
    .bin .add 16 170,
    .bin .mul 168 171,
    .bin .sub 172 9,
    .ite .gt 173 51 51 166,
    .lit 0xc010000000000000 (-4) 1,
    .bin .mul 18 175,
    .bin .mul 42 176,
    .bin .sub 177 61,
    .una .neg 18,
    .bin .mul 42 179,
    .bin .sub 180 1,
    .ite .gt 181 51 50 51,
    .bin .sub 50 182,
    .ite .gt 178 51 51 183,
    .bin .mul 37 82,
    .bin .mul 37 44,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 18 187,
    .bin .mul 16 188,
    .bin .mul 0 189,
    .bin .add 186 190,
    .bin .sub 185 191,
    .ite .gt 192 51 50 51,
    .bin .sub 50 193,
    .ite .gt 184 51 194 51,
    .ite .gt 174 51 195 51,
    .bin .mul 18 167,
    .bin .mul 42 197,
    .bin .sub 198 61,
    .bin .sub 61 1,
    .bin .sub 43 200,
    .ite .gt 201 51 50 51,
    .bin .sub 50 202,
    .ite .gt 199 51 51 203,
    .bin .sub 55 0,
    .bin .sub 45 205,
    .ite .gt 206 51 50 51,
    .bin .sub 50 207,
    .ite .gt 204 51 208 51,
    .ite .gt 196 51 209 51,
    .bin .mul 48 179,
    .bin .sub 211 2,
    .ite .gt 212 51 50 51,
    .bin .sub 50 213,
    .ite .gt 210 51 214 51,
    .una .abs 0,
    .una .abs 1,
    .bin .add 216 217,
    .una .abs 2,
    .bin .add 218 219,
    .una .abs 3,
    .bin .add 220 221,
    .una .abs 8,
    .bin .add 222 223,
    .una .abs 9,
    .bin .add 224 225,
    .una .abs 10,
    .bin .add 226 227,
    .una .abs 11,
    .bin .add 228 229,
    .una .abs 12,
    .bin .add 230 231,
    .una .abs 13,
    .bin .add 232 233,
    .una .abs 14,
    .bin .add 234 235,
    .una .abs 15,
    .bin .add 236 237,
    .una .abs 16,
    .bin .add 238 239,
    .una .abs 17,
    .bin .add 240 241,
    .una .abs 18,
    .bin .add 242 243,
    .una .abs 19,
    .bin .add 244 245,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 247 246,
    .ite .gt 248 51 50 51,
    .una .neg 8,
    .ite .gt 250 51 51 249,
    .ite .gt 8 51 51 251,
    .ite .gt 252 51 215 51,
    .ite .gt 253 51 46 0,
    .ite .gt 253 51 44 1,
    .bin .mul 18 48,
    .bin .add 2 256,
    .ite .gt 253 51 257 2,
    .bin .sub 257 49,
    .ite .gt 259 51 3 50,
    .ite .gt 253 51 260 3,
    .bin .mul 10 257,
    .ite .gt 253 51 262 4,
    .bin .mul 22 25,
    .bin .mul 15 262,
    .bin .sub 264 265,
    .ite .gt 253 51 266 5,
    .bin .mul 16 46,
    .bin .add 266 268,
    .bin .mul 17 44,
    .bin .add 269 270,
    .ite .gt 253 51 271 6,
    .bin .add 264 270,
    .bin .mul 44 273,
    .ite .gt 253 51 274 7,
    .ite .gt 253 51 51 50,
    .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3faeb851eb851eb8 (1080863910568919) 18014398509481984,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3f647ae147ae147b (5764607523034235) 2305843009213693952,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488],
  [254, 255, 258, 261, 263, 267, 272, 275, 276], [⟨.ge, 0, 51⟩, ⟨.le, 0, 55⟩, ⟨.ge, 1, 51⟩, ⟨.le, 1, 61⟩, ⟨.ge, 2, 51⟩, ⟨.le, 2, 277⟩, ⟨.ge, 3, 51⟩, ⟨.le, 3, 50⟩, ⟨.ge, 8, 51⟩, ⟨.le, 8, 51⟩, ⟨.ge, 9, 278⟩, ⟨.le, 9, 279⟩, ⟨.ge, 10, 86⟩, ⟨.le, 10, 90⟩, ⟨.ge, 11, 280⟩, ⟨.le, 11, 281⟩, ⟨.ge, 12, 280⟩, ⟨.le, 12, 281⟩, ⟨.ge, 13, 282⟩, ⟨.le, 13, 283⟩, ⟨.ge, 14, 282⟩, ⟨.le, 14, 283⟩, ⟨.ge, 15, 284⟩, ⟨.le, 15, 285⟩, ⟨.ge, 16, 129⟩, ⟨.le, 16, 133⟩, ⟨.ge, 17, 286⟩, ⟨.le, 17, 50⟩, ⟨.ge, 18, 278⟩, ⟨.le, 18, 287⟩, ⟨.ge, 19, 51⟩, ⟨.le, 19, 154⟩]⟩

def B0 : List Node := [.bin .mul 0 16, .bin .sub 19 20, .bin .mul 2 10, .bin .mul 11 13, .bin .mul 12 14, .bin .add 23 24, .bin .sub 25 15, .bin .mul 22 26, .bin .sub 21 27, .bin .mul 15 15, .bin .mul 10 29, .bin .add 16 30, .bin .mul 18 31, .bin .add 17 32, .bin .mul 1 33, .bin .sub 28 34, .bin .mul 17 18, .bin .add 9 36, .bin .mul 18 18, .bin .mul 31 38, .bin .add 37 39, .una .rcp 40, .bin .mul 35 41, .bin .mul 18 42, .bin .add 1 43]
def B1 : List Node := [.bin .mul 18 44, .bin .add 0 45, .una .neg 15, .bin .mul 44 47, .lit 0x3f1a36e2eb1c432d (1) 10000, .lit 0x3ff0000000000000 (1) 1, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 52 51 50 51, .bin .sub 50 53, .lit 0x4028000000000000 (12) 1, .bin .sub 0 55, .ite .gt 56 51 51 54, .una .neg 1, .ite .gt 58 51 50 51, .bin .sub 50 59, .lit 0x4039000000000000 (25) 1, .bin .sub 1 61, .ite .gt 62 51 51 60, .ite .gt 57 51 63 51, .una .neg 2, .ite .gt 65 51 50 51, .bin .sub 50 66, .lit 0x3f689374bc6a7efa (3) 1000, .bin .sub 2 68]
def B2 : List Node := [.ite .gt 69 51 51 67, .ite .gt 64 51 70 51, .una .neg 3, .ite .gt 72 51 50 51, .bin .sub 50 73, .bin .sub 3 50, .ite .gt 75 51 51 74, .ite .gt 71 51 76 51, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 78 9, .ite .gt 79 51 50 51, .bin .sub 50 80, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 9 82, .ite .gt 83 51 51 81, .ite .gt 77 51 84 51, .lit 0x40e86a0000000000 (50000) 1, .bin .sub 86 10, .ite .gt 87 51 50 51, .bin .sub 50 88, .lit 0x416312d000000000 (10000000) 1, .bin .sub 10 90, .ite .gt 91 51 51 89, .ite .gt 85 51 92 51, .lit 0x3f747ae147ae147b (1) 200]
def B3 : List Node := [.bin .sub 94 11, .ite .gt 95 51 50 51, .bin .sub 50 96, .lit 0x3faeb851eb851eb8 (3) 50, .bin .sub 11 98, .ite .gt 99 51 51 97, .ite .gt 93 51 100 51, .bin .sub 94 12, .ite .gt 102 51 50 51, .bin .sub 50 103, .bin .sub 12 98, .ite .gt 105 51 51 104, .ite .gt 101 51 106 51, .lit 0x3fb47ae147ae147b (2) 25, .bin .sub 108 13, .ite .gt 109 51 50 51, .bin .sub 50 110, .lit 0x3fe3333333333333 (3) 5, .bin .sub 13 112, .ite .gt 113 51 51 111, .ite .gt 107 51 114 51, .bin .sub 108 14, .ite .gt 116 51 50 51, .bin .sub 50 117, .bin .sub 14 112]
def B4 : List Node := [.ite .gt 119 51 51 118, .ite .gt 115 51 120 51, .bin .sub 49 15, .ite .gt 122 51 50 51, .bin .sub 50 123, .lit 0x3f647ae147ae147b (1) 400, .bin .sub 15 125, .ite .gt 126 51 51 124, .ite .gt 121 51 127 51, .lit 0x3fe0000000000000 (1) 2, .bin .sub 129 16, .ite .gt 130 51 50 51, .bin .sub 50 131, .lit 0x4049000000000000 (50) 1, .bin .sub 16 133, .ite .gt 134 51 51 132, .ite .gt 128 51 135 51, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 137 17, .ite .gt 138 51 50 51, .bin .sub 50 139, .bin .sub 17 50, .ite .gt 141 51 51 140, .ite .gt 136 51 142 51, .bin .sub 78 18]
def B5 : List Node := [.ite .gt 144 51 50 51, .bin .sub 50 145, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 18 147, .ite .gt 148 51 51 146, .ite .gt 143 51 149 51, .una .neg 19, .ite .gt 151 51 50 51, .bin .sub 50 152, .lit 0x403e000000000000 (30) 1, .bin .sub 19 154, .ite .gt 155 51 51 153, .ite .gt 150 51 156 51, .lit 0x3ff0cccccccccccd (21) 20, .bin .mul 15 158, .bin .sub 159 25, .ite .gt 160 51 51 157, .bin .mul 10 158, .bin .mul 15 162, .bin .mul 26 163, .bin .sub 164 16, .ite .gt 165 51 51 161, .lit 0x4010000000000000 (4) 1, .bin .mul 38 167, .bin .mul 10 15]
def B6 : List Node := [.bin .mul 25 169, .bin .add 16 170, .bin .mul 168 171, .bin .sub 172 9, .ite .gt 173 51 51 166, .lit 0xc010000000000000 (-4) 1, .bin .mul 18 175, .bin .mul 42 176, .bin .sub 177 61, .una .neg 18, .bin .mul 42 179, .bin .sub 180 1, .ite .gt 181 51 50 51, .bin .sub 50 182, .ite .gt 178 51 51 183, .bin .mul 37 82, .bin .mul 37 44, .lit 0x4000000000000000 (2) 1, .bin .mul 18 187, .bin .mul 16 188, .bin .mul 0 189, .bin .add 186 190, .bin .sub 185 191, .ite .gt 192 51 50 51, .bin .sub 50 193]
def B7 : List Node := [.ite .gt 184 51 194 51, .ite .gt 174 51 195 51, .bin .mul 18 167, .bin .mul 42 197, .bin .sub 198 61, .bin .sub 61 1, .bin .sub 43 200, .ite .gt 201 51 50 51, .bin .sub 50 202, .ite .gt 199 51 51 203, .bin .sub 55 0, .bin .sub 45 205, .ite .gt 206 51 50 51, .bin .sub 50 207, .ite .gt 204 51 208 51, .ite .gt 196 51 209 51, .bin .mul 48 179, .bin .sub 211 2, .ite .gt 212 51 50 51, .bin .sub 50 213, .ite .gt 210 51 214 51, .una .abs 0, .una .abs 1, .bin .add 216 217, .una .abs 2]
def B8 : List Node := [.bin .add 218 219, .una .abs 3, .bin .add 220 221, .una .abs 8, .bin .add 222 223, .una .abs 9, .bin .add 224 225, .una .abs 10, .bin .add 226 227, .una .abs 11, .bin .add 228 229, .una .abs 12, .bin .add 230 231, .una .abs 13, .bin .add 232 233, .una .abs 14, .bin .add 234 235, .una .abs 15, .bin .add 236 237, .una .abs 16, .bin .add 238 239, .una .abs 17, .bin .add 240 241, .una .abs 18, .bin .add 242 243]
def B9 : List Node := [.una .abs 19, .bin .add 244 245, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 247 246, .ite .gt 248 51 50 51, .una .neg 8, .ite .gt 250 51 51 249, .ite .gt 8 51 51 251, .ite .gt 252 51 215 51, .ite .gt 253 51 46 0, .ite .gt 253 51 44 1, .bin .mul 18 48, .bin .add 2 256, .ite .gt 253 51 257 2, .bin .sub 257 49, .ite .gt 259 51 3 50, .ite .gt 253 51 260 3, .bin .mul 10 257, .ite .gt 253 51 262 4, .bin .mul 22 25, .bin .mul 15 262, .bin .sub 264 265, .ite .gt 253 51 266 5, .bin .mul 16 46, .bin .add 266 268]
def B10 : List Node := [.bin .mul 17 44, .bin .add 269 270, .ite .gt 253 51 271 6, .bin .add 264 270, .bin .mul 44 273, .ite .gt 253 51 274 7, .ite .gt 253 51 51 50, .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3faeb851eb851eb8 (1080863910568919) 18014398509481984, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3f647ae147ae147b (5764607523034235) 2305843009213693952, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488]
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
  state : ∀ k < 9, f k = s k
  input : ∀ k < 11, f (9 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 20 = f 0 * f 16 ∧ f 21 = f 19 - f 20 ∧ f 22 = f 2 * f 10 ∧ f 23 = f 11 * f 13 ∧ f 24 = f 12 * f 14 ∧ f 25 = f 23 + f 24 ∧ f 26 = f 25 - f 15 ∧ f 27 = f 22 * f 26 ∧ f 28 = f 21 - f 27 ∧ f 29 = f 15 * f 15 ∧ f 30 = f 10 * f 29 ∧ f 31 = f 16 + f 30 ∧ f 32 = f 18 * f 31 ∧ f 33 = f 17 + f 32 ∧ f 34 = f 1 * f 33 ∧ f 35 = f 28 - f 34 ∧ f 36 = f 17 * f 18 ∧ f 37 = f 9 + f 36 ∧ f 38 = f 18 * f 18 ∧ f 39 = f 31 * f 38 ∧ f 40 = f 37 + f 39 ∧ f 41 = (f 40)⁻¹ ∧ f 42 = f 35 * f 41 ∧ f 43 = f 18 * f 42 ∧ f 44 = f 1 + f 43 ∧ True := (k0 E).1
theorem r20 (E : Eqs s u f) : f 20 = f 0 * f 16 := (S0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 19 - f 20 := (S0 E).2.1
theorem r22 (E : Eqs s u f) : f 22 = f 2 * f 10 := (S0 E).2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 11 * f 13 := (S0 E).2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 12 * f 14 := (S0 E).2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 23 + f 24 := (S0 E).2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 - f 15 := (S0 E).2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 22 * f 26 := (S0 E).2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 21 - f 27 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 15 * f 15 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 10 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 16 + f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 18 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 17 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 1 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 28 - f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 17 * f 18 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 9 + f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 18 * f 18 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 31 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 37 + f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (f 40)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 35 * f 41 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 18 * f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 1 + f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 45 = f 18 * f 44 ∧ f 46 = f 0 + f 45 ∧ f 47 = -f 15 ∧ f 48 = f 44 * f 47 ∧ f 49 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 50 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 52 = -f 0 ∧ f 53 = sel (f 51 < f 52) (f 50) (f 51) ∧ f 54 = f 50 - f 53 ∧ f 55 = (((12) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 56 = f 0 - f 55 ∧ f 57 = sel (f 51 < f 56) (f 51) (f 54) ∧ f 58 = -f 1 ∧ f 59 = sel (f 51 < f 58) (f 50) (f 51) ∧ f 60 = f 50 - f 59 ∧ f 61 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 62 = f 1 - f 61 ∧ f 63 = sel (f 51 < f 62) (f 51) (f 60) ∧ f 64 = sel (f 51 < f 57) (f 63) (f 51) ∧ f 65 = -f 2 ∧ f 66 = sel (f 51 < f 65) (f 50) (f 51) ∧ f 67 = f 50 - f 66 ∧ f 68 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 69 = f 2 - f 68 ∧ True := (k1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 18 * f 44 := (S1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 0 + f 45 := (S1 E).2.1
theorem r47 (E : Eqs s u f) : f 47 = -f 15 := (S1 E).2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 44 * f 47 := (S1 E).2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = -f 0 := (S1 E).2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 51 < f 52) (f 50) (f 51) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 50 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (((12) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 0 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 51 < f 56) (f 51) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 51 < f 58) (f 50) (f 51) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 50 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 1 - f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 51 < f 62) (f 51) (f 60) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 51 < f 57) (f 63) (f 51) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 51 < f 65) (f 50) (f 51) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 50 - f 66 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 2 - f 68 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 70 = sel (f 51 < f 69) (f 51) (f 67) ∧ f 71 = sel (f 51 < f 64) (f 70) (f 51) ∧ f 72 = -f 3 ∧ f 73 = sel (f 51 < f 72) (f 50) (f 51) ∧ f 74 = f 50 - f 73 ∧ f 75 = f 3 - f 50 ∧ f 76 = sel (f 51 < f 75) (f 51) (f 74) ∧ f 77 = sel (f 51 < f 71) (f 76) (f 51) ∧ f 78 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 79 = f 78 - f 9 ∧ f 80 = sel (f 51 < f 79) (f 50) (f 51) ∧ f 81 = f 50 - f 80 ∧ f 82 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 83 = f 9 - f 82 ∧ f 84 = sel (f 51 < f 83) (f 51) (f 81) ∧ f 85 = sel (f 51 < f 77) (f 84) (f 51) ∧ f 86 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 87 = f 86 - f 10 ∧ f 88 = sel (f 51 < f 87) (f 50) (f 51) ∧ f 89 = f 50 - f 88 ∧ f 90 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 91 = f 10 - f 90 ∧ f 92 = sel (f 51 < f 91) (f 51) (f 89) ∧ f 93 = sel (f 51 < f 85) (f 92) (f 51) ∧ f 94 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 51 < f 69) (f 51) (f 67) := (S2 E).1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 51 < f 64) (f 70) (f 51) := (S2 E).2.1
theorem r72 (E : Eqs s u f) : f 72 = -f 3 := (S2 E).2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 51 < f 72) (f 50) (f 51) := (S2 E).2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 50 - f 73 := (S2 E).2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 3 - f 50 := (S2 E).2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 51 < f 75) (f 51) (f 74) := (S2 E).2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 51 < f 71) (f 76) (f 51) := (S2 E).2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 78 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 51 < f 79) (f 50) (f 51) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 50 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 9 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 51 < f 83) (f 51) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 51 < f 77) (f 84) (f 51) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 86 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 51 < f 87) (f 50) (f 51) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 50 - f 88 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 10 - f 90 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 51 < f 91) (f 51) (f 89) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 51 < f 85) (f 92) (f 51) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 95 = f 94 - f 11 ∧ f 96 = sel (f 51 < f 95) (f 50) (f 51) ∧ f 97 = f 50 - f 96 ∧ f 98 = (((3) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 99 = f 11 - f 98 ∧ f 100 = sel (f 51 < f 99) (f 51) (f 97) ∧ f 101 = sel (f 51 < f 93) (f 100) (f 51) ∧ f 102 = f 94 - f 12 ∧ f 103 = sel (f 51 < f 102) (f 50) (f 51) ∧ f 104 = f 50 - f 103 ∧ f 105 = f 12 - f 98 ∧ f 106 = sel (f 51 < f 105) (f 51) (f 104) ∧ f 107 = sel (f 51 < f 101) (f 106) (f 51) ∧ f 108 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 109 = f 108 - f 13 ∧ f 110 = sel (f 51 < f 109) (f 50) (f 51) ∧ f 111 = f 50 - f 110 ∧ f 112 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 113 = f 13 - f 112 ∧ f 114 = sel (f 51 < f 113) (f 51) (f 111) ∧ f 115 = sel (f 51 < f 107) (f 114) (f 51) ∧ f 116 = f 108 - f 14 ∧ f 117 = sel (f 51 < f 116) (f 50) (f 51) ∧ f 118 = f 50 - f 117 ∧ f 119 = f 14 - f 112 ∧ True := (k3 E).1
theorem r95 (E : Eqs s u f) : f 95 = f 94 - f 11 := (S3 E).1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 51 < f 95) (f 50) (f 51) := (S3 E).2.1
theorem r97 (E : Eqs s u f) : f 97 = f 50 - f 96 := (S3 E).2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((3) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 11 - f 98 := (S3 E).2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 51 < f 99) (f 51) (f 97) := (S3 E).2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 51 < f 93) (f 100) (f 51) := (S3 E).2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 94 - f 12 := (S3 E).2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 51 < f 102) (f 50) (f 51) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 50 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 12 - f 98 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 51 < f 105) (f 51) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 51 < f 101) (f 106) (f 51) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 108 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 51 < f 109) (f 50) (f 51) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 50 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 13 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 51 < f 113) (f 51) (f 111) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 51 < f 107) (f 114) (f 51) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 108 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 51 < f 116) (f 50) (f 51) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 50 - f 117 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 14 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 120 = sel (f 51 < f 119) (f 51) (f 118) ∧ f 121 = sel (f 51 < f 115) (f 120) (f 51) ∧ f 122 = f 49 - f 15 ∧ f 123 = sel (f 51 < f 122) (f 50) (f 51) ∧ f 124 = f 50 - f 123 ∧ f 125 = (((1) : ℤ) : ℝ) / ((400 : ℕ) : ℝ) ∧ f 126 = f 15 - f 125 ∧ f 127 = sel (f 51 < f 126) (f 51) (f 124) ∧ f 128 = sel (f 51 < f 121) (f 127) (f 51) ∧ f 129 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 130 = f 129 - f 16 ∧ f 131 = sel (f 51 < f 130) (f 50) (f 51) ∧ f 132 = f 50 - f 131 ∧ f 133 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 134 = f 16 - f 133 ∧ f 135 = sel (f 51 < f 134) (f 51) (f 132) ∧ f 136 = sel (f 51 < f 128) (f 135) (f 51) ∧ f 137 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 138 = f 137 - f 17 ∧ f 139 = sel (f 51 < f 138) (f 50) (f 51) ∧ f 140 = f 50 - f 139 ∧ f 141 = f 17 - f 50 ∧ f 142 = sel (f 51 < f 141) (f 51) (f 140) ∧ f 143 = sel (f 51 < f 136) (f 142) (f 51) ∧ f 144 = f 78 - f 18 ∧ True := (k4 E).1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 51 < f 119) (f 51) (f 118) := (S4 E).1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 51 < f 115) (f 120) (f 51) := (S4 E).2.1
theorem r122 (E : Eqs s u f) : f 122 = f 49 - f 15 := (S4 E).2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 51 < f 122) (f 50) (f 51) := (S4 E).2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 50 - f 123 := (S4 E).2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((1) : ℤ) : ℝ) / ((400 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 15 - f 125 := (S4 E).2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 51 < f 126) (f 51) (f 124) := (S4 E).2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 51 < f 121) (f 127) (f 51) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 129 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 51 < f 130) (f 50) (f 51) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 50 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 16 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 51 < f 134) (f 51) (f 132) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 51 < f 128) (f 135) (f 51) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 137 - f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 51 < f 138) (f 50) (f 51) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 50 - f 139 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 17 - f 50 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 51 < f 141) (f 51) (f 140) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 51 < f 136) (f 142) (f 51) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 78 - f 18 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 145 = sel (f 51 < f 144) (f 50) (f 51) ∧ f 146 = f 50 - f 145 ∧ f 147 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 148 = f 18 - f 147 ∧ f 149 = sel (f 51 < f 148) (f 51) (f 146) ∧ f 150 = sel (f 51 < f 143) (f 149) (f 51) ∧ f 151 = -f 19 ∧ f 152 = sel (f 51 < f 151) (f 50) (f 51) ∧ f 153 = f 50 - f 152 ∧ f 154 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 155 = f 19 - f 154 ∧ f 156 = sel (f 51 < f 155) (f 51) (f 153) ∧ f 157 = sel (f 51 < f 150) (f 156) (f 51) ∧ f 158 = (((21) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 159 = f 15 * f 158 ∧ f 160 = f 159 - f 25 ∧ f 161 = sel (f 51 < f 160) (f 51) (f 157) ∧ f 162 = f 10 * f 158 ∧ f 163 = f 15 * f 162 ∧ f 164 = f 26 * f 163 ∧ f 165 = f 164 - f 16 ∧ f 166 = sel (f 51 < f 165) (f 51) (f 161) ∧ f 167 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 168 = f 38 * f 167 ∧ f 169 = f 10 * f 15 ∧ True := (k5 E).1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 51 < f 144) (f 50) (f 51) := (S5 E).1
theorem r146 (E : Eqs s u f) : f 146 = f 50 - f 145 := (S5 E).2.1
theorem r147 (E : Eqs s u f) : f 147 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S5 E).2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 18 - f 147 := (S5 E).2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 51 < f 148) (f 51) (f 146) := (S5 E).2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 51 < f 143) (f 149) (f 51) := (S5 E).2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = -f 19 := (S5 E).2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 51 < f 151) (f 50) (f 51) := (S5 E).2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 50 - f 152 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 19 - f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 51 < f 155) (f 51) (f 153) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 51 < f 150) (f 156) (f 51) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = (((21) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 15 * f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 159 - f 25 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 51 < f 160) (f 51) (f 157) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 10 * f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 15 * f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 26 * f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 164 - f 16 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 51 < f 165) (f 51) (f 161) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 38 * f 167 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 10 * f 15 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 170 = f 25 * f 169 ∧ f 171 = f 16 + f 170 ∧ f 172 = f 168 * f 171 ∧ f 173 = f 172 - f 9 ∧ f 174 = sel (f 51 < f 173) (f 51) (f 166) ∧ f 175 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 176 = f 18 * f 175 ∧ f 177 = f 42 * f 176 ∧ f 178 = f 177 - f 61 ∧ f 179 = -f 18 ∧ f 180 = f 42 * f 179 ∧ f 181 = f 180 - f 1 ∧ f 182 = sel (f 51 < f 181) (f 50) (f 51) ∧ f 183 = f 50 - f 182 ∧ f 184 = sel (f 51 < f 178) (f 51) (f 183) ∧ f 185 = f 37 * f 82 ∧ f 186 = f 37 * f 44 ∧ f 187 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 188 = f 18 * f 187 ∧ f 189 = f 16 * f 188 ∧ f 190 = f 0 * f 189 ∧ f 191 = f 186 + f 190 ∧ f 192 = f 185 - f 191 ∧ f 193 = sel (f 51 < f 192) (f 50) (f 51) ∧ f 194 = f 50 - f 193 ∧ True := (k6 E).1
theorem r170 (E : Eqs s u f) : f 170 = f 25 * f 169 := (S6 E).1
theorem r171 (E : Eqs s u f) : f 171 = f 16 + f 170 := (S6 E).2.1
theorem r172 (E : Eqs s u f) : f 172 = f 168 * f 171 := (S6 E).2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 172 - f 9 := (S6 E).2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = sel (f 51 < f 173) (f 51) (f 166) := (S6 E).2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 18 * f 175 := (S6 E).2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 42 * f 176 := (S6 E).2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 177 - f 61 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = -f 18 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 42 * f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 180 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 51 < f 181) (f 50) (f 51) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 50 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 51 < f 178) (f 51) (f 183) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 37 * f 82 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 37 * f 44 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 18 * f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 16 * f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 0 * f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 186 + f 190 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 185 - f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 51 < f 192) (f 50) (f 51) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 50 - f 193 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 195 = sel (f 51 < f 184) (f 194) (f 51) ∧ f 196 = sel (f 51 < f 174) (f 195) (f 51) ∧ f 197 = f 18 * f 167 ∧ f 198 = f 42 * f 197 ∧ f 199 = f 198 - f 61 ∧ f 200 = f 61 - f 1 ∧ f 201 = f 43 - f 200 ∧ f 202 = sel (f 51 < f 201) (f 50) (f 51) ∧ f 203 = f 50 - f 202 ∧ f 204 = sel (f 51 < f 199) (f 51) (f 203) ∧ f 205 = f 55 - f 0 ∧ f 206 = f 45 - f 205 ∧ f 207 = sel (f 51 < f 206) (f 50) (f 51) ∧ f 208 = f 50 - f 207 ∧ f 209 = sel (f 51 < f 204) (f 208) (f 51) ∧ f 210 = sel (f 51 < f 196) (f 209) (f 51) ∧ f 211 = f 48 * f 179 ∧ f 212 = f 211 - f 2 ∧ f 213 = sel (f 51 < f 212) (f 50) (f 51) ∧ f 214 = f 50 - f 213 ∧ f 215 = sel (f 51 < f 210) (f 214) (f 51) ∧ f 216 = |f 0| ∧ f 217 = |f 1| ∧ f 218 = f 216 + f 217 ∧ f 219 = |f 2| ∧ True := (k7 E).1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 51 < f 184) (f 194) (f 51) := (S7 E).1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 51 < f 174) (f 195) (f 51) := (S7 E).2.1
theorem r197 (E : Eqs s u f) : f 197 = f 18 * f 167 := (S7 E).2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 42 * f 197 := (S7 E).2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 198 - f 61 := (S7 E).2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 61 - f 1 := (S7 E).2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 43 - f 200 := (S7 E).2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 51 < f 201) (f 50) (f 51) := (S7 E).2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 50 - f 202 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 51 < f 199) (f 51) (f 203) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 55 - f 0 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 45 - f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 51 < f 206) (f 50) (f 51) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 50 - f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 51 < f 204) (f 208) (f 51) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = sel (f 51 < f 196) (f 209) (f 51) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 48 * f 179 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 211 - f 2 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = sel (f 51 < f 212) (f 50) (f 51) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 50 - f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 51 < f 210) (f 214) (f 51) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = f 216 + f 217 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 220 = f 218 + f 219 ∧ f 221 = |f 3| ∧ f 222 = f 220 + f 221 ∧ f 223 = |f 8| ∧ f 224 = f 222 + f 223 ∧ f 225 = |f 9| ∧ f 226 = f 224 + f 225 ∧ f 227 = |f 10| ∧ f 228 = f 226 + f 227 ∧ f 229 = |f 11| ∧ f 230 = f 228 + f 229 ∧ f 231 = |f 12| ∧ f 232 = f 230 + f 231 ∧ f 233 = |f 13| ∧ f 234 = f 232 + f 233 ∧ f 235 = |f 14| ∧ f 236 = f 234 + f 235 ∧ f 237 = |f 15| ∧ f 238 = f 236 + f 237 ∧ f 239 = |f 16| ∧ f 240 = f 238 + f 239 ∧ f 241 = |f 17| ∧ f 242 = f 240 + f 241 ∧ f 243 = |f 18| ∧ f 244 = f 242 + f 243 ∧ True := (k8 E).1
theorem r220 (E : Eqs s u f) : f 220 = f 218 + f 219 := (S8 E).1
theorem r221 (E : Eqs s u f) : f 221 = |f 3| := (S8 E).2.1
theorem r222 (E : Eqs s u f) : f 222 = f 220 + f 221 := (S8 E).2.2.1
theorem r223 (E : Eqs s u f) : f 223 = |f 8| := (S8 E).2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = f 222 + f 223 := (S8 E).2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = |f 9| := (S8 E).2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 224 + f 225 := (S8 E).2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = |f 10| := (S8 E).2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 226 + f 227 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = |f 11| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 228 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = |f 12| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = f 230 + f 231 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = |f 13| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = f 232 + f 233 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = |f 14| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = f 234 + f 235 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = f 236 + f 237 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = f 238 + f 239 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = f 240 + f 241 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = f 242 + f 243 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 245 = |f 19| ∧ f 246 = f 244 + f 245 ∧ f 247 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 248 = f 247 - f 246 ∧ f 249 = sel (f 51 < f 248) (f 50) (f 51) ∧ f 250 = -f 8 ∧ f 251 = sel (f 51 < f 250) (f 51) (f 249) ∧ f 252 = sel (f 51 < f 8) (f 51) (f 251) ∧ f 253 = sel (f 51 < f 252) (f 215) (f 51) ∧ f 254 = sel (f 51 < f 253) (f 46) (f 0) ∧ f 255 = sel (f 51 < f 253) (f 44) (f 1) ∧ f 256 = f 18 * f 48 ∧ f 257 = f 2 + f 256 ∧ f 258 = sel (f 51 < f 253) (f 257) (f 2) ∧ f 259 = f 257 - f 49 ∧ f 260 = sel (f 51 < f 259) (f 3) (f 50) ∧ f 261 = sel (f 51 < f 253) (f 260) (f 3) ∧ f 262 = f 10 * f 257 ∧ f 263 = sel (f 51 < f 253) (f 262) (f 4) ∧ f 264 = f 22 * f 25 ∧ f 265 = f 15 * f 262 ∧ f 266 = f 264 - f 265 ∧ f 267 = sel (f 51 < f 253) (f 266) (f 5) ∧ f 268 = f 16 * f 46 ∧ f 269 = f 266 + f 268 ∧ True := (k9 E).1
theorem r245 (E : Eqs s u f) : f 245 = |f 19| := (S9 E).1
theorem r246 (E : Eqs s u f) : f 246 = f 244 + f 245 := (S9 E).2.1
theorem r247 (E : Eqs s u f) : f 247 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).2.2.1
theorem r248 (E : Eqs s u f) : f 248 = f 247 - f 246 := (S9 E).2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = sel (f 51 < f 248) (f 50) (f 51) := (S9 E).2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = -f 8 := (S9 E).2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = sel (f 51 < f 250) (f 51) (f 249) := (S9 E).2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 51 < f 8) (f 51) (f 251) := (S9 E).2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = sel (f 51 < f 252) (f 215) (f 51) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = sel (f 51 < f 253) (f 46) (f 0) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = sel (f 51 < f 253) (f 44) (f 1) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = f 18 * f 48 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = f 2 + f 256 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = sel (f 51 < f 253) (f 257) (f 2) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = f 257 - f 49 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = sel (f 51 < f 259) (f 3) (f 50) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = sel (f 51 < f 253) (f 260) (f 3) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = f 10 * f 257 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = sel (f 51 < f 253) (f 262) (f 4) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = f 22 * f 25 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = f 15 * f 262 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = f 264 - f 265 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = sel (f 51 < f 253) (f 266) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = f 16 * f 46 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = f 266 + f 268 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 270 = f 17 * f 44 ∧ f 271 = f 269 + f 270 ∧ f 272 = sel (f 51 < f 253) (f 271) (f 6) ∧ f 273 = f 264 + f 270 ∧ f 274 = f 44 * f 273 ∧ f 275 = sel (f 51 < f 253) (f 274) (f 7) ∧ f 276 = sel (f 51 < f 253) (f 51) (f 50) ∧ f 277 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 278 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 279 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 280 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 281 = (((1080863910568919) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 282 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 283 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 284 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 285 = (((5764607523034235) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 286 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 287 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ True := a10 E
theorem r270 (E : Eqs s u f) : f 270 = f 17 * f 44 := (S10 E).1
theorem r271 (E : Eqs s u f) : f 271 = f 269 + f 270 := (S10 E).2.1
theorem r272 (E : Eqs s u f) : f 272 = sel (f 51 < f 253) (f 271) (f 6) := (S10 E).2.2.1
theorem r273 (E : Eqs s u f) : f 273 = f 264 + f 270 := (S10 E).2.2.2.1
theorem r274 (E : Eqs s u f) : f 274 = f 44 * f 273 := (S10 E).2.2.2.2.1
theorem r275 (E : Eqs s u f) : f 275 = sel (f 51 < f 253) (f 274) (f 7) := (S10 E).2.2.2.2.2.1
theorem r276 (E : Eqs s u f) : f 276 = sel (f 51 < f 253) (f 51) (f 50) := (S10 E).2.2.2.2.2.2.1
theorem r277 (E : Eqs s u f) : f 277 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.1
theorem r278 (E : Eqs s u f) : f 278 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.1
theorem r279 (E : Eqs s u f) : f 279 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.1
theorem r280 (E : Eqs s u f) : f 280 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.1
theorem r281 (E : Eqs s u f) : f 281 = (((1080863910568919) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r282 (E : Eqs s u f) : f 282 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r283 (E : Eqs s u f) : f 283 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r284 (E : Eqs s u f) : f 284 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r285 (E : Eqs s u f) : f 285 = (((5764607523034235) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r286 (E : Eqs s u f) : f 286 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r287 (E : Eqs s u f) : f 287 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (s 7) := E.state 7 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (s 8) := E.state 8 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 0) := E.input 0 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 1) := E.input 1 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 2) := E.input 2 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 3) := E.input 3 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 4) := E.input 4 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 5) := E.input 5 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 6) := E.input 6 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (u 7) := E.input 7 (by decide)
theorem l17 (E : Eqs s u f) : f 17 = (u 8) := E.input 8 (by decide)
theorem l18 (E : Eqs s u f) : f 18 = (u 9) := E.input 9 (by decide)
theorem l19 (E : Eqs s u f) : f 19 = (u 10) := E.input 10 (by decide)
theorem n49 (E : Eqs s u f) : f 49 = (1/10000:ℝ) := lit_of (r49 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (1:ℝ) := lit_of (r50 E) (by norm_num)
theorem n51 (E : Eqs s u f) : f 51 = (0:ℝ) := lit_of (r51 E) (by norm_num)
theorem n55 (E : Eqs s u f) : f 55 = (12:ℝ) := lit_of (r55 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (25:ℝ) := lit_of (r61 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (3/1000:ℝ) := lit_of (r68 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (1/100000:ℝ) := lit_of (r78 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1/50:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (50000:ℝ) := lit_of (r86 E) (by norm_num)
theorem n90 (E : Eqs s u f) : f 90 = (10000000:ℝ) := lit_of (r90 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (1/200:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (3/50:ℝ) := lit_of (r98 E) (by norm_num)
theorem n108 (E : Eqs s u f) : f 108 = (2/25:ℝ) := lit_of (r108 E) (by norm_num)
theorem n112 (E : Eqs s u f) : f 112 = (3/5:ℝ) := lit_of (r112 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (1/400:ℝ) := lit_of (r125 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (1/2:ℝ) := lit_of (r129 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (50:ℝ) := lit_of (r133 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (1/1000:ℝ) := lit_of (r137 E) (by norm_num)
theorem n147 (E : Eqs s u f) : f 147 = (1/100:ℝ) := lit_of (r147 E) (by norm_num)
theorem n154 (E : Eqs s u f) : f 154 = (30:ℝ) := lit_of (r154 E) (by norm_num)
theorem n158 (E : Eqs s u f) : f 158 = (21/20:ℝ) := lit_of (r158 E) (by norm_num)
theorem n167 (E : Eqs s u f) : f 167 = (4:ℝ) := lit_of (r167 E) (by norm_num)
theorem n175 (E : Eqs s u f) : f 175 = (-4:ℝ) := lit_of (r175 E) (by norm_num)
theorem n187 (E : Eqs s u f) : f 187 = (2:ℝ) := lit_of (r187 E) (by norm_num)
theorem n247 (E : Eqs s u f) : f 247 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r247 E) (by norm_num)
theorem n277 (E : Eqs s u f) : f 277 = (3458764513820541/1152921504606846976:ℝ) := lit_of (r277 E) (by norm_num)
theorem n278 (E : Eqs s u f) : f 278 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r278 E) (by norm_num)
theorem n279 (E : Eqs s u f) : f 279 = (5764607523034235/288230376151711744:ℝ) := lit_of (r279 E) (by norm_num)
theorem n280 (E : Eqs s u f) : f 280 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r280 E) (by norm_num)
theorem n281 (E : Eqs s u f) : f 281 = (1080863910568919/18014398509481984:ℝ) := lit_of (r281 E) (by norm_num)
theorem n282 (E : Eqs s u f) : f 282 = (5764607523034235/72057594037927936:ℝ) := lit_of (r282 E) (by norm_num)
theorem n283 (E : Eqs s u f) : f 283 = (5404319552844595/9007199254740992:ℝ) := lit_of (r283 E) (by norm_num)
theorem n284 (E : Eqs s u f) : f 284 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r284 E) (by norm_num)
theorem n285 (E : Eqs s u f) : f 285 = (5764607523034235/2305843009213693952:ℝ) := lit_of (r285 E) (by norm_num)
theorem n286 (E : Eqs s u f) : f 286 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r286 E) (by norm_num)
theorem n287 (E : Eqs s u f) : f 287 = (5764607523034235/576460752303423488:ℝ) := lit_of (r287 E) (by norm_num)
def P53 (f : ℕ → ℝ) : Prop := (f 51 < f 52)
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_if (r53 E) (n50 E) (n51 E) Iff.rfl
def P54 (f : ℕ → ℝ) : Prop := ¬P53 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_not (r54 E) (n50 E) (b53 E)
def P57 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 56) ∧ P54 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n51 E) (b54 E)
def P59 (f : ℕ → ℝ) : Prop := (f 51 < f 58)
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_if (r59 E) (n50 E) (n51 E) Iff.rfl
def P60 (f : ℕ → ℝ) : Prop := ¬P59 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_not (r60 E) (n50 E) (b59 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 62) ∧ P60 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n51 E) (b60 E)
def P64 (f : ℕ → ℝ) : Prop := P57 f ∧ P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and (r64 E) ((gt_zero (n51 E) rfl).trans (says_pos (b57 E))) (b63 E) (n51 E)
def P66 (f : ℕ → ℝ) : Prop := (f 51 < f 65)
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_if (r66 E) (n50 E) (n51 E) Iff.rfl
def P67 (f : ℕ → ℝ) : Prop := ¬P66 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_not (r67 E) (n50 E) (b66 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 69) ∧ P67 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n51 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := P64 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n51 E) rfl).trans (says_pos (b64 E))) (b70 E) (n51 E)
def P73 (f : ℕ → ℝ) : Prop := (f 51 < f 72)
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_if (r73 E) (n50 E) (n51 E) Iff.rfl
def P74 (f : ℕ → ℝ) : Prop := ¬P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_not (r74 E) (n50 E) (b73 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 75) ∧ P74 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n51 E) (b74 E)
def P77 (f : ℕ → ℝ) : Prop := P71 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n51 E) rfl).trans (says_pos (b71 E))) (b76 E) (n51 E)
def P80 (f : ℕ → ℝ) : Prop := (f 51 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n50 E) (n51 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n50 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n51 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := P77 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n51 E) rfl).trans (says_pos (b77 E))) (b84 E) (n51 E)
def P88 (f : ℕ → ℝ) : Prop := (f 51 < f 87)
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_if (r88 E) (n50 E) (n51 E) Iff.rfl
def P89 (f : ℕ → ℝ) : Prop := ¬P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_not (r89 E) (n50 E) (b88 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 91) ∧ P89 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n51 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := P85 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n51 E) rfl).trans (says_pos (b85 E))) (b92 E) (n51 E)
def P96 (f : ℕ → ℝ) : Prop := (f 51 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n50 E) (n51 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n50 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n51 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := P93 f ∧ P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and (r101 E) ((gt_zero (n51 E) rfl).trans (says_pos (b93 E))) (b100 E) (n51 E)
def P103 (f : ℕ → ℝ) : Prop := (f 51 < f 102)
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_if (r103 E) (n50 E) (n51 E) Iff.rfl
def P104 (f : ℕ → ℝ) : Prop := ¬P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_not (r104 E) (n50 E) (b103 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 105) ∧ P104 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n51 E) (b104 E)
def P107 (f : ℕ → ℝ) : Prop := P101 f ∧ P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and (r107 E) ((gt_zero (n51 E) rfl).trans (says_pos (b101 E))) (b106 E) (n51 E)
def P110 (f : ℕ → ℝ) : Prop := (f 51 < f 109)
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_if (r110 E) (n50 E) (n51 E) Iff.rfl
def P111 (f : ℕ → ℝ) : Prop := ¬P110 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_not (r111 E) (n50 E) (b110 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 113) ∧ P111 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n51 E) (b111 E)
def P115 (f : ℕ → ℝ) : Prop := P107 f ∧ P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n51 E) rfl).trans (says_pos (b107 E))) (b114 E) (n51 E)
def P117 (f : ℕ → ℝ) : Prop := (f 51 < f 116)
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_if (r117 E) (n50 E) (n51 E) Iff.rfl
def P118 (f : ℕ → ℝ) : Prop := ¬P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_not (r118 E) (n50 E) (b117 E)
def P120 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 119) ∧ P118 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and_not (r120 E) Iff.rfl (n51 E) (b118 E)
def P121 (f : ℕ → ℝ) : Prop := P115 f ∧ P120 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and (r121 E) ((gt_zero (n51 E) rfl).trans (says_pos (b115 E))) (b120 E) (n51 E)
def P123 (f : ℕ → ℝ) : Prop := (f 51 < f 122)
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_if (r123 E) (n50 E) (n51 E) Iff.rfl
def P124 (f : ℕ → ℝ) : Prop := ¬P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_not (r124 E) (n50 E) (b123 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 126) ∧ P124 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n51 E) (b124 E)
def P128 (f : ℕ → ℝ) : Prop := P121 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n51 E) rfl).trans (says_pos (b121 E))) (b127 E) (n51 E)
def P131 (f : ℕ → ℝ) : Prop := (f 51 < f 130)
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_if (r131 E) (n50 E) (n51 E) Iff.rfl
def P132 (f : ℕ → ℝ) : Prop := ¬P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_not (r132 E) (n50 E) (b131 E)
def P135 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 134) ∧ P132 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n51 E) (b132 E)
def P136 (f : ℕ → ℝ) : Prop := P128 f ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and (r136 E) ((gt_zero (n51 E) rfl).trans (says_pos (b128 E))) (b135 E) (n51 E)
def P139 (f : ℕ → ℝ) : Prop := (f 51 < f 138)
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_if (r139 E) (n50 E) (n51 E) Iff.rfl
def P140 (f : ℕ → ℝ) : Prop := ¬P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_not (r140 E) (n50 E) (b139 E)
def P142 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 141) ∧ P140 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and_not (r142 E) Iff.rfl (n51 E) (b140 E)
def P143 (f : ℕ → ℝ) : Prop := P136 f ∧ P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and (r143 E) ((gt_zero (n51 E) rfl).trans (says_pos (b136 E))) (b142 E) (n51 E)
def P145 (f : ℕ → ℝ) : Prop := (f 51 < f 144)
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_if (r145 E) (n50 E) (n51 E) Iff.rfl
def P146 (f : ℕ → ℝ) : Prop := ¬P145 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_not (r146 E) (n50 E) (b145 E)
def P149 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 148) ∧ P146 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and_not (r149 E) Iff.rfl (n51 E) (b146 E)
def P150 (f : ℕ → ℝ) : Prop := P143 f ∧ P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n51 E) rfl).trans (says_pos (b143 E))) (b149 E) (n51 E)
def P152 (f : ℕ → ℝ) : Prop := (f 51 < f 151)
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_if (r152 E) (n50 E) (n51 E) Iff.rfl
def P153 (f : ℕ → ℝ) : Prop := ¬P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_not (r153 E) (n50 E) (b152 E)
def P156 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 155) ∧ P153 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_and_not (r156 E) Iff.rfl (n51 E) (b153 E)
def P157 (f : ℕ → ℝ) : Prop := P150 f ∧ P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and (r157 E) ((gt_zero (n51 E) rfl).trans (says_pos (b150 E))) (b156 E) (n51 E)
def P161 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 160) ∧ P157 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and_not (r161 E) Iff.rfl (n51 E) (b157 E)
def P166 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 165) ∧ P161 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_and_not (r166 E) Iff.rfl (n51 E) (b161 E)
def P174 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 173) ∧ P166 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_and_not (r174 E) Iff.rfl (n51 E) (b166 E)
def P182 (f : ℕ → ℝ) : Prop := (f 51 < f 181)
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_if (r182 E) (n50 E) (n51 E) Iff.rfl
def P183 (f : ℕ → ℝ) : Prop := ¬P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_not (r183 E) (n50 E) (b182 E)
def P184 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 178) ∧ P183 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_and_not (r184 E) Iff.rfl (n51 E) (b183 E)
def P193 (f : ℕ → ℝ) : Prop := (f 51 < f 192)
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_if (r193 E) (n50 E) (n51 E) Iff.rfl
def P194 (f : ℕ → ℝ) : Prop := ¬P193 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_not (r194 E) (n50 E) (b193 E)
def P195 (f : ℕ → ℝ) : Prop := P184 f ∧ P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and (r195 E) ((gt_zero (n51 E) rfl).trans (says_pos (b184 E))) (b194 E) (n51 E)
def P196 (f : ℕ → ℝ) : Prop := P174 f ∧ P195 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and (r196 E) ((gt_zero (n51 E) rfl).trans (says_pos (b174 E))) (b195 E) (n51 E)
def P202 (f : ℕ → ℝ) : Prop := (f 51 < f 201)
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_if (r202 E) (n50 E) (n51 E) Iff.rfl
def P203 (f : ℕ → ℝ) : Prop := ¬P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_not (r203 E) (n50 E) (b202 E)
def P204 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 199) ∧ P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and_not (r204 E) Iff.rfl (n51 E) (b203 E)
def P207 (f : ℕ → ℝ) : Prop := (f 51 < f 206)
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_if (r207 E) (n50 E) (n51 E) Iff.rfl
def P208 (f : ℕ → ℝ) : Prop := ¬P207 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_not (r208 E) (n50 E) (b207 E)
def P209 (f : ℕ → ℝ) : Prop := P204 f ∧ P208 f
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_and (r209 E) ((gt_zero (n51 E) rfl).trans (says_pos (b204 E))) (b208 E) (n51 E)
def P210 (f : ℕ → ℝ) : Prop := P196 f ∧ P209 f
theorem b210 (E : Eqs s u f) : Says (f 210) (P210 f) := says_and (r210 E) ((gt_zero (n51 E) rfl).trans (says_pos (b196 E))) (b209 E) (n51 E)
def P213 (f : ℕ → ℝ) : Prop := (f 51 < f 212)
theorem b213 (E : Eqs s u f) : Says (f 213) (P213 f) := says_if (r213 E) (n50 E) (n51 E) Iff.rfl
def P214 (f : ℕ → ℝ) : Prop := ¬P213 f
theorem b214 (E : Eqs s u f) : Says (f 214) (P214 f) := says_not (r214 E) (n50 E) (b213 E)
def P215 (f : ℕ → ℝ) : Prop := P210 f ∧ P214 f
theorem b215 (E : Eqs s u f) : Says (f 215) (P215 f) := says_and (r215 E) ((gt_zero (n51 E) rfl).trans (says_pos (b210 E))) (b214 E) (n51 E)
def P249 (f : ℕ → ℝ) : Prop := (f 51 < f 248)
theorem b249 (E : Eqs s u f) : Says (f 249) (P249 f) := says_if (r249 E) (n50 E) (n51 E) Iff.rfl
def P251 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 250) ∧ P249 f
theorem b251 (E : Eqs s u f) : Says (f 251) (P251 f) := says_and_not (r251 E) Iff.rfl (n51 E) (b249 E)
def P252 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 8) ∧ P251 f
theorem b252 (E : Eqs s u f) : Says (f 252) (P252 f) := says_and_not (r252 E) Iff.rfl (n51 E) (b251 E)
def P253 (f : ℕ → ℝ) : Prop := P252 f ∧ P215 f
theorem b253 (E : Eqs s u f) : Says (f 253) (P253 f) := says_and (r253 E) ((gt_zero (n51 E) rfl).trans (says_pos (b252 E))) (b215 E) (n51 E)
def P276 (f : ℕ → ℝ) : Prop := ¬P253 f
theorem b276 (E : Eqs s u f) : Says (f 276) (P276 f) := says_unless (r276 E) (n51 E) (n50 E) ((gt_zero (n51 E) rfl).trans (says_pos (b253 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 51 < f 52) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r52 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 51 < f 56) ↔ ((s 0) ≤ (12:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r56 E) (l0 E) (n55 E))))
theorem g2 (E : Eqs s u f) : ¬(f 51 < f 58) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r58 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 51 < f 62) ↔ ((s 1) ≤ (25:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r62 E) (l1 E) (n61 E))))
theorem g4 (E : Eqs s u f) : ¬(f 51 < f 65) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r65 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 51 < f 69) ↔ ((s 2) ≤ (3/1000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r69 E) (l2 E) (n68 E))))
theorem g6 (E : Eqs s u f) : ¬(f 51 < f 72) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r72 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 51 < f 75) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r75 E) (l3 E) (n50 E))))
theorem g8 (E : Eqs s u f) : ¬(f 51 < f 79) ↔ ((1/100000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r79 E) (n78 E) (l9 E))))
theorem g9 (E : Eqs s u f) : ¬(f 51 < f 83) ↔ ((u 0) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r83 E) (l9 E) (n82 E))))
theorem g10 (E : Eqs s u f) : ¬(f 51 < f 87) ↔ ((50000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r87 E) (n86 E) (l10 E))))
theorem g11 (E : Eqs s u f) : ¬(f 51 < f 91) ↔ ((u 1) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r91 E) (l10 E) (n90 E))))
theorem g12 (E : Eqs s u f) : ¬(f 51 < f 95) ↔ ((1/200:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r95 E) (n94 E) (l11 E))))
theorem g13 (E : Eqs s u f) : ¬(f 51 < f 99) ↔ ((u 2) ≤ (3/50:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r99 E) (l11 E) (n98 E))))
theorem g14 (E : Eqs s u f) : ¬(f 51 < f 102) ↔ ((1/200:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r102 E) (n94 E) (l12 E))))
theorem g15 (E : Eqs s u f) : ¬(f 51 < f 105) ↔ ((u 3) ≤ (3/50:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r105 E) (l12 E) (n98 E))))
theorem g16 (E : Eqs s u f) : ¬(f 51 < f 109) ↔ ((2/25:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r109 E) (n108 E) (l13 E))))
theorem g17 (E : Eqs s u f) : ¬(f 51 < f 113) ↔ ((u 4) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r113 E) (l13 E) (n112 E))))
theorem g18 (E : Eqs s u f) : ¬(f 51 < f 116) ↔ ((2/25:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r116 E) (n108 E) (l14 E))))
theorem g19 (E : Eqs s u f) : ¬(f 51 < f 119) ↔ ((u 5) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r119 E) (l14 E) (n112 E))))
theorem g20 (E : Eqs s u f) : ¬(f 51 < f 122) ↔ ((1/10000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r122 E) (n49 E) (l15 E))))
theorem g21 (E : Eqs s u f) : ¬(f 51 < f 126) ↔ ((u 6) ≤ (1/400:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r126 E) (l15 E) (n125 E))))
theorem g22 (E : Eqs s u f) : ¬(f 51 < f 130) ↔ ((1/2:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r130 E) (n129 E) (l16 E))))
theorem g23 (E : Eqs s u f) : ¬(f 51 < f 134) ↔ ((u 7) ≤ (50:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r134 E) (l16 E) (n133 E))))
theorem g24 (E : Eqs s u f) : ¬(f 51 < f 138) ↔ ((1/1000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r138 E) (n137 E) (l17 E))))
theorem g25 (E : Eqs s u f) : ¬(f 51 < f 141) ↔ ((u 8) ≤ (1:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r141 E) (l17 E) (n50 E))))
theorem g26 (E : Eqs s u f) : ¬(f 51 < f 144) ↔ ((1/100000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r144 E) (n78 E) (l18 E))))
theorem g27 (E : Eqs s u f) : ¬(f 51 < f 148) ↔ ((u 9) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r148 E) (l18 E) (n147 E))))
theorem g28 (E : Eqs s u f) : ¬(f 51 < f 151) ↔ ((0:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r151 E) (l19 E)).trans (e0 (u 10)))))
theorem g29 (E : Eqs s u f) : ¬(f 51 < f 155) ↔ ((u 10) ≤ (30:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r155 E) (l19 E) (n154 E))))
theorem g30 (E : Eqs s u f) : ¬(f 51 < f 250) ↔ ((0:ℝ) ≤ (s 8)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r250 E) (l8 E)).trans (e0 (s 8)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 51 < f 8) ↔ ((s 8) ≤ (0:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((l8 E).trans (e1 (s 8)))))
theorem e2 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x3 * x2)) := by field_identity
theorem t25 (E : Eqs s u f) : f 25 = (c1 s u) := ((add_of (r25 E) (mul_of (r23 E) (l11 E) (l13 E)) (mul_of (r24 E) (l12 E) (l14 E))).trans (e2 (u 2) (u 4) (u 3) (u 5)))
theorem e3 (x0 x1 : ℝ) : ((x0 * (21/20:ℝ)) - x1) = (((21/20:ℝ) * x0) - x1) := by field_identity
theorem g32 (E : Eqs s u f) : ¬(f 51 < f 160) ↔ (((21/20:ℝ) * (u 6)) ≤ (c1 s u)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r160 E) (mul_of (r159 E) (l15 E) (n158 E)) (t25 E)).trans (e3 (u 6) (c1 s u)))))
noncomputable def p26 (s u : ℕ → ℝ) : ℝ := ((c1 s u) - (u 6))
theorem t26 (E : Eqs s u f) : f 26 = (p26 s u) := (sub_of (r26 E) (t25 E) (l15 E))
theorem e4 (x0 x1 x2 x3 : ℝ) : (((x0 - x1) * (x1 * (x2 * (21/20:ℝ)))) - x3) = (((((21/20:ℝ) * x2) * x1) * (x0 - x1)) - x3) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 51 < f 165) ↔ (((((21/20:ℝ) * (u 1)) * (u 6)) * ((c1 s u) - (u 6))) ≤ (u 7)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r165 E) (mul_of (r164 E) (t26 E) (mul_of (r163 E) (l15 E) (mul_of (r162 E) (l10 E) (n158 E)))) (l16 E)).trans (e4 (c1 s u) (u 6) (u 1) (u 7)))))
noncomputable def p38 (s u : ℕ → ℝ) : ℝ := ((u 9) * (u 9))
theorem t38 (E : Eqs s u f) : f 38 = (p38 s u) := (mul_of (r38 E) (l18 E) (l18 E))
theorem e5 (x0 x1 x2 x3 x4 x5 : ℝ) : ((((x0 * x0) * (4:ℝ)) * (x1 + (x2 * (x3 * x4)))) - x5) = ((((4:ℝ) * (x0 ^ 2)) * (x1 + ((x3 * x4) * x2))) - x5) := by field_identity
theorem g34 (E : Eqs s u f) : ¬(f 51 < f 173) ↔ ((((4:ℝ) * ((u 9) ^ 2)) * ((u 7) + (((u 1) * (u 6)) * (c1 s u)))) ≤ (u 0)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r173 E) (mul_of (r172 E) (mul_of (r168 E) (t38 E) (n167 E)) (add_of (r171 E) (l16 E) (mul_of (r170 E) (t25 E) (mul_of (r169 E) (l10 E) (l15 E))))) (l9 E)).trans (e5 (u 9) (u 7) (c1 s u) (u 1) (u 6) (u 0)))))
theorem e6 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c0 s u) := ((mul_of (r22 E) (l2 E) (l10 E)).trans (e6 (s 2) (u 1)))
theorem t27 (E : Eqs s u f) : f 27 = (c3 s u) := (mul_of (r27 E) (t22 E) (t26 E))
theorem e7 (x0 x1 x2 : ℝ) : (x0 + (x1 * (x2 * x2))) = (x0 + (x1 * (x2 ^ 2))) := by field_identity
theorem t31 (E : Eqs s u f) : f 31 = (c2 s u) := ((add_of (r31 E) (l16 E) (mul_of (r30 E) (l10 E) (mul_of (r29 E) (l15 E) (l15 E)))).trans (e7 (u 7) (u 1) (u 6)))
noncomputable def p37 (s u : ℕ → ℝ) : ℝ := ((u 0) + ((u 8) * (u 9)))
theorem t37 (E : Eqs s u f) : f 37 = (p37 s u) := (add_of (r37 E) (l9 E) (mul_of (r36 E) (l17 E) (l18 E)))
theorem e8 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : ((((x0 - (x1 * x2)) - x3) - (x4 * (x5 + (x6 * x7)))) * (((x8 + (x5 * x6)) + (x7 * (x6 * x6)))⁻¹)) = ((((x0 - (x2 * x1)) - x3) - ((x5 + (x6 * x7)) * x4)) / ((x8 + (x6 * x5)) + ((x6 ^ 2) * x7))) := by field_identity
theorem t42 (E : Eqs s u f) : f 42 = (c4 s u) := ((mul_of (r42 E) (sub_of (r35 E) (sub_of (r28 E) (sub_of (r21 E) (l19 E) (mul_of (r20 E) (l0 E) (l16 E))) (t27 E)) (mul_of (r34 E) (l1 E) (add_of (r33 E) (l17 E) (mul_of (r32 E) (l18 E) (t31 E))))) (rcp_of (r41 E) (add_of (r40 E) (t37 E) (mul_of (r39 E) (t31 E) (t38 E))))).trans (e8 (u 10) (s 0) (u 7) (c3 s u) (s 1) (u 8) (u 9) (c2 s u) (u 0)))
theorem e9 (x0 x1 : ℝ) : ((x0 * (x1 * (-4:ℝ))) - (25:ℝ)) = ((((-(4:ℝ)) * x1) * x0) - (25:ℝ)) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 51 < f 178) ↔ ((((-(4:ℝ)) * (u 9)) * (c4 s u)) ≤ (25:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r178 E) (mul_of (r177 E) (t42 E) (mul_of (r176 E) (l18 E) (n175 E))) (n61 E)).trans (e9 (c4 s u) (u 9)))))
noncomputable def p179 (s u : ℕ → ℝ) : ℝ := (-(u 9))
theorem t179 (E : Eqs s u f) : f 179 = (p179 s u) := (neg_of (r179 E) (l18 E))
theorem e10 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - x2) = (((-x1) * x0) - x2) := by field_identity
theorem g36 (E : Eqs s u f) : ¬(f 51 < f 181) ↔ (((-(u 9)) * (c4 s u)) ≤ (s 1)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r181 E) (mul_of (r180 E) (t42 E) (t179 E)) (l1 E)).trans (e10 (c4 s u) (u 9) (s 1)))))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c4 s u))
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (mul_of (r43 E) (l18 E) (t42 E))
theorem t44 (E : Eqs s u f) : f 44 = (c5 s u) := (add_of (r44 E) (l1 E) (t43 E))
theorem e11 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 + (x1 * x2)) * (1/50:ℝ)) - (((x0 + (x1 * x2)) * x3) + (x4 * (x5 * (x2 * (2:ℝ)))))) = (((x0 + (x2 * x1)) * (1/50:ℝ)) - (((x0 + (x2 * x1)) * x3) + ((((2:ℝ) * x2) * x5) * x4))) := by field_identity
theorem g37 (E : Eqs s u f) : ¬(f 51 < f 192) ↔ ((((u 0) + ((u 9) * (u 8))) * (1/50:ℝ)) ≤ ((((u 0) + ((u 9) * (u 8))) * (c5 s u)) + ((((2:ℝ) * (u 9)) * (u 7)) * (s 0)))) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r192 E) (mul_of (r185 E) (t37 E) (n82 E)) (add_of (r191 E) (mul_of (r186 E) (t37 E) (t44 E)) (mul_of (r190 E) (l0 E) (mul_of (r189 E) (l16 E) (mul_of (r188 E) (l18 E) (n187 E)))))).trans (e11 (u 0) (u 8) (u 9) (c5 s u) (s 0) (u 7)))))
theorem e12 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (25:ℝ)) = ((((4:ℝ) * x1) * x0) - (25:ℝ)) := by field_identity
theorem g38 (E : Eqs s u f) : ¬(f 51 < f 199) ↔ ((((4:ℝ) * (u 9)) * (c4 s u)) ≤ (25:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r199 E) (mul_of (r198 E) (t42 E) (mul_of (r197 E) (l18 E) (n167 E))) (n61 E)).trans (e12 (c4 s u) (u 9)))))
theorem g39 (E : Eqs s u f) : ¬(f 51 < f 201) ↔ (((u 9) * (c4 s u)) ≤ ((25:ℝ) - (s 1))) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r201 E) (t43 E) (sub_of (r200 E) (n61 E) (l1 E)))))
noncomputable def p45 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c5 s u))
theorem t45 (E : Eqs s u f) : f 45 = (p45 s u) := (mul_of (r45 E) (l18 E) (t44 E))
theorem g40 (E : Eqs s u f) : ¬(f 51 < f 206) ↔ (((u 9) * (c6 s u)) ≤ ((12:ℝ) - (s 0))) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r206 E) (t45 E) (sub_of (r205 E) (n55 E) (l0 E)))))
theorem e13 (x0 x1 : ℝ) : (x0 * (-x1)) = ((-x1) * x0) := by field_identity
theorem t48 (E : Eqs s u f) : f 48 = (c7 s u) := ((mul_of (r48 E) (t44 E) (neg_of (r47 E) (l15 E))).trans (e13 (c5 s u) (u 6)))
theorem g41 (E : Eqs s u f) : ¬(f 51 < f 212) ↔ (((-(u 9)) * (c7 s u)) ≤ (s 2)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r212 E) (mul_of (r211 E) (t48 E) (t179 E)) (l2 E)).trans (e10 (c7 s u) (u 9) (s 2)))))
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (12:ℝ) := abs_le_of (r216 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (25:ℝ) := abs_le_of (r217 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (37:ℝ) := add_bound (r218 E) (m216 E h) (m217 E h) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (3/1000:ℝ) := abs_le_of (r219 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (37003/1000:ℝ) := add_bound (r220 E) (m218 E h) (m219 E h) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (1:ℝ) := abs_le_of (r221 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (38003/1000:ℝ) := add_bound (r222 E) (m220 E h) (m221 E h) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (0:ℝ) := abs_le_of (r223 E) (l8 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (38003/1000:ℝ) := add_bound (r224 E) (m222 E h) (m223 E h) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (1/50:ℝ) := abs_le_of (r225 E) (l9 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (38023/1000:ℝ) := add_bound (r226 E) (m224 E h) (m225 E h) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (10000000:ℝ) := abs_le_of (r227 E) (l10 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (10000038023/1000:ℝ) := add_bound (r228 E) (m226 E h) (m227 E h) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (3/50:ℝ) := abs_le_of (r229 E) (l11 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (10000038083/1000:ℝ) := add_bound (r230 E) (m228 E h) (m229 E h) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (3/50:ℝ) := abs_le_of (r231 E) (l12 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (10000038143/1000:ℝ) := add_bound (r232 E) (m230 E h) (m231 E h) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (3/5:ℝ) := abs_le_of (r233 E) (l13 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (10000038743/1000:ℝ) := add_bound (r234 E) (m232 E h) (m233 E h) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (3/5:ℝ) := abs_le_of (r235 E) (l14 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (10000039343/1000:ℝ) := add_bound (r236 E) (m234 E h) (m235 E h) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (1/400:ℝ) := abs_le_of (r237 E) (l15 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (20000078691/2000:ℝ) := add_bound (r238 E) (m236 E h) (m237 E h) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (50:ℝ) := abs_le_of (r239 E) (l16 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m240 (E : Eqs s u f) (h : Valid s u) : f 240 ≤ (20000178691/2000:ℝ) := add_bound (r240 E) (m238 E h) (m239 E h) (by norm_num)
theorem m241 (E : Eqs s u f) (h : Valid s u) : f 241 ≤ (1:ℝ) := abs_le_of (r241 E) (l17 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m242 (E : Eqs s u f) (h : Valid s u) : f 242 ≤ (20000180691/2000:ℝ) := add_bound (r242 E) (m240 E h) (m241 E h) (by norm_num)
theorem m243 (E : Eqs s u f) (h : Valid s u) : f 243 ≤ (1/100:ℝ) := abs_le_of (r243 E) (l18 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m244 (E : Eqs s u f) (h : Valid s u) : f 244 ≤ (20000180711/2000:ℝ) := add_bound (r244 E) (m242 E h) (m243 E h) (by norm_num)
theorem m245 (E : Eqs s u f) (h : Valid s u) : f 245 ≤ (30:ℝ) := abs_le_of (r245 E) (l19 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m246 (E : Eqs s u f) (h : Valid s u) : f 246 ≤ (20000240711/2000:ℝ) := add_bound (r246 E) (m244 E h) (m245 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P253 f) : Valid s u := by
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
  have q18 := q17.1
  have q19 := q17.2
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
  have q76 := q11.1
  have q77 := q11.2
  have q78 := q76.1
  have q79 := q76.2
  have q80 := q9.1
  have q81 := q9.2
  have q82 := q80.1
  have q83 := q80.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q49) (And.intro ((g3 E).1 q48) (And.intro ((g4 E).1 q51) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q53) ((g7 E).1 q52)))))))) (And.intro (And.intro ((g8 E).1 q55) (And.intro ((g9 E).1 q54) (And.intro ((g10 E).1 q57) (And.intro ((g11 E).1 q56) (And.intro ((g12 E).1 q59) (And.intro ((g13 E).1 q58) (And.intro ((g14 E).1 q61) ((g15 E).1 q60)))))))) (And.intro (And.intro ((g16 E).1 q63) (And.intro ((g17 E).1 q62) (And.intro ((g18 E).1 q65) (And.intro ((g19 E).1 q64) (And.intro ((g20 E).1 q67) (And.intro ((g21 E).1 q66) (And.intro ((g22 E).1 q69) ((g23 E).1 q68)))))))) (And.intro ((g24 E).1 q71) (And.intro ((g25 E).1 q70) (And.intro ((g26 E).1 q73) (And.intro ((g27 E).1 q72) (And.intro ((g28 E).1 q75) ((g29 E).1 q74))))))))) (And.intro (And.intro ((g30 E).1 q4) (And.intro ((g31 E).1 q2) (And.intro ((g32 E).1 q16) (And.intro ((g33 E).1 q14) (And.intro ((g34 E).1 q12) (And.intro ((g35 E).1 q78) (And.intro ((g36 E).1 q79) ((g37 E).1 q77)))))))) (And.intro ((g38 E).1 q82) (And.intro ((g39 E).1 q83) (And.intro ((g40 E).1 q81) ((g41 E).1 q7))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P253 f := by
  have v57 : P57 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v63 : P63 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v64 : P64 f := And.intro v57 v63
  have v70 : P70 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v71 : P71 f := And.intro v64 v70
  have v76 : P76 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v77 : P77 f := And.intro v71 v76
  have v84 : P84 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v85 : P85 f := And.intro v77 v84
  have v92 : P92 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v93 : P93 f := And.intro v85 v92
  have v100 : P100 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v101 : P101 f := And.intro v93 v100
  have v106 : P106 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v107 : P107 f := And.intro v101 v106
  have v114 : P114 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v115 : P115 f := And.intro v107 v114
  have v120 : P120 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v121 : P121 f := And.intro v115 v120
  have v127 : P127 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v128 : P128 f := And.intro v121 v127
  have v135 : P135 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v136 : P136 f := And.intro v128 v135
  have v142 : P142 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v143 : P143 f := And.intro v136 v142
  have v149 : P149 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v150 : P150 f := And.intro v143 v149
  have v156 : P156 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v157 : P157 f := And.intro v150 v156
  have v161 : P161 f := And.intro ((g32 E).2 h.2.1.2.2.1) v157
  have v166 : P166 f := And.intro ((g33 E).2 h.2.1.2.2.2.1) v161
  have v174 : P174 f := And.intro ((g34 E).2 h.2.1.2.2.2.2.1) v166
  have v184 : P184 f := And.intro ((g35 E).2 h.2.1.2.2.2.2.2.1) ((g36 E).2 h.2.1.2.2.2.2.2.2.1)
  have v195 : P195 f := And.intro v184 ((g37 E).2 h.2.1.2.2.2.2.2.2.2)
  have v196 : P196 f := And.intro v174 v195
  have v204 : P204 f := And.intro ((g38 E).2 h.2.2.1) ((g39 E).2 h.2.2.2.1)
  have v209 : P209 f := And.intro v204 ((g40 E).2 h.2.2.2.2.1)
  have v210 : P210 f := And.intro v196 v209
  have v215 : P215 f := And.intro v210 ((g41 E).2 h.2.2.2.2.2)
  have v251 : P251 f := And.intro ((g30 E).2 h.2.1.1) ((gt_zero (n51 E) rfl).2 (fits (r248 E) (n247 E) (m246 E h) (by norm_num)))
  have v252 : P252 f := And.intro ((g31 E).2 h.2.1.2.1) v251
  have v253 : P253 f := And.intro v252 v215
  exact v253
theorem valid (E : Eqs s u f) : f 51 < f 253 ↔ Valid s u :=
  ((gt_zero (n51 E) rfl).trans (says_pos (b253 E))).trans ⟨back E, forth E⟩
theorem t46 (E : Eqs s u f) : f 46 = (c8 s u) := (add_of (r46 E) (l0 E) (t45 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 254 = (c11 s u) := (pick_yes (r254 E) (valid E) h).trans (t46 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 254 = (s 0) := (pick_no (r254 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 8 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 255 = (c12 s u) := (pick_yes (r255 E) (valid E) h).trans (t44 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 255 = (s 1) := (pick_no (r255 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 8 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t257 (E : Eqs s u f) : f 257 = (c9 s u) := (add_of (r257 E) (l2 E) (mul_of (r256 E) (l18 E) (t48 E)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 258 = (c13 s u) := (pick_yes (r258 E) (valid E) h).trans (t257 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 258 = (s 2) := (pick_no (r258 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 8 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t260 (E : Eqs s u f) : f 260 = (c18 s u) := (unless_of (r260 E) ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r259 E) (t257 E) (n49 E)))) (l3 E) (n50 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 261 = (c18 s u) := (pick_yes (r261 E) (valid E) h).trans (t260 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 261 = (s 3) := (pick_no (r261 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 8 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t262 (E : Eqs s u f) : f 262 = (c14 s u) := (mul_of (r262 E) (l10 E) (t257 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 263 = (c14 s u) := (pick_yes (r263 E) (valid E) h).trans (t262 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 263 = (s 4) := (pick_no (r263 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 8 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p264 (s u : ℕ → ℝ) : ℝ := ((c0 s u) * (c1 s u))
theorem t264 (E : Eqs s u f) : f 264 = (p264 s u) := (mul_of (r264 E) (t22 E) (t25 E))
theorem e14 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) - (x2 * (x3 * x4))) = ((x0 * x1) - ((x3 * x4) * x2)) := by field_identity
theorem t266 (E : Eqs s u f) : f 266 = (c10 s u) := ((sub_of (r266 E) (t264 E) (mul_of (r265 E) (l15 E) (t262 E))).trans (e14 (c0 s u) (c1 s u) (u 6) (u 1) (c9 s u)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 267 = (c15 s u) := (pick_yes (r267 E) (valid E) h).trans (t266 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 267 = (s 5) := (pick_no (r267 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 8 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p270 (s u : ℕ → ℝ) : ℝ := ((u 8) * (c5 s u))
theorem t270 (E : Eqs s u f) : f 270 = (p270 s u) := (mul_of (r270 E) (l17 E) (t44 E))
theorem e15 (x0 x1 x2 x3 x4 : ℝ) : ((x0 + (x1 * x2)) + (x3 * x4)) = (((x1 * x2) + x0) + (x3 * x4)) := by field_identity
theorem t271 (E : Eqs s u f) : f 271 = (c16 s u) := ((add_of (r271 E) (add_of (r269 E) (t266 E) (mul_of (r268 E) (l16 E) (t46 E))) (t270 E)).trans (e15 (c10 s u) (u 7) (c8 s u) (u 8) (c5 s u)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 272 = (c16 s u) := (pick_yes (r272 E) (valid E) h).trans (t271 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 272 = (s 6) := (pick_no (r272 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 8 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e16 (x0 x1 x2 x3 : ℝ) : (x0 * ((x1 * x2) + (x3 * x0))) = (((x1 * x2) + (x3 * x0)) * x0) := by field_identity
theorem t274 (E : Eqs s u f) : f 274 = (c17 s u) := ((mul_of (r274 E) (t44 E) (add_of (r273 E) (t264 E) (t270 E))).trans (e16 (c5 s u) (c0 s u) (c1 s u) (u 8)))
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 275 = (c17 s u) := (pick_yes (r275 E) (valid E) h).trans (t274 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 275 = (s 7) := (pick_no (r275 E) (valid E) h).trans (l7 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 8 then 1 else s 7 := (w7 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y8 (E : Eqs s u f) (h : Valid s u) : f 276 = (0:ℝ) := (pick_yes (r276 E) (valid E) h).trans (n51 E)
theorem w8 (E : Eqs s u f) (h : ¬Valid s u) : f 276 = (1:ℝ) := (pick_no (r276 E) (valid E) h).trans (n50 E)
theorem Y8 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 8 = next s u 8 := y8 (eqs s u) h
theorem W8 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 8 = if 8 = 8 then 1 else s 8 := (w8 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 497080432455507281929022609211732983585154464393103628220078650870252998005831725219840 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 52863604628315098542481673924881368763424025529266877466009925945393155892313063424 k = true → prog.defR s u k := closed_sound (C := 52863604628315098542481673924881368763424025529266877466009925945393155892313063424) (K := []) (N := [40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r40 (eqs s u)) (t37 (eqs s u)) (mul_of (r39 (eqs s u)) (t31 (eqs s u)) (t38 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p37 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1)))) (mul_pos (show (0:ℝ) < (c2 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) h.1.2.1.2.2.1) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.1.2.2.2.2.1) 2)))) (show (0:ℝ) < (p38 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1))))))) trivial) trivial
theorem e17 (x0 x1 : ℝ) (h0 : ((21/20:ℝ) * x1) ≤ x0) (h1 : x1 ≤ (1/400:ℝ)) (h2 : (1/10000:ℝ) ≤ x1) : (0:ℝ) < (x0 - x1) := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), sq_nonneg (x0 * x0), sq_nonneg (x0 * x1), sq_nonneg (x1 * x1), sq_nonneg (x0 - x1)]
theorem d196 (s u : ℕ → ℝ) : prog.defR s u 196 := (defR_ite (k := 176) (c := .gt) (a := 174) (b := 51) (x := 195) (y := 51) wf (by decide +kernel) (by decide +kernel) (dU s u 174 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 100433579875701240162345807072978069046181286740236988055552) (K := []) (N := [40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r40 (eqs s u)) (t37 (eqs s u)) (mul_of (r39 (eqs s u)) (t31 (eqs s u)) (t38 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p37 s u) from (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.2.2)) 2)) (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.2))) (e17 (c1 s u) (u 6) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.1) ((g21 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.1) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.2))) ((g33 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.1)) (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.2))) (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.2))) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.1))))) ((g34 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.2.2))))) (mul_pos (show (0:ℝ) < (c2 s u) from (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.2))) (e17 (c1 s u) (u 6) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.1) ((g21 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.1) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.2))) ((g33 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.1.1.1.1.1.2.2)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.1.1.1.2.2)) 2)))) (show (0:ℝ) < (p38 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).2.2.2.1.2.2)))))))) trivial) trivial 195 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 51 (by decide +kernel) (by decide +kernel))))
theorem d210 (s u : ℕ → ℝ) : prog.defR s u 210 := (defR_ite (k := 190) (c := .gt) (a := 196) (b := 51) (x := 209) (y := 51) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1645303690065860740580104792869337931316008276831192848306012160) (K := []) (N := [40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r40 (eqs s u)) (t37 (eqs s u)) (mul_of (r39 (eqs s u)) (t31 (eqs s u)) (t38 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p37 s u) from (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.2.2)) 2)) (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.2))) (e17 (c1 s u) (u 6) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.1) ((g21 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.1) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.2))) ((g33 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.1)) (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.2))) (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.2))) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.1))))) ((g34 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.2.2))))) (mul_pos (show (0:ℝ) < (c2 s u) from (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.2))) (e17 (c1 s u) (u 6) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.1) ((g21 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.1) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.2))) ((g33 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.1.1.1.1.1.2.2)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.1.1.1.2.2)) 2)))) (show (0:ℝ) < (p38 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2.2.1.2.2)))))))) trivial) trivial 209 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 51 (by decide +kernel) (by decide +kernel))))
theorem d215 (s u : ℕ → ℝ) : prog.defR s u 215 := (defR_ite (k := 195) (c := .gt) (a := 210) (b := 51) (x := 214) (y := 51) wf (by decide +kernel) (by decide +kernel) (d210 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 49365136720402429035082019905899688663057230560820600558106705920) (K := []) (N := [40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r40 (eqs s u)) (t37 (eqs s u)) (mul_of (r39 (eqs s u)) (t31 (eqs s u)) (t38 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p37 s u) from (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.2.2)) 2)) (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.2))) (e17 (c1 s u) (u 6) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.1) ((g21 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.1) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.2))) ((g33 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.1)) (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.2))) (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.2))) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.1))))) ((g34 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.2.2))))) (mul_pos (show (0:ℝ) < (c2 s u) from (add_pos (lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (21/20:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.2))) (e17 (c1 s u) (u 6) ((g32 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.1) ((g21 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.1) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.2))) ((g33 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.1.1.1.1.1.2.2)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.1.1.1.2.2)) 2)))) (show (0:ℝ) < (p38 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n51 (eqs s u)) rfl).trans (says_pos (b210 (eqs s u)))).1 t0).1.1.2.2.2.1.2.2)))))))) trivial) trivial 214 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 51 (by decide +kernel) (by decide +kernel))))
theorem d253 (s u : ℕ → ℝ) : prog.defR s u 253 := (defR_ite (k := 233) (c := .gt) (a := 252) (b := 51) (x := 215) (y := 51) wf (by decide +kernel) (by decide +kernel) (dU s u 252 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t0 => (d215 s u)) (fun t0 => (dU s u 51 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 46 := dV h 46 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 234) (c := .gt) (a := 253) (b := 51) (x := 46) (y := 0) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 235) (c := .gt) (a := 253) (b := 51) (x := 44) (y := 1) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 257 := dV h 257 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 238) (c := .gt) (a := 253) (b := 51) (x := 257) (y := 2) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 260 := dV h 260 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 241) (c := .gt) (a := 253) (b := 51) (x := 260) (y := 3) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 262 := dV h 262 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 243) (c := .gt) (a := 253) (b := 51) (x := 262) (y := 4) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 266 := dV h 266 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 247) (c := .gt) (a := 253) (b := 51) (x := 266) (y := 5) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 271 := dV h 271 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 252) (c := .gt) (a := 253) (b := 51) (x := 271) (y := 6) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 274 := dV h 274 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 255) (c := .gt) (a := 253) (b := 51) (x := 274) (y := 7) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 7) (by decide)))
theorem V8 (h : Valid s u) : prog.defR s u 51 := dV h 51 (by decide +kernel) (by decide +kernel)
theorem D8 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 8 0) := defR_ite (k := 256) (c := .gt) (a := 253) (b := 51) (x := 51) (y := 50) wf (by decide +kernel) (by decide +kernel) (d253 s u) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V8 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 50 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 9 11 8 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h)) (Y8 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 8 then 1 else s j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h)) (W8 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u)) (D8 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 9 11 8 Valid next := judged

#print axioms verdict
