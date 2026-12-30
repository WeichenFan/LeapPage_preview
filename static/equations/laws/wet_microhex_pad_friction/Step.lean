import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract wet_microhex_pad_friction, SHA-256 4b8850b7322aed3e469718eb63699a1303be462f681d6573060404392e397462. `s j` are the states, `u k` the inputs:
(s 0) v_pad
(s 1) h_water
(s 2) E_diss
(s 3) boundary_restored
(s 4) phi_boundary
(s 5) F_fric
(s 6) cof
(s 7) invalid
(u 0) m_pad
(u 1) A_pad
(u 2) mu_dry
(u 3) alpha_pil
(u 4) kappa_ch
(u 5) h_star
(u 6) h_ads
(u 7) h_rough
(u 8) mu_water
(u 9) dt
(u 10) F_pull
(u 11) F_normal
(u 12) rh_amb
-/

/-- h_eq -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 6) * (u 12))
/-- r_dr -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 4) * (u 11))
/-- h_mid -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((s 1) + ((((1/2:ℝ) * (u 9)) * (c1 s u)) * (c0 s u))) / ((1:ℝ) + (((1/2:ℝ) * (u 9)) * (c1 s u))))
/-- dh -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((u 9) * (c1 s u)) * ((c0 s u) - (s 1))) / ((1:ℝ) + (((1/2:ℝ) * (u 9)) * (c1 s u))))
/-- h_next -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c3 s u))
/-- phi_b -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((u 5) ^ 2) / (((u 5) ^ 2) + ((c2 s u) ^ 2)))
/-- F_asp -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((u 2) * (u 3)) * (c5 s u)) * (u 11))
/-- R_visc -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((u 8) * (u 1)) / ((c2 s u) + (u 7)))
/-- dv -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (((u 9) * (((u 10) - (c6 s u)) - ((c7 s u) * (s 0)))) / ((u 0) + (((1/2:ℝ) * (u 9)) * (c7 s u))))
/-- v_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c8 s u))
/-- v_mid -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((1/2:ℝ) * (c8 s u)))
/-- F_tot -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((c6 s u) + ((c7 s u) * (c10 s u)))
/-- cof_val -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((c11 s u) / (u 11))
/-- dE -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (((u 9) * (c11 s u)) * (c10 s u))
/-- E_next -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c13 s u))
/-- next.v_pad -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.h_water -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.E_diss -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c14 s u)
/-- next.phi_boundary -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.F_fric -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.cof -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := (c12 s u)
/-- next.boundary_restored -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := (sel ((c16 s u) ≤ (u 5)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (5:ℝ)) ∧ ((1/100000000:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1/2000:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (100000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (200:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/20:ℝ)) ∧ ((1/5:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (5/2:ℝ)) ∧ ((3/10:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (5:ℝ)) ∧ ((1/2000000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/50000:ℝ)) ∧ ((1/50000000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/2000000:ℝ)) ∧ ((1/10000000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/50000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/2000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1/200:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/2:ℝ)) ∧ ((0:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (500:ℝ)) ∧ ((1/2:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (500:ℝ))
def Ranges4 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 12)) ∧ ((u 12) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u ∧ Ranges4 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ (((u 9) * (c1 s u)) ≤ (2:ℝ)) ∧ (((1/100000000:ℝ) - (s 1)) ≤ (c3 s u)) ∧ ((c3 s u) ≤ ((1/2000:ℝ) - (s 1))) ∧ (((0:ℝ) - (s 0)) ≤ (c8 s u)) ∧ ((c8 s u) ≤ ((5:ℝ) - (s 0))) ∧ ((c13 s u) ≤ ((100000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c15 s u), (c16 s u), (c17 s u), (c21 s u), (c18 s u), (c19 s u), (c20 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 13, [
    .bin .mul 10 11,
    .bin .mul 13 13,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 17 23,
    .bin .mul 12 19,
    .bin .mul 24 25,
    .bin .mul 14 20,
    .bin .mul 26 27,
    .bin .add 1 28,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 26 30,
    .una .rcp 31,
    .bin .mul 29 32,
    .bin .mul 33 33,
    .bin .add 22 34,
    .una .rcp 35,
    .bin .mul 22 36,
    .bin .mul 21 37,
    .bin .mul 19 38,
    .bin .sub 18 39,
    .bin .mul 9 16,
    .bin .add 15 33,
    .una .rcp 42,
    .bin .mul 41 43,
    .bin .mul 0 44,
    .bin .sub 40 45,
    .bin .mul 17 46,
    .bin .mul 24 44,
    .bin .add 8 48,
    .una .rcp 49,
    .bin .mul 47 50,
    .bin .add 0 51,
    .bin .mul 17 25,
    .bin .sub 27 1,
    .bin .mul 53 54,
    .bin .mul 32 55,
    .bin .mul 23 51,
    .bin .add 0 57,
    .bin .mul 44 58,
    .bin .add 39 59,
    .bin .mul 17 60,
    .bin .mul 58 61,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 64 63 30 63,
    .bin .sub 30 65,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 0 67,
    .ite .gt 68 63 63 66,
    .lit 0x3e45798ee2308c3a (1) 100000000,
    .bin .sub 70 1,
    .ite .gt 71 63 30 63,
    .bin .sub 30 72,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 1 74,
    .ite .gt 75 63 63 73,
    .ite .gt 69 63 76 63,
    .una .neg 2,
    .ite .gt 78 63 30 63,
    .bin .sub 30 79,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 2 81,
    .ite .gt 82 63 63 80,
    .ite .gt 77 63 83 63,
    .una .neg 3,
    .ite .gt 85 63 30 63,
    .bin .sub 30 86,
    .bin .sub 3 30,
    .ite .gt 88 63 63 87,
    .ite .gt 84 63 89 63,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 91 8,
    .ite .gt 92 63 30 63,
    .bin .sub 30 93,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 8 95,
    .ite .gt 96 63 63 94,
    .ite .gt 90 63 97 63,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 99 9,
    .ite .gt 100 63 30 63,
    .bin .sub 30 101,
    .bin .sub 9 91,
    .ite .gt 103 63 63 102,
    .ite .gt 98 63 104 63,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 106 10,
    .ite .gt 107 63 30 63,
    .bin .sub 30 108,
    .lit 0x4004000000000000 (5) 2,
    .bin .sub 10 110,
    .ite .gt 111 63 63 109,
    .ite .gt 105 63 112 63,
    .lit 0x3fd3333333333333 (3) 10,
    .bin .sub 114 11,
    .ite .gt 115 63 30 63,
    .bin .sub 30 116,
    .bin .sub 11 30,
    .ite .gt 118 63 63 117,
    .ite .gt 113 63 119 63,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 121 12,
    .ite .gt 122 63 30 63,
    .bin .sub 30 123,
    .bin .sub 12 67,
    .ite .gt 125 63 63 124,
    .ite .gt 120 63 126 63,
    .lit 0x3ea0c6f7a0b5ed8d (1) 2000000,
    .bin .sub 128 13,
    .ite .gt 129 63 30 63,
    .bin .sub 30 130,
    .lit 0x3ef4f8b588e368f1 (1) 50000,
    .bin .sub 13 132,
    .ite .gt 133 63 63 131,
    .ite .gt 127 63 134 63,
    .lit 0x3e55798ee2308c3a (1) 50000000,
    .bin .sub 136 14,
    .ite .gt 137 63 30 63,
    .bin .sub 30 138,
    .bin .sub 14 128,
    .ite .gt 140 63 63 139,
    .ite .gt 135 63 141 63,
    .lit 0x3e7ad7f29abcaf48 (1) 10000000,
    .bin .sub 143 15,
    .ite .gt 144 63 30 63,
    .bin .sub 30 145,
    .bin .sub 15 132,
    .ite .gt 147 63 63 146,
    .ite .gt 142 63 148 63,
    .bin .sub 74 16,
    .ite .gt 150 63 30 63,
    .bin .sub 30 151,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 16 153,
    .ite .gt 154 63 63 152,
    .ite .gt 149 63 155 63,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 157 17,
    .ite .gt 158 63 30 63,
    .bin .sub 30 159,
    .bin .sub 17 23,
    .ite .gt 161 63 63 160,
    .ite .gt 156 63 162 63,
    .una .neg 18,
    .ite .gt 164 63 30 63,
    .bin .sub 30 165,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 18 167,
    .ite .gt 168 63 63 166,
    .ite .gt 163 63 169 63,
    .bin .sub 23 19,
    .ite .gt 171 63 30 63,
    .bin .sub 30 172,
    .bin .sub 19 167,
    .ite .gt 174 63 63 173,
    .ite .gt 170 63 175 63,
    .bin .sub 91 20,
    .ite .gt 177 63 30 63,
    .bin .sub 30 178,
    .bin .sub 20 30,
    .ite .gt 180 63 63 179,
    .ite .gt 176 63 181 63,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 53 183,
    .ite .gt 184 63 63 182,
    .bin .sub 71 56,
    .bin .sub 74 1,
    .bin .sub 56 187,
    .ite .gt 188 63 30 63,
    .bin .sub 30 189,
    .ite .gt 186 63 63 190,
    .ite .gt 185 63 191 63,
    .bin .sub 64 51,
    .bin .sub 67 0,
    .bin .sub 51 194,
    .ite .gt 195 63 30 63,
    .bin .sub 30 196,
    .ite .gt 193 63 63 197,
    .ite .gt 192 63 198 63,
    .bin .sub 81 2,
    .bin .sub 62 200,
    .ite .gt 201 63 30 63,
    .bin .sub 30 202,
    .ite .gt 199 63 203 63,
    .una .abs 0,
    .una .abs 1,
    .bin .add 205 206,
    .una .abs 2,
    .bin .add 207 208,
    .una .abs 3,
    .bin .add 209 210,
    .una .abs 7,
    .bin .add 211 212,
    .una .abs 8,
    .bin .add 213 214,
    .una .abs 9,
    .bin .add 215 216,
    .una .abs 10,
    .bin .add 217 218,
    .una .abs 11,
    .bin .add 219 220,
    .una .abs 12,
    .bin .add 221 222,
    .una .abs 13,
    .bin .add 223 224,
    .una .abs 14,
    .bin .add 225 226,
    .una .abs 15,
    .bin .add 227 228,
    .una .abs 16,
    .bin .add 229 230,
    .una .abs 17,
    .bin .add 231 232,
    .una .abs 18,
    .bin .add 233 234,
    .una .abs 19,
    .bin .add 235 236,
    .una .abs 20,
    .bin .add 237 238,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 240 239,
    .ite .gt 241 63 30 63,
    .una .neg 7,
    .ite .gt 243 63 63 242,
    .ite .gt 7 63 63 244,
    .ite .gt 245 63 204 63,
    .ite .gt 246 63 52 0,
    .bin .add 1 56,
    .ite .gt 246 63 248 1,
    .bin .add 2 62,
    .ite .gt 246 63 250 2,
    .bin .sub 248 13,
    .ite .gt 252 63 3 30,
    .ite .gt 246 63 253 3,
    .ite .gt 246 63 37 4,
    .ite .gt 246 63 60 5,
    .una .rcp 19,
    .bin .mul 60 257,
    .ite .gt 246 63 258 6,
    .ite .gt 246 63 63 30,
    .lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3ea0c6f7a0b5ed8d (4722366482869645) 9444732965739290427392,
    .lit 0x3ef4f8b588e368f1 (5902958103587057) 295147905179352825856,
    .lit 0x3e55798ee2308c3a (3022314549036573) 151115727451828646838272,
    .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464],
  [247, 249, 251, 254, 255, 256, 259, 260], [⟨.ge, 0, 63⟩, ⟨.le, 0, 67⟩, ⟨.ge, 1, 261⟩, ⟨.le, 1, 262⟩, ⟨.ge, 2, 63⟩, ⟨.le, 2, 81⟩, ⟨.ge, 3, 63⟩, ⟨.le, 3, 30⟩, ⟨.ge, 7, 63⟩, ⟨.le, 7, 63⟩, ⟨.ge, 8, 263⟩, ⟨.le, 8, 95⟩, ⟨.ge, 9, 264⟩, ⟨.le, 9, 263⟩, ⟨.ge, 10, 265⟩, ⟨.le, 10, 110⟩, ⟨.ge, 11, 266⟩, ⟨.le, 11, 30⟩, ⟨.ge, 12, 267⟩, ⟨.le, 12, 67⟩, ⟨.ge, 13, 268⟩, ⟨.le, 13, 269⟩, ⟨.ge, 14, 270⟩, ⟨.le, 14, 268⟩, ⟨.ge, 15, 271⟩, ⟨.le, 15, 269⟩, ⟨.ge, 16, 262⟩, ⟨.le, 16, 272⟩, ⟨.ge, 17, 273⟩, ⟨.le, 17, 23⟩, ⟨.ge, 18, 63⟩, ⟨.le, 18, 167⟩, ⟨.ge, 19, 23⟩, ⟨.le, 19, 167⟩, ⟨.ge, 20, 263⟩, ⟨.le, 20, 30⟩]⟩

def B0 : List Node := [.bin .mul 10 11, .bin .mul 13 13, .lit 0x3fe0000000000000 (1) 2, .bin .mul 17 23, .bin .mul 12 19, .bin .mul 24 25, .bin .mul 14 20, .bin .mul 26 27, .bin .add 1 28, .lit 0x3ff0000000000000 (1) 1, .bin .add 26 30, .una .rcp 31, .bin .mul 29 32, .bin .mul 33 33, .bin .add 22 34, .una .rcp 35, .bin .mul 22 36, .bin .mul 21 37, .bin .mul 19 38, .bin .sub 18 39, .bin .mul 9 16, .bin .add 15 33, .una .rcp 42, .bin .mul 41 43, .bin .mul 0 44]
def B1 : List Node := [.bin .sub 40 45, .bin .mul 17 46, .bin .mul 24 44, .bin .add 8 48, .una .rcp 49, .bin .mul 47 50, .bin .add 0 51, .bin .mul 17 25, .bin .sub 27 1, .bin .mul 53 54, .bin .mul 32 55, .bin .mul 23 51, .bin .add 0 57, .bin .mul 44 58, .bin .add 39 59, .bin .mul 17 60, .bin .mul 58 61, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 64 63 30 63, .bin .sub 30 65, .lit 0x4014000000000000 (5) 1, .bin .sub 0 67, .ite .gt 68 63 63 66, .lit 0x3e45798ee2308c3a (1) 100000000]
def B2 : List Node := [.bin .sub 70 1, .ite .gt 71 63 30 63, .bin .sub 30 72, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 1 74, .ite .gt 75 63 63 73, .ite .gt 69 63 76 63, .una .neg 2, .ite .gt 78 63 30 63, .bin .sub 30 79, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 2 81, .ite .gt 82 63 63 80, .ite .gt 77 63 83 63, .una .neg 3, .ite .gt 85 63 30 63, .bin .sub 30 86, .bin .sub 3 30, .ite .gt 88 63 63 87, .ite .gt 84 63 89 63, .lit 0x3fa999999999999a (1) 20, .bin .sub 91 8, .ite .gt 92 63 30 63, .bin .sub 30 93, .lit 0x4069000000000000 (200) 1]
def B3 : List Node := [.bin .sub 8 95, .ite .gt 96 63 63 94, .ite .gt 90 63 97 63, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 99 9, .ite .gt 100 63 30 63, .bin .sub 30 101, .bin .sub 9 91, .ite .gt 103 63 63 102, .ite .gt 98 63 104 63, .lit 0x3fc999999999999a (1) 5, .bin .sub 106 10, .ite .gt 107 63 30 63, .bin .sub 30 108, .lit 0x4004000000000000 (5) 2, .bin .sub 10 110, .ite .gt 111 63 63 109, .ite .gt 105 63 112 63, .lit 0x3fd3333333333333 (3) 10, .bin .sub 114 11, .ite .gt 115 63 30 63, .bin .sub 30 116, .bin .sub 11 30, .ite .gt 118 63 63 117, .ite .gt 113 63 119 63]
def B4 : List Node := [.lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 121 12, .ite .gt 122 63 30 63, .bin .sub 30 123, .bin .sub 12 67, .ite .gt 125 63 63 124, .ite .gt 120 63 126 63, .lit 0x3ea0c6f7a0b5ed8d (1) 2000000, .bin .sub 128 13, .ite .gt 129 63 30 63, .bin .sub 30 130, .lit 0x3ef4f8b588e368f1 (1) 50000, .bin .sub 13 132, .ite .gt 133 63 63 131, .ite .gt 127 63 134 63, .lit 0x3e55798ee2308c3a (1) 50000000, .bin .sub 136 14, .ite .gt 137 63 30 63, .bin .sub 30 138, .bin .sub 14 128, .ite .gt 140 63 63 139, .ite .gt 135 63 141 63, .lit 0x3e7ad7f29abcaf48 (1) 10000000, .bin .sub 143 15, .ite .gt 144 63 30 63]
def B5 : List Node := [.bin .sub 30 145, .bin .sub 15 132, .ite .gt 147 63 63 146, .ite .gt 142 63 148 63, .bin .sub 74 16, .ite .gt 150 63 30 63, .bin .sub 30 151, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 16 153, .ite .gt 154 63 63 152, .ite .gt 149 63 155 63, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 157 17, .ite .gt 158 63 30 63, .bin .sub 30 159, .bin .sub 17 23, .ite .gt 161 63 63 160, .ite .gt 156 63 162 63, .una .neg 18, .ite .gt 164 63 30 63, .bin .sub 30 165, .lit 0x407f400000000000 (500) 1, .bin .sub 18 167, .ite .gt 168 63 63 166, .ite .gt 163 63 169 63]
def B6 : List Node := [.bin .sub 23 19, .ite .gt 171 63 30 63, .bin .sub 30 172, .bin .sub 19 167, .ite .gt 174 63 63 173, .ite .gt 170 63 175 63, .bin .sub 91 20, .ite .gt 177 63 30 63, .bin .sub 30 178, .bin .sub 20 30, .ite .gt 180 63 63 179, .ite .gt 176 63 181 63, .lit 0x4000000000000000 (2) 1, .bin .sub 53 183, .ite .gt 184 63 63 182, .bin .sub 71 56, .bin .sub 74 1, .bin .sub 56 187, .ite .gt 188 63 30 63, .bin .sub 30 189, .ite .gt 186 63 63 190, .ite .gt 185 63 191 63, .bin .sub 64 51, .bin .sub 67 0, .bin .sub 51 194]
def B7 : List Node := [.ite .gt 195 63 30 63, .bin .sub 30 196, .ite .gt 193 63 63 197, .ite .gt 192 63 198 63, .bin .sub 81 2, .bin .sub 62 200, .ite .gt 201 63 30 63, .bin .sub 30 202, .ite .gt 199 63 203 63, .una .abs 0, .una .abs 1, .bin .add 205 206, .una .abs 2, .bin .add 207 208, .una .abs 3, .bin .add 209 210, .una .abs 7, .bin .add 211 212, .una .abs 8, .bin .add 213 214, .una .abs 9, .bin .add 215 216, .una .abs 10, .bin .add 217 218, .una .abs 11]
def B8 : List Node := [.bin .add 219 220, .una .abs 12, .bin .add 221 222, .una .abs 13, .bin .add 223 224, .una .abs 14, .bin .add 225 226, .una .abs 15, .bin .add 227 228, .una .abs 16, .bin .add 229 230, .una .abs 17, .bin .add 231 232, .una .abs 18, .bin .add 233 234, .una .abs 19, .bin .add 235 236, .una .abs 20, .bin .add 237 238, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 240 239, .ite .gt 241 63 30 63, .una .neg 7, .ite .gt 243 63 63 242, .ite .gt 7 63 63 244]
def B9 : List Node := [.ite .gt 245 63 204 63, .ite .gt 246 63 52 0, .bin .add 1 56, .ite .gt 246 63 248 1, .bin .add 2 62, .ite .gt 246 63 250 2, .bin .sub 248 13, .ite .gt 252 63 3 30, .ite .gt 246 63 253 3, .ite .gt 246 63 37 4, .ite .gt 246 63 60 5, .una .rcp 19, .bin .mul 60 257, .ite .gt 246 63 258 6, .ite .gt 246 63 63 30, .lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3ea0c6f7a0b5ed8d (4722366482869645) 9444732965739290427392, .lit 0x3ef4f8b588e368f1 (5902958103587057) 295147905179352825856, .lit 0x3e55798ee2308c3a (3022314549036573) 151115727451828646838272]
def B10 : List Node := [.lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464]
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
theorem S0 (E : Eqs s u f) : f 21 = f 10 * f 11 ∧ f 22 = f 13 * f 13 ∧ f 23 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 24 = f 17 * f 23 ∧ f 25 = f 12 * f 19 ∧ f 26 = f 24 * f 25 ∧ f 27 = f 14 * f 20 ∧ f 28 = f 26 * f 27 ∧ f 29 = f 1 + f 28 ∧ f 30 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 31 = f 26 + f 30 ∧ f 32 = (f 31)⁻¹ ∧ f 33 = f 29 * f 32 ∧ f 34 = f 33 * f 33 ∧ f 35 = f 22 + f 34 ∧ f 36 = (f 35)⁻¹ ∧ f 37 = f 22 * f 36 ∧ f 38 = f 21 * f 37 ∧ f 39 = f 19 * f 38 ∧ f 40 = f 18 - f 39 ∧ f 41 = f 9 * f 16 ∧ f 42 = f 15 + f 33 ∧ f 43 = (f 42)⁻¹ ∧ f 44 = f 41 * f 43 ∧ f 45 = f 0 * f 44 ∧ True := (k0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 10 * f 11 := (S0 E).1
theorem r22 (E : Eqs s u f) : f 22 = f 13 * f 13 := (S0 E).2.1
theorem r23 (E : Eqs s u f) : f 23 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 17 * f 23 := (S0 E).2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 12 * f 19 := (S0 E).2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 24 * f 25 := (S0 E).2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 14 * f 20 := (S0 E).2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 26 * f 27 := (S0 E).2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 1 + f 28 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 26 + f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (f 31)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 29 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 33 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 22 + f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (f 35)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 22 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 21 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 19 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 18 - f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 9 * f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 15 + f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (f 42)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 41 * f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 0 * f 44 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 46 = f 40 - f 45 ∧ f 47 = f 17 * f 46 ∧ f 48 = f 24 * f 44 ∧ f 49 = f 8 + f 48 ∧ f 50 = (f 49)⁻¹ ∧ f 51 = f 47 * f 50 ∧ f 52 = f 0 + f 51 ∧ f 53 = f 17 * f 25 ∧ f 54 = f 27 - f 1 ∧ f 55 = f 53 * f 54 ∧ f 56 = f 32 * f 55 ∧ f 57 = f 23 * f 51 ∧ f 58 = f 0 + f 57 ∧ f 59 = f 44 * f 58 ∧ f 60 = f 39 + f 59 ∧ f 61 = f 17 * f 60 ∧ f 62 = f 58 * f 61 ∧ f 63 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 64 = -f 0 ∧ f 65 = sel (f 63 < f 64) (f 30) (f 63) ∧ f 66 = f 30 - f 65 ∧ f 67 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 68 = f 0 - f 67 ∧ f 69 = sel (f 63 < f 68) (f 63) (f 66) ∧ f 70 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) ∧ True := (k1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 40 - f 45 := (S1 E).1
theorem r47 (E : Eqs s u f) : f 47 = f 17 * f 46 := (S1 E).2.1
theorem r48 (E : Eqs s u f) : f 48 = f 24 * f 44 := (S1 E).2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 8 + f 48 := (S1 E).2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (f 49)⁻¹ := (S1 E).2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 47 * f 50 := (S1 E).2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 0 + f 51 := (S1 E).2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 17 * f 25 := (S1 E).2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 27 - f 1 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 53 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 32 * f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 23 * f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 0 + f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 44 * f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 39 + f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 17 * f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 58 * f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 63 < f 64) (f 30) (f 63) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 30 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 0 - f 67 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 63 < f 68) (f 63) (f 66) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 71 = f 70 - f 1 ∧ f 72 = sel (f 63 < f 71) (f 30) (f 63) ∧ f 73 = f 30 - f 72 ∧ f 74 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 75 = f 1 - f 74 ∧ f 76 = sel (f 63 < f 75) (f 63) (f 73) ∧ f 77 = sel (f 63 < f 69) (f 76) (f 63) ∧ f 78 = -f 2 ∧ f 79 = sel (f 63 < f 78) (f 30) (f 63) ∧ f 80 = f 30 - f 79 ∧ f 81 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 82 = f 2 - f 81 ∧ f 83 = sel (f 63 < f 82) (f 63) (f 80) ∧ f 84 = sel (f 63 < f 77) (f 83) (f 63) ∧ f 85 = -f 3 ∧ f 86 = sel (f 63 < f 85) (f 30) (f 63) ∧ f 87 = f 30 - f 86 ∧ f 88 = f 3 - f 30 ∧ f 89 = sel (f 63 < f 88) (f 63) (f 87) ∧ f 90 = sel (f 63 < f 84) (f 89) (f 63) ∧ f 91 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 92 = f 91 - f 8 ∧ f 93 = sel (f 63 < f 92) (f 30) (f 63) ∧ f 94 = f 30 - f 93 ∧ f 95 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r71 (E : Eqs s u f) : f 71 = f 70 - f 1 := (S2 E).1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 63 < f 71) (f 30) (f 63) := (S2 E).2.1
theorem r73 (E : Eqs s u f) : f 73 = f 30 - f 72 := (S2 E).2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 1 - f 74 := (S2 E).2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 63 < f 75) (f 63) (f 73) := (S2 E).2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 63 < f 69) (f 76) (f 63) := (S2 E).2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = -f 2 := (S2 E).2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 63 < f 78) (f 30) (f 63) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 30 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 2 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 63 < f 82) (f 63) (f 80) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 63 < f 77) (f 83) (f 63) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 63 < f 85) (f 30) (f 63) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 30 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 3 - f 30 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 63 < f 88) (f 63) (f 87) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 63 < f 84) (f 89) (f 63) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 91 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 63 < f 92) (f 30) (f 63) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 30 - f 93 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 96 = f 8 - f 95 ∧ f 97 = sel (f 63 < f 96) (f 63) (f 94) ∧ f 98 = sel (f 63 < f 90) (f 97) (f 63) ∧ f 99 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 100 = f 99 - f 9 ∧ f 101 = sel (f 63 < f 100) (f 30) (f 63) ∧ f 102 = f 30 - f 101 ∧ f 103 = f 9 - f 91 ∧ f 104 = sel (f 63 < f 103) (f 63) (f 102) ∧ f 105 = sel (f 63 < f 98) (f 104) (f 63) ∧ f 106 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 107 = f 106 - f 10 ∧ f 108 = sel (f 63 < f 107) (f 30) (f 63) ∧ f 109 = f 30 - f 108 ∧ f 110 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 111 = f 10 - f 110 ∧ f 112 = sel (f 63 < f 111) (f 63) (f 109) ∧ f 113 = sel (f 63 < f 105) (f 112) (f 63) ∧ f 114 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 115 = f 114 - f 11 ∧ f 116 = sel (f 63 < f 115) (f 30) (f 63) ∧ f 117 = f 30 - f 116 ∧ f 118 = f 11 - f 30 ∧ f 119 = sel (f 63 < f 118) (f 63) (f 117) ∧ f 120 = sel (f 63 < f 113) (f 119) (f 63) ∧ True := (k3 E).1
theorem r96 (E : Eqs s u f) : f 96 = f 8 - f 95 := (S3 E).1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 63 < f 96) (f 63) (f 94) := (S3 E).2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 63 < f 90) (f 97) (f 63) := (S3 E).2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 99 - f 9 := (S3 E).2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 63 < f 100) (f 30) (f 63) := (S3 E).2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 30 - f 101 := (S3 E).2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 9 - f 91 := (S3 E).2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 63 < f 103) (f 63) (f 102) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 63 < f 98) (f 104) (f 63) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 106 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 63 < f 107) (f 30) (f 63) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 30 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 10 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 63 < f 111) (f 63) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 63 < f 105) (f 112) (f 63) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 114 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 63 < f 115) (f 30) (f 63) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 30 - f 116 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 11 - f 30 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 63 < f 118) (f 63) (f 117) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 63 < f 113) (f 119) (f 63) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 121 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 122 = f 121 - f 12 ∧ f 123 = sel (f 63 < f 122) (f 30) (f 63) ∧ f 124 = f 30 - f 123 ∧ f 125 = f 12 - f 67 ∧ f 126 = sel (f 63 < f 125) (f 63) (f 124) ∧ f 127 = sel (f 63 < f 120) (f 126) (f 63) ∧ f 128 = (((1) : ℤ) : ℝ) / ((2000000 : ℕ) : ℝ) ∧ f 129 = f 128 - f 13 ∧ f 130 = sel (f 63 < f 129) (f 30) (f 63) ∧ f 131 = f 30 - f 130 ∧ f 132 = (((1) : ℤ) : ℝ) / ((50000 : ℕ) : ℝ) ∧ f 133 = f 13 - f 132 ∧ f 134 = sel (f 63 < f 133) (f 63) (f 131) ∧ f 135 = sel (f 63 < f 127) (f 134) (f 63) ∧ f 136 = (((1) : ℤ) : ℝ) / ((50000000 : ℕ) : ℝ) ∧ f 137 = f 136 - f 14 ∧ f 138 = sel (f 63 < f 137) (f 30) (f 63) ∧ f 139 = f 30 - f 138 ∧ f 140 = f 14 - f 128 ∧ f 141 = sel (f 63 < f 140) (f 63) (f 139) ∧ f 142 = sel (f 63 < f 135) (f 141) (f 63) ∧ f 143 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ∧ f 144 = f 143 - f 15 ∧ f 145 = sel (f 63 < f 144) (f 30) (f 63) ∧ True := (k4 E).1
theorem r121 (E : Eqs s u f) : f 121 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S4 E).1
theorem r122 (E : Eqs s u f) : f 122 = f 121 - f 12 := (S4 E).2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 63 < f 122) (f 30) (f 63) := (S4 E).2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 30 - f 123 := (S4 E).2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 12 - f 67 := (S4 E).2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 63 < f 125) (f 63) (f 124) := (S4 E).2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 63 < f 120) (f 126) (f 63) := (S4 E).2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((1) : ℤ) : ℝ) / ((2000000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 128 - f 13 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 63 < f 129) (f 30) (f 63) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 30 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = (((1) : ℤ) : ℝ) / ((50000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 13 - f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 63 < f 133) (f 63) (f 131) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 63 < f 127) (f 134) (f 63) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((1) : ℤ) : ℝ) / ((50000000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 136 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 63 < f 137) (f 30) (f 63) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 30 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 14 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 63 < f 140) (f 63) (f 139) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 63 < f 135) (f 141) (f 63) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 143 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 63 < f 144) (f 30) (f 63) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 146 = f 30 - f 145 ∧ f 147 = f 15 - f 132 ∧ f 148 = sel (f 63 < f 147) (f 63) (f 146) ∧ f 149 = sel (f 63 < f 142) (f 148) (f 63) ∧ f 150 = f 74 - f 16 ∧ f 151 = sel (f 63 < f 150) (f 30) (f 63) ∧ f 152 = f 30 - f 151 ∧ f 153 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 154 = f 16 - f 153 ∧ f 155 = sel (f 63 < f 154) (f 63) (f 152) ∧ f 156 = sel (f 63 < f 149) (f 155) (f 63) ∧ f 157 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 158 = f 157 - f 17 ∧ f 159 = sel (f 63 < f 158) (f 30) (f 63) ∧ f 160 = f 30 - f 159 ∧ f 161 = f 17 - f 23 ∧ f 162 = sel (f 63 < f 161) (f 63) (f 160) ∧ f 163 = sel (f 63 < f 156) (f 162) (f 63) ∧ f 164 = -f 18 ∧ f 165 = sel (f 63 < f 164) (f 30) (f 63) ∧ f 166 = f 30 - f 165 ∧ f 167 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 168 = f 18 - f 167 ∧ f 169 = sel (f 63 < f 168) (f 63) (f 166) ∧ f 170 = sel (f 63 < f 163) (f 169) (f 63) ∧ True := (k5 E).1
theorem r146 (E : Eqs s u f) : f 146 = f 30 - f 145 := (S5 E).1
theorem r147 (E : Eqs s u f) : f 147 = f 15 - f 132 := (S5 E).2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 63 < f 147) (f 63) (f 146) := (S5 E).2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 63 < f 142) (f 148) (f 63) := (S5 E).2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 74 - f 16 := (S5 E).2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 63 < f 150) (f 30) (f 63) := (S5 E).2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 30 - f 151 := (S5 E).2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 16 - f 153 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 63 < f 154) (f 63) (f 152) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 63 < f 149) (f 155) (f 63) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 157 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 63 < f 158) (f 30) (f 63) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 30 - f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 17 - f 23 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 63 < f 161) (f 63) (f 160) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 63 < f 156) (f 162) (f 63) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = -f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 63 < f 164) (f 30) (f 63) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 30 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 18 - f 167 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 63 < f 168) (f 63) (f 166) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 63 < f 163) (f 169) (f 63) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 171 = f 23 - f 19 ∧ f 172 = sel (f 63 < f 171) (f 30) (f 63) ∧ f 173 = f 30 - f 172 ∧ f 174 = f 19 - f 167 ∧ f 175 = sel (f 63 < f 174) (f 63) (f 173) ∧ f 176 = sel (f 63 < f 170) (f 175) (f 63) ∧ f 177 = f 91 - f 20 ∧ f 178 = sel (f 63 < f 177) (f 30) (f 63) ∧ f 179 = f 30 - f 178 ∧ f 180 = f 20 - f 30 ∧ f 181 = sel (f 63 < f 180) (f 63) (f 179) ∧ f 182 = sel (f 63 < f 176) (f 181) (f 63) ∧ f 183 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 184 = f 53 - f 183 ∧ f 185 = sel (f 63 < f 184) (f 63) (f 182) ∧ f 186 = f 71 - f 56 ∧ f 187 = f 74 - f 1 ∧ f 188 = f 56 - f 187 ∧ f 189 = sel (f 63 < f 188) (f 30) (f 63) ∧ f 190 = f 30 - f 189 ∧ f 191 = sel (f 63 < f 186) (f 63) (f 190) ∧ f 192 = sel (f 63 < f 185) (f 191) (f 63) ∧ f 193 = f 64 - f 51 ∧ f 194 = f 67 - f 0 ∧ f 195 = f 51 - f 194 ∧ True := (k6 E).1
theorem r171 (E : Eqs s u f) : f 171 = f 23 - f 19 := (S6 E).1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 63 < f 171) (f 30) (f 63) := (S6 E).2.1
theorem r173 (E : Eqs s u f) : f 173 = f 30 - f 172 := (S6 E).2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 19 - f 167 := (S6 E).2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 63 < f 174) (f 63) (f 173) := (S6 E).2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = sel (f 63 < f 170) (f 175) (f 63) := (S6 E).2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 91 - f 20 := (S6 E).2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 63 < f 177) (f 30) (f 63) := (S6 E).2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 30 - f 178 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 20 - f 30 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = sel (f 63 < f 180) (f 63) (f 179) := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 63 < f 176) (f 181) (f 63) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 53 - f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 63 < f 184) (f 63) (f 182) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 71 - f 56 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 74 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 56 - f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 63 < f 188) (f 30) (f 63) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 30 - f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 63 < f 186) (f 63) (f 190) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 63 < f 185) (f 191) (f 63) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 64 - f 51 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 67 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = f 51 - f 194 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 196 = sel (f 63 < f 195) (f 30) (f 63) ∧ f 197 = f 30 - f 196 ∧ f 198 = sel (f 63 < f 193) (f 63) (f 197) ∧ f 199 = sel (f 63 < f 192) (f 198) (f 63) ∧ f 200 = f 81 - f 2 ∧ f 201 = f 62 - f 200 ∧ f 202 = sel (f 63 < f 201) (f 30) (f 63) ∧ f 203 = f 30 - f 202 ∧ f 204 = sel (f 63 < f 199) (f 203) (f 63) ∧ f 205 = |f 0| ∧ f 206 = |f 1| ∧ f 207 = f 205 + f 206 ∧ f 208 = |f 2| ∧ f 209 = f 207 + f 208 ∧ f 210 = |f 3| ∧ f 211 = f 209 + f 210 ∧ f 212 = |f 7| ∧ f 213 = f 211 + f 212 ∧ f 214 = |f 8| ∧ f 215 = f 213 + f 214 ∧ f 216 = |f 9| ∧ f 217 = f 215 + f 216 ∧ f 218 = |f 10| ∧ f 219 = f 217 + f 218 ∧ f 220 = |f 11| ∧ True := (k7 E).1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 63 < f 195) (f 30) (f 63) := (S7 E).1
theorem r197 (E : Eqs s u f) : f 197 = f 30 - f 196 := (S7 E).2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 63 < f 193) (f 63) (f 197) := (S7 E).2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 63 < f 192) (f 198) (f 63) := (S7 E).2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 81 - f 2 := (S7 E).2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 62 - f 200 := (S7 E).2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 63 < f 201) (f 30) (f 63) := (S7 E).2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 30 - f 202 := (S7 E).2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 63 < f 199) (f 203) (f 63) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 205 + f 206 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 207 + f 208 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 209 + f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 211 + f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 213 + f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 215 + f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = f 217 + f 218 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = |f 11| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 221 = f 219 + f 220 ∧ f 222 = |f 12| ∧ f 223 = f 221 + f 222 ∧ f 224 = |f 13| ∧ f 225 = f 223 + f 224 ∧ f 226 = |f 14| ∧ f 227 = f 225 + f 226 ∧ f 228 = |f 15| ∧ f 229 = f 227 + f 228 ∧ f 230 = |f 16| ∧ f 231 = f 229 + f 230 ∧ f 232 = |f 17| ∧ f 233 = f 231 + f 232 ∧ f 234 = |f 18| ∧ f 235 = f 233 + f 234 ∧ f 236 = |f 19| ∧ f 237 = f 235 + f 236 ∧ f 238 = |f 20| ∧ f 239 = f 237 + f 238 ∧ f 240 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 241 = f 240 - f 239 ∧ f 242 = sel (f 63 < f 241) (f 30) (f 63) ∧ f 243 = -f 7 ∧ f 244 = sel (f 63 < f 243) (f 63) (f 242) ∧ f 245 = sel (f 63 < f 7) (f 63) (f 244) ∧ True := (k8 E).1
theorem r221 (E : Eqs s u f) : f 221 = f 219 + f 220 := (S8 E).1
theorem r222 (E : Eqs s u f) : f 222 = |f 12| := (S8 E).2.1
theorem r223 (E : Eqs s u f) : f 223 = f 221 + f 222 := (S8 E).2.2.1
theorem r224 (E : Eqs s u f) : f 224 = |f 13| := (S8 E).2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 223 + f 224 := (S8 E).2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 14| := (S8 E).2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 225 + f 226 := (S8 E).2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = |f 15| := (S8 E).2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 227 + f 228 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 229 + f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 231 + f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 233 + f 234 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = |f 19| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 235 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = |f 20| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 237 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 240 - f 239 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = sel (f 63 < f 241) (f 30) (f 63) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = -f 7 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 63 < f 243) (f 63) (f 242) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = sel (f 63 < f 7) (f 63) (f 244) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 246 = sel (f 63 < f 245) (f 204) (f 63) ∧ f 247 = sel (f 63 < f 246) (f 52) (f 0) ∧ f 248 = f 1 + f 56 ∧ f 249 = sel (f 63 < f 246) (f 248) (f 1) ∧ f 250 = f 2 + f 62 ∧ f 251 = sel (f 63 < f 246) (f 250) (f 2) ∧ f 252 = f 248 - f 13 ∧ f 253 = sel (f 63 < f 252) (f 3) (f 30) ∧ f 254 = sel (f 63 < f 246) (f 253) (f 3) ∧ f 255 = sel (f 63 < f 246) (f 37) (f 4) ∧ f 256 = sel (f 63 < f 246) (f 60) (f 5) ∧ f 257 = (f 19)⁻¹ ∧ f 258 = f 60 * f 257 ∧ f 259 = sel (f 63 < f 246) (f 258) (f 6) ∧ f 260 = sel (f 63 < f 246) (f 63) (f 30) ∧ f 261 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) ∧ f 262 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 263 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 264 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 265 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 266 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 267 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 268 = (((4722366482869645) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) ∧ f 269 = (((5902958103587057) : ℤ) : ℝ) / ((295147905179352825856 : ℕ) : ℝ) ∧ f 270 = (((3022314549036573) : ℤ) : ℝ) / ((151115727451828646838272 : ℕ) : ℝ) ∧ True := (k9 E).1
theorem r246 (E : Eqs s u f) : f 246 = sel (f 63 < f 245) (f 204) (f 63) := (S9 E).1
theorem r247 (E : Eqs s u f) : f 247 = sel (f 63 < f 246) (f 52) (f 0) := (S9 E).2.1
theorem r248 (E : Eqs s u f) : f 248 = f 1 + f 56 := (S9 E).2.2.1
theorem r249 (E : Eqs s u f) : f 249 = sel (f 63 < f 246) (f 248) (f 1) := (S9 E).2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = f 2 + f 62 := (S9 E).2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = sel (f 63 < f 246) (f 250) (f 2) := (S9 E).2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = f 248 - f 13 := (S9 E).2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = sel (f 63 < f 252) (f 3) (f 30) := (S9 E).2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = sel (f 63 < f 246) (f 253) (f 3) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = sel (f 63 < f 246) (f 37) (f 4) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = sel (f 63 < f 246) (f 60) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = (f 19)⁻¹ := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = f 60 * f 257 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = sel (f 63 < f 246) (f 258) (f 6) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = sel (f 63 < f 246) (f 63) (f 30) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = (((4722366482869645) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = (((5902958103587057) : ℤ) : ℝ) / ((295147905179352825856 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r270 (E : Eqs s u f) : f 270 = (((3022314549036573) : ℤ) : ℝ) / ((151115727451828646838272 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 271 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) ∧ f 272 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 273 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ True := a10 E
theorem r271 (E : Eqs s u f) : f 271 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) := (S10 E).1
theorem r272 (E : Eqs s u f) : f 272 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S10 E).2.1
theorem r273 (E : Eqs s u f) : f 273 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S10 E).2.2.1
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
theorem n23 (E : Eqs s u f) : f 23 = (1/2:ℝ) := lit_of (r23 E) (by norm_num)
theorem n30 (E : Eqs s u f) : f 30 = (1:ℝ) := lit_of (r30 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (0:ℝ) := lit_of (r63 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (5:ℝ) := lit_of (r67 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1/100000000:ℝ) := lit_of (r70 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (1/2000:ℝ) := lit_of (r74 E) (by norm_num)
theorem n81 (E : Eqs s u f) : f 81 = (100000:ℝ) := lit_of (r81 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (1/20:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (200:ℝ) := lit_of (r95 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (1/100000:ℝ) := lit_of (r99 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (1/5:ℝ) := lit_of (r106 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (5/2:ℝ) := lit_of (r110 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (3/10:ℝ) := lit_of (r114 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (1/1000:ℝ) := lit_of (r121 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (1/2000000:ℝ) := lit_of (r128 E) (by norm_num)
theorem n132 (E : Eqs s u f) : f 132 = (1/50000:ℝ) := lit_of (r132 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (1/50000000:ℝ) := lit_of (r136 E) (by norm_num)
theorem n143 (E : Eqs s u f) : f 143 = (1/10000000:ℝ) := lit_of (r143 E) (by norm_num)
theorem n153 (E : Eqs s u f) : f 153 = (1/200:ℝ) := lit_of (r153 E) (by norm_num)
theorem n157 (E : Eqs s u f) : f 157 = (1/10000:ℝ) := lit_of (r157 E) (by norm_num)
theorem n167 (E : Eqs s u f) : f 167 = (500:ℝ) := lit_of (r167 E) (by norm_num)
theorem n183 (E : Eqs s u f) : f 183 = (2:ℝ) := lit_of (r183 E) (by norm_num)
theorem n240 (E : Eqs s u f) : f 240 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r240 E) (by norm_num)
theorem n261 (E : Eqs s u f) : f 261 = (3022314549036573/302231454903657293676544:ℝ) := lit_of (r261 E) (by norm_num)
theorem n262 (E : Eqs s u f) : f 262 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r262 E) (by norm_num)
theorem n263 (E : Eqs s u f) : f 263 = (3602879701896397/72057594037927936:ℝ) := lit_of (r263 E) (by norm_num)
theorem n264 (E : Eqs s u f) : f 264 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r264 E) (by norm_num)
theorem n265 (E : Eqs s u f) : f 265 = (3602879701896397/18014398509481984:ℝ) := lit_of (r265 E) (by norm_num)
theorem n266 (E : Eqs s u f) : f 266 = (5404319552844595/18014398509481984:ℝ) := lit_of (r266 E) (by norm_num)
theorem n267 (E : Eqs s u f) : f 267 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r267 E) (by norm_num)
theorem n268 (E : Eqs s u f) : f 268 = (4722366482869645/9444732965739290427392:ℝ) := lit_of (r268 E) (by norm_num)
theorem n269 (E : Eqs s u f) : f 269 = (5902958103587057/295147905179352825856:ℝ) := lit_of (r269 E) (by norm_num)
theorem n270 (E : Eqs s u f) : f 270 = (3022314549036573/151115727451828646838272:ℝ) := lit_of (r270 E) (by norm_num)
theorem n271 (E : Eqs s u f) : f 271 = (944473296573929/9444732965739290427392:ℝ) := lit_of (r271 E) (by norm_num)
theorem n272 (E : Eqs s u f) : f 272 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r272 E) (by norm_num)
theorem n273 (E : Eqs s u f) : f 273 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r273 E) (by norm_num)
def P65 (f : ℕ → ℝ) : Prop := (f 63 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n30 E) (n63 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n30 E) (b65 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 68) ∧ P66 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n63 E) (b66 E)
def P72 (f : ℕ → ℝ) : Prop := (f 63 < f 71)
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_if (r72 E) (n30 E) (n63 E) Iff.rfl
def P73 (f : ℕ → ℝ) : Prop := ¬P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_not (r73 E) (n30 E) (b72 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n63 E) (b73 E)
def P77 (f : ℕ → ℝ) : Prop := P69 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n63 E) rfl).trans (says_pos (b69 E))) (b76 E) (n63 E)
def P79 (f : ℕ → ℝ) : Prop := (f 63 < f 78)
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_if (r79 E) (n30 E) (n63 E) Iff.rfl
def P80 (f : ℕ → ℝ) : Prop := ¬P79 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_not (r80 E) (n30 E) (b79 E)
def P83 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 82) ∧ P80 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_and_not (r83 E) Iff.rfl (n63 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := P77 f ∧ P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and (r84 E) ((gt_zero (n63 E) rfl).trans (says_pos (b77 E))) (b83 E) (n63 E)
def P86 (f : ℕ → ℝ) : Prop := (f 63 < f 85)
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_if (r86 E) (n30 E) (n63 E) Iff.rfl
def P87 (f : ℕ → ℝ) : Prop := ¬P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_not (r87 E) (n30 E) (b86 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 88) ∧ P87 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n63 E) (b87 E)
def P90 (f : ℕ → ℝ) : Prop := P84 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n63 E) rfl).trans (says_pos (b84 E))) (b89 E) (n63 E)
def P93 (f : ℕ → ℝ) : Prop := (f 63 < f 92)
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_if (r93 E) (n30 E) (n63 E) Iff.rfl
def P94 (f : ℕ → ℝ) : Prop := ¬P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_not (r94 E) (n30 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 96) ∧ P94 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n63 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := P90 f ∧ P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and (r98 E) ((gt_zero (n63 E) rfl).trans (says_pos (b90 E))) (b97 E) (n63 E)
def P101 (f : ℕ → ℝ) : Prop := (f 63 < f 100)
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_if (r101 E) (n30 E) (n63 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_not (r102 E) (n30 E) (b101 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 103) ∧ P102 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n63 E) (b102 E)
def P105 (f : ℕ → ℝ) : Prop := P98 f ∧ P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and (r105 E) ((gt_zero (n63 E) rfl).trans (says_pos (b98 E))) (b104 E) (n63 E)
def P108 (f : ℕ → ℝ) : Prop := (f 63 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n30 E) (n63 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n30 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 111) ∧ P109 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n63 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := P105 f ∧ P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and (r113 E) ((gt_zero (n63 E) rfl).trans (says_pos (b105 E))) (b112 E) (n63 E)
def P116 (f : ℕ → ℝ) : Prop := (f 63 < f 115)
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_if (r116 E) (n30 E) (n63 E) Iff.rfl
def P117 (f : ℕ → ℝ) : Prop := ¬P116 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_not (r117 E) (n30 E) (b116 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 118) ∧ P117 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n63 E) (b117 E)
def P120 (f : ℕ → ℝ) : Prop := P113 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n63 E) rfl).trans (says_pos (b113 E))) (b119 E) (n63 E)
def P123 (f : ℕ → ℝ) : Prop := (f 63 < f 122)
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_if (r123 E) (n30 E) (n63 E) Iff.rfl
def P124 (f : ℕ → ℝ) : Prop := ¬P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_not (r124 E) (n30 E) (b123 E)
def P126 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 125) ∧ P124 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and_not (r126 E) Iff.rfl (n63 E) (b124 E)
def P127 (f : ℕ → ℝ) : Prop := P120 f ∧ P126 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and (r127 E) ((gt_zero (n63 E) rfl).trans (says_pos (b120 E))) (b126 E) (n63 E)
def P130 (f : ℕ → ℝ) : Prop := (f 63 < f 129)
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_if (r130 E) (n30 E) (n63 E) Iff.rfl
def P131 (f : ℕ → ℝ) : Prop := ¬P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_not (r131 E) (n30 E) (b130 E)
def P134 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 133) ∧ P131 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and_not (r134 E) Iff.rfl (n63 E) (b131 E)
def P135 (f : ℕ → ℝ) : Prop := P127 f ∧ P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and (r135 E) ((gt_zero (n63 E) rfl).trans (says_pos (b127 E))) (b134 E) (n63 E)
def P138 (f : ℕ → ℝ) : Prop := (f 63 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n30 E) (n63 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n30 E) (b138 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 140) ∧ P139 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n63 E) (b139 E)
def P142 (f : ℕ → ℝ) : Prop := P135 f ∧ P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and (r142 E) ((gt_zero (n63 E) rfl).trans (says_pos (b135 E))) (b141 E) (n63 E)
def P145 (f : ℕ → ℝ) : Prop := (f 63 < f 144)
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_if (r145 E) (n30 E) (n63 E) Iff.rfl
def P146 (f : ℕ → ℝ) : Prop := ¬P145 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_not (r146 E) (n30 E) (b145 E)
def P148 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 147) ∧ P146 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and_not (r148 E) Iff.rfl (n63 E) (b146 E)
def P149 (f : ℕ → ℝ) : Prop := P142 f ∧ P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and (r149 E) ((gt_zero (n63 E) rfl).trans (says_pos (b142 E))) (b148 E) (n63 E)
def P151 (f : ℕ → ℝ) : Prop := (f 63 < f 150)
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_if (r151 E) (n30 E) (n63 E) Iff.rfl
def P152 (f : ℕ → ℝ) : Prop := ¬P151 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_not (r152 E) (n30 E) (b151 E)
def P155 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 154) ∧ P152 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and_not (r155 E) Iff.rfl (n63 E) (b152 E)
def P156 (f : ℕ → ℝ) : Prop := P149 f ∧ P155 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_and (r156 E) ((gt_zero (n63 E) rfl).trans (says_pos (b149 E))) (b155 E) (n63 E)
def P159 (f : ℕ → ℝ) : Prop := (f 63 < f 158)
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_if (r159 E) (n30 E) (n63 E) Iff.rfl
def P160 (f : ℕ → ℝ) : Prop := ¬P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_not (r160 E) (n30 E) (b159 E)
def P162 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 161) ∧ P160 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_and_not (r162 E) Iff.rfl (n63 E) (b160 E)
def P163 (f : ℕ → ℝ) : Prop := P156 f ∧ P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_and (r163 E) ((gt_zero (n63 E) rfl).trans (says_pos (b156 E))) (b162 E) (n63 E)
def P165 (f : ℕ → ℝ) : Prop := (f 63 < f 164)
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_if (r165 E) (n30 E) (n63 E) Iff.rfl
def P166 (f : ℕ → ℝ) : Prop := ¬P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_not (r166 E) (n30 E) (b165 E)
def P169 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 168) ∧ P166 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and_not (r169 E) Iff.rfl (n63 E) (b166 E)
def P170 (f : ℕ → ℝ) : Prop := P163 f ∧ P169 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_and (r170 E) ((gt_zero (n63 E) rfl).trans (says_pos (b163 E))) (b169 E) (n63 E)
def P172 (f : ℕ → ℝ) : Prop := (f 63 < f 171)
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_if (r172 E) (n30 E) (n63 E) Iff.rfl
def P173 (f : ℕ → ℝ) : Prop := ¬P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_not (r173 E) (n30 E) (b172 E)
def P175 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 174) ∧ P173 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and_not (r175 E) Iff.rfl (n63 E) (b173 E)
def P176 (f : ℕ → ℝ) : Prop := P170 f ∧ P175 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_and (r176 E) ((gt_zero (n63 E) rfl).trans (says_pos (b170 E))) (b175 E) (n63 E)
def P178 (f : ℕ → ℝ) : Prop := (f 63 < f 177)
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_if (r178 E) (n30 E) (n63 E) Iff.rfl
def P179 (f : ℕ → ℝ) : Prop := ¬P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_not (r179 E) (n30 E) (b178 E)
def P181 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 180) ∧ P179 f
theorem b181 (E : Eqs s u f) : Says (f 181) (P181 f) := says_and_not (r181 E) Iff.rfl (n63 E) (b179 E)
def P182 (f : ℕ → ℝ) : Prop := P176 f ∧ P181 f
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_and (r182 E) ((gt_zero (n63 E) rfl).trans (says_pos (b176 E))) (b181 E) (n63 E)
def P185 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 184) ∧ P182 f
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_and_not (r185 E) Iff.rfl (n63 E) (b182 E)
def P189 (f : ℕ → ℝ) : Prop := (f 63 < f 188)
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_if (r189 E) (n30 E) (n63 E) Iff.rfl
def P190 (f : ℕ → ℝ) : Prop := ¬P189 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_not (r190 E) (n30 E) (b189 E)
def P191 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 186) ∧ P190 f
theorem b191 (E : Eqs s u f) : Says (f 191) (P191 f) := says_and_not (r191 E) Iff.rfl (n63 E) (b190 E)
def P192 (f : ℕ → ℝ) : Prop := P185 f ∧ P191 f
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_and (r192 E) ((gt_zero (n63 E) rfl).trans (says_pos (b185 E))) (b191 E) (n63 E)
def P196 (f : ℕ → ℝ) : Prop := (f 63 < f 195)
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_if (r196 E) (n30 E) (n63 E) Iff.rfl
def P197 (f : ℕ → ℝ) : Prop := ¬P196 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_not (r197 E) (n30 E) (b196 E)
def P198 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 193) ∧ P197 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_and_not (r198 E) Iff.rfl (n63 E) (b197 E)
def P199 (f : ℕ → ℝ) : Prop := P192 f ∧ P198 f
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_and (r199 E) ((gt_zero (n63 E) rfl).trans (says_pos (b192 E))) (b198 E) (n63 E)
def P202 (f : ℕ → ℝ) : Prop := (f 63 < f 201)
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_if (r202 E) (n30 E) (n63 E) Iff.rfl
def P203 (f : ℕ → ℝ) : Prop := ¬P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_not (r203 E) (n30 E) (b202 E)
def P204 (f : ℕ → ℝ) : Prop := P199 f ∧ P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and (r204 E) ((gt_zero (n63 E) rfl).trans (says_pos (b199 E))) (b203 E) (n63 E)
def P242 (f : ℕ → ℝ) : Prop := (f 63 < f 241)
theorem b242 (E : Eqs s u f) : Says (f 242) (P242 f) := says_if (r242 E) (n30 E) (n63 E) Iff.rfl
def P244 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 243) ∧ P242 f
theorem b244 (E : Eqs s u f) : Says (f 244) (P244 f) := says_and_not (r244 E) Iff.rfl (n63 E) (b242 E)
def P245 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 7) ∧ P244 f
theorem b245 (E : Eqs s u f) : Says (f 245) (P245 f) := says_and_not (r245 E) Iff.rfl (n63 E) (b244 E)
def P246 (f : ℕ → ℝ) : Prop := P245 f ∧ P204 f
theorem b246 (E : Eqs s u f) : Says (f 246) (P246 f) := says_and (r246 E) ((gt_zero (n63 E) rfl).trans (says_pos (b245 E))) (b204 E) (n63 E)
def P260 (f : ℕ → ℝ) : Prop := ¬P246 f
theorem b260 (E : Eqs s u f) : Says (f 260) (P260 f) := says_unless (r260 E) (n63 E) (n30 E) ((gt_zero (n63 E) rfl).trans (says_pos (b246 E)))
noncomputable def p64 (s u : ℕ → ℝ) : ℝ := (-(s 0))
theorem t64 (E : Eqs s u f) : f 64 = (p64 s u) := (neg_of (r64 E) (l0 E))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 63 < f 64) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((t64 E).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 63 < f 68) ↔ ((s 0) ≤ (5:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r68 E) (l0 E) (n67 E))))
noncomputable def p71 (s u : ℕ → ℝ) : ℝ := ((1/100000000:ℝ) - (s 1))
theorem t71 (E : Eqs s u f) : f 71 = (p71 s u) := (sub_of (r71 E) (n70 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 63 < f 71) ↔ ((1/100000000:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (t71 E)))
theorem g3 (E : Eqs s u f) : ¬(f 63 < f 75) ↔ ((s 1) ≤ (1/2000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r75 E) (l1 E) (n74 E))))
theorem g4 (E : Eqs s u f) : ¬(f 63 < f 78) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((neg_of (r78 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 63 < f 82) ↔ ((s 2) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r82 E) (l2 E) (n81 E))))
theorem g6 (E : Eqs s u f) : ¬(f 63 < f 85) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((neg_of (r85 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 63 < f 88) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r88 E) (l3 E) (n30 E))))
theorem g8 (E : Eqs s u f) : ¬(f 63 < f 92) ↔ ((1/20:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r92 E) (n91 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 63 < f 96) ↔ ((u 0) ≤ (200:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r96 E) (l8 E) (n95 E))))
theorem g10 (E : Eqs s u f) : ¬(f 63 < f 100) ↔ ((1/100000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r100 E) (n99 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 63 < f 103) ↔ ((u 1) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r103 E) (l9 E) (n91 E))))
theorem g12 (E : Eqs s u f) : ¬(f 63 < f 107) ↔ ((1/5:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r107 E) (n106 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 63 < f 111) ↔ ((u 2) ≤ (5/2:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r111 E) (l10 E) (n110 E))))
theorem g14 (E : Eqs s u f) : ¬(f 63 < f 115) ↔ ((3/10:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r115 E) (n114 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 63 < f 118) ↔ ((u 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r118 E) (l11 E) (n30 E))))
theorem g16 (E : Eqs s u f) : ¬(f 63 < f 122) ↔ ((1/1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r122 E) (n121 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 63 < f 125) ↔ ((u 4) ≤ (5:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r125 E) (l12 E) (n67 E))))
theorem g18 (E : Eqs s u f) : ¬(f 63 < f 129) ↔ ((1/2000000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r129 E) (n128 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 63 < f 133) ↔ ((u 5) ≤ (1/50000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r133 E) (l13 E) (n132 E))))
theorem g20 (E : Eqs s u f) : ¬(f 63 < f 137) ↔ ((1/50000000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r137 E) (n136 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 63 < f 140) ↔ ((u 6) ≤ (1/2000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r140 E) (l14 E) (n128 E))))
theorem g22 (E : Eqs s u f) : ¬(f 63 < f 144) ↔ ((1/10000000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r144 E) (n143 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 63 < f 147) ↔ ((u 7) ≤ (1/50000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r147 E) (l15 E) (n132 E))))
theorem g24 (E : Eqs s u f) : ¬(f 63 < f 150) ↔ ((1/2000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r150 E) (n74 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 63 < f 154) ↔ ((u 8) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r154 E) (l16 E) (n153 E))))
theorem g26 (E : Eqs s u f) : ¬(f 63 < f 158) ↔ ((1/10000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r158 E) (n157 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 63 < f 161) ↔ ((u 9) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r161 E) (l17 E) (n23 E))))
theorem g28 (E : Eqs s u f) : ¬(f 63 < f 164) ↔ ((0:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((neg_of (r164 E) (l18 E)).trans (e0 (u 10)))))
theorem g29 (E : Eqs s u f) : ¬(f 63 < f 168) ↔ ((u 10) ≤ (500:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r168 E) (l18 E) (n167 E))))
theorem g30 (E : Eqs s u f) : ¬(f 63 < f 171) ↔ ((1/2:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r171 E) (n23 E) (l19 E))))
theorem g31 (E : Eqs s u f) : ¬(f 63 < f 174) ↔ ((u 11) ≤ (500:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r174 E) (l19 E) (n167 E))))
theorem g32 (E : Eqs s u f) : ¬(f 63 < f 177) ↔ ((1/20:ℝ) ≤ (u 12)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r177 E) (n91 E) (l20 E))))
theorem g33 (E : Eqs s u f) : ¬(f 63 < f 180) ↔ ((u 12) ≤ (1:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r180 E) (l20 E) (n30 E))))
theorem g34 (E : Eqs s u f) : ¬(f 63 < f 243) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((neg_of (r243 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 63 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem t25 (E : Eqs s u f) : f 25 = (c1 s u) := (mul_of (r25 E) (l12 E) (l19 E))
noncomputable def p53 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c1 s u))
theorem t53 (E : Eqs s u f) : f 53 = (p53 s u) := (mul_of (r53 E) (l17 E) (t25 E))
theorem g36 (E : Eqs s u f) : ¬(f 63 < f 184) ↔ (((u 9) * (c1 s u)) ≤ (2:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r184 E) (t53 E) (n183 E))))
noncomputable def p24 (s u : ℕ → ℝ) : ℝ := ((u 9) * (1/2:ℝ))
theorem t24 (E : Eqs s u f) : f 24 = (p24 s u) := (mul_of (r24 E) (l17 E) (n23 E))
noncomputable def p26 (s u : ℕ → ℝ) : ℝ := ((p24 s u) * (c1 s u))
theorem t26 (E : Eqs s u f) : f 26 = (p26 s u) := (mul_of (r26 E) (t24 E) (t25 E))
noncomputable def p32 (s u : ℕ → ℝ) : ℝ := (((p26 s u) + (1:ℝ))⁻¹)
theorem t32 (E : Eqs s u f) : f 32 = (p32 s u) := (rcp_of (r32 E) (add_of (r31 E) (t26 E) (n30 E)))
theorem t27 (E : Eqs s u f) : f 27 = (c0 s u) := (mul_of (r27 E) (l14 E) (l20 E))
theorem e2 (x0 x1 x2 x3 : ℝ) : (((((x0 * (1/2:ℝ)) * x1) + (1:ℝ))⁻¹) * ((x0 * x1) * (x2 - x3))) = (((x0 * x1) * (x2 - x3)) / ((1:ℝ) + (((1/2:ℝ) * x0) * x1))) := by field_identity
theorem t56 (E : Eqs s u f) : f 56 = (c3 s u) := ((mul_of (r56 E) (t32 E) (mul_of (r55 E) (t53 E) (sub_of (r54 E) (t27 E) (l1 E)))).trans (e2 (u 9) (c1 s u) (c0 s u) (s 1)))
theorem g37 (E : Eqs s u f) : ¬(f 63 < f 186) ↔ (((1/100000000:ℝ) - (s 1)) ≤ (c3 s u)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r186 E) (t71 E) (t56 E))))
theorem g38 (E : Eqs s u f) : ¬(f 63 < f 188) ↔ ((c3 s u) ≤ ((1/2000:ℝ) - (s 1))) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r188 E) (t56 E) (sub_of (r187 E) (n74 E) (l1 E)))))
noncomputable def p22 (s u : ℕ → ℝ) : ℝ := ((u 5) * (u 5))
theorem t22 (E : Eqs s u f) : f 22 = (p22 s u) := (mul_of (r22 E) (l13 E) (l13 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 + (((x1 * (1/2:ℝ)) * x2) * x3)) * ((((x1 * (1/2:ℝ)) * x2) + (1:ℝ))⁻¹)) = ((x0 + ((((1/2:ℝ) * x1) * x2) * x3)) / ((1:ℝ) + (((1/2:ℝ) * x1) * x2))) := by field_identity
theorem t33 (E : Eqs s u f) : f 33 = (c2 s u) := ((mul_of (r33 E) (add_of (r29 E) (l1 E) (mul_of (r28 E) (t26 E) (t27 E))) (t32 E)).trans (e3 (s 1) (u 9) (c1 s u) (c0 s u)))
theorem e4 (x0 x1 : ℝ) : ((x0 * x0) * (((x0 * x0) + (x1 * x1))⁻¹)) = ((x0 ^ 2) / ((x0 ^ 2) + (x1 ^ 2))) := by field_identity
theorem t37 (E : Eqs s u f) : f 37 = (c5 s u) := ((mul_of (r37 E) (t22 E) (rcp_of (r36 E) (add_of (r35 E) (t22 E) (mul_of (r34 E) (t33 E) (t33 E))))).trans (e4 (u 5) (c2 s u)))
theorem e5 (x0 x1 x2 x3 : ℝ) : (x0 * ((x1 * x2) * x3)) = (((x1 * x2) * x3) * x0) := by field_identity
theorem t39 (E : Eqs s u f) : f 39 = (c6 s u) := ((mul_of (r39 E) (l19 E) (mul_of (r38 E) (mul_of (r21 E) (l10 E) (l11 E)) (t37 E))).trans (e5 (u 11) (u 2) (u 3) (c5 s u)))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) * ((x2 + x3)⁻¹)) = ((x1 * x0) / (x3 + x2)) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c7 s u) := ((mul_of (r44 E) (mul_of (r41 E) (l9 E) (l16 E)) (rcp_of (r43 E) (add_of (r42 E) (l15 E) (t33 E)))).trans (e6 (u 1) (u 8) (u 7) (c2 s u)))
theorem e7 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 * ((x1 - x2) - (x3 * x4))) * ((x5 + ((x0 * (1/2:ℝ)) * x4))⁻¹)) = ((x0 * ((x1 - x2) - (x4 * x3))) / (x5 + (((1/2:ℝ) * x0) * x4))) := by field_identity
theorem t51 (E : Eqs s u f) : f 51 = (c8 s u) := ((mul_of (r51 E) (mul_of (r47 E) (l17 E) (sub_of (r46 E) (sub_of (r40 E) (l18 E) (t39 E)) (mul_of (r45 E) (l0 E) (t44 E)))) (rcp_of (r50 E) (add_of (r49 E) (l8 E) (mul_of (r48 E) (t24 E) (t44 E))))).trans (e7 (u 9) (u 10) (c6 s u) (s 0) (c7 s u) (u 0)))
theorem e8 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g39 (E : Eqs s u f) : ¬(f 63 < f 193) ↔ (((0:ℝ) - (s 0)) ≤ (c8 s u)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r193 E) (t64 E) (t51 E)).trans (e8 (s 0) (c8 s u)))))
theorem g40 (E : Eqs s u f) : ¬(f 63 < f 195) ↔ ((c8 s u) ≤ ((5:ℝ) - (s 0))) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r195 E) (t51 E) (sub_of (r194 E) (n67 E) (l0 E)))))
theorem t58 (E : Eqs s u f) : f 58 = (c10 s u) := (add_of (r58 E) (l0 E) (mul_of (r57 E) (n23 E) (t51 E)))
theorem t60 (E : Eqs s u f) : f 60 = (c11 s u) := (add_of (r60 E) (t39 E) (mul_of (r59 E) (t44 E) (t58 E)))
theorem e9 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x1 * x2) * x0) := by field_identity
theorem t62 (E : Eqs s u f) : f 62 = (c13 s u) := ((mul_of (r62 E) (t58 E) (mul_of (r61 E) (l17 E) (t60 E))).trans (e9 (c10 s u) (u 9) (c11 s u)))
theorem g41 (E : Eqs s u f) : ¬(f 63 < f 201) ↔ ((c13 s u) ≤ ((100000:ℝ) - (s 2))) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r201 E) (t62 E) (sub_of (r200 E) (n81 E) (l2 E)))))
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (5:ℝ) := abs_le_of (r205 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (1/2000:ℝ) := abs_le_of (r206 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (10001/2000:ℝ) := add_bound (r207 E) (m205 E h) (m206 E h) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (100000:ℝ) := abs_le_of (r208 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (200010001/2000:ℝ) := add_bound (r209 E) (m207 E h) (m208 E h) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (1:ℝ) := abs_le_of (r210 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (200012001/2000:ℝ) := add_bound (r211 E) (m209 E h) (m210 E h) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (0:ℝ) := abs_le_of (r212 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (200012001/2000:ℝ) := add_bound (r213 E) (m211 E h) (m212 E h) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (200:ℝ) := abs_le_of (r214 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (200412001/2000:ℝ) := add_bound (r215 E) (m213 E h) (m214 E h) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (1/20:ℝ) := abs_le_of (r216 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (200412101/2000:ℝ) := add_bound (r217 E) (m215 E h) (m216 E h) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (5/2:ℝ) := abs_le_of (r218 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (200417101/2000:ℝ) := add_bound (r219 E) (m217 E h) (m218 E h) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (1:ℝ) := abs_le_of (r220 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (200419101/2000:ℝ) := add_bound (r221 E) (m219 E h) (m220 E h) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (5:ℝ) := abs_le_of (r222 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (200429101/2000:ℝ) := add_bound (r223 E) (m221 E h) (m222 E h) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (1/50000:ℝ) := abs_le_of (r224 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (2505363763/25000:ℝ) := add_bound (r225 E) (m223 E h) (m224 E h) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (1/2000000:ℝ) := abs_le_of (r226 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (200429101041/2000000:ℝ) := add_bound (r227 E) (m225 E h) (m226 E h) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (1/50000:ℝ) := abs_le_of (r228 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (200429101081/2000000:ℝ) := add_bound (r229 E) (m227 E h) (m228 E h) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (1/200:ℝ) := abs_le_of (r230 E) (l16 E) h.1.2.2.2.1.1 h.1.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (200429111081/2000000:ℝ) := add_bound (r231 E) (m229 E h) (m230 E h) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (1/2:ℝ) := abs_le_of (r232 E) (l17 E) h.1.2.2.2.1.2.2.1 h.1.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (200430111081/2000000:ℝ) := add_bound (r233 E) (m231 E h) (m232 E h) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (500:ℝ) := abs_le_of (r234 E) (l18 E) h.1.2.2.2.1.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (201430111081/2000000:ℝ) := add_bound (r235 E) (m233 E h) (m234 E h) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (500:ℝ) := abs_le_of (r236 E) (l19 E) h.1.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (202430111081/2000000:ℝ) := add_bound (r237 E) (m235 E h) (m236 E h) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (1:ℝ) := abs_le_of (r238 E) (l20 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (202432111081/2000000:ℝ) := add_bound (r239 E) (m237 E h) (m238 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P246 f) : Valid s u := by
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
  have q80 := q11.1
  have q81 := q11.2
  have q82 := q9.1
  have q83 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q49) (And.intro ((g3 E).1 q48) (And.intro ((g4 E).1 q51) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q53) ((g7 E).1 q52)))))))) (And.intro (And.intro ((g8 E).1 q55) (And.intro ((g9 E).1 q54) (And.intro ((g10 E).1 q57) (And.intro ((g11 E).1 q56) (And.intro ((g12 E).1 q59) (And.intro ((g13 E).1 q58) (And.intro ((g14 E).1 q61) ((g15 E).1 q60)))))))) (And.intro (And.intro ((g16 E).1 q63) (And.intro ((g17 E).1 q62) (And.intro ((g18 E).1 q65) (And.intro ((g19 E).1 q64) (And.intro ((g20 E).1 q67) (And.intro ((g21 E).1 q66) (And.intro ((g22 E).1 q69) ((g23 E).1 q68)))))))) (And.intro (And.intro ((g24 E).1 q71) (And.intro ((g25 E).1 q70) (And.intro ((g26 E).1 q73) (And.intro ((g27 E).1 q72) (And.intro ((g28 E).1 q75) (And.intro ((g29 E).1 q74) (And.intro ((g30 E).1 q77) ((g31 E).1 q76)))))))) (And.intro ((g32 E).1 q79) ((g33 E).1 q78)))))) (And.intro ((g34 E).1 q4) (And.intro ((g35 E).1 q2) (And.intro ((g36 E).1 q12) (And.intro ((g37 E).1 q80) (And.intro ((g38 E).1 q81) (And.intro ((g39 E).1 q82) (And.intro ((g40 E).1 q83) ((g41 E).1 q7)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P246 f := by
  have v69 : P69 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v76 : P76 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v77 : P77 f := And.intro v69 v76
  have v83 : P83 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v84 : P84 f := And.intro v77 v83
  have v89 : P89 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v90 : P90 f := And.intro v84 v89
  have v97 : P97 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v98 : P98 f := And.intro v90 v97
  have v104 : P104 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v105 : P105 f := And.intro v98 v104
  have v112 : P112 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v113 : P113 f := And.intro v105 v112
  have v119 : P119 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v120 : P120 f := And.intro v113 v119
  have v126 : P126 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v127 : P127 f := And.intro v120 v126
  have v134 : P134 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v135 : P135 f := And.intro v127 v134
  have v141 : P141 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v142 : P142 f := And.intro v135 v141
  have v148 : P148 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v149 : P149 f := And.intro v142 v148
  have v155 : P155 f := And.intro ((g25 E).2 h.1.2.2.2.1.2.1) ((g24 E).2 h.1.2.2.2.1.1)
  have v156 : P156 f := And.intro v149 v155
  have v162 : P162 f := And.intro ((g27 E).2 h.1.2.2.2.1.2.2.2.1) ((g26 E).2 h.1.2.2.2.1.2.2.1)
  have v163 : P163 f := And.intro v156 v162
  have v169 : P169 f := And.intro ((g29 E).2 h.1.2.2.2.1.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.1.2.2.2.2.1)
  have v170 : P170 f := And.intro v163 v169
  have v175 : P175 f := And.intro ((g31 E).2 h.1.2.2.2.1.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.1.2.2.2.2.2.2.1)
  have v176 : P176 f := And.intro v170 v175
  have v181 : P181 f := And.intro ((g33 E).2 h.1.2.2.2.2.2) ((g32 E).2 h.1.2.2.2.2.1)
  have v182 : P182 f := And.intro v176 v181
  have v185 : P185 f := And.intro ((g36 E).2 h.2.2.2.1) v182
  have v191 : P191 f := And.intro ((g37 E).2 h.2.2.2.2.1) ((g38 E).2 h.2.2.2.2.2.1)
  have v192 : P192 f := And.intro v185 v191
  have v198 : P198 f := And.intro ((g39 E).2 h.2.2.2.2.2.2.1) ((g40 E).2 h.2.2.2.2.2.2.2.1)
  have v199 : P199 f := And.intro v192 v198
  have v204 : P204 f := And.intro v199 ((g41 E).2 h.2.2.2.2.2.2.2.2)
  have v244 : P244 f := And.intro ((g34 E).2 h.2.1) ((gt_zero (n63 E) rfl).2 (fits (r241 E) (n240 E) (m239 E h) (by norm_num)))
  have v245 : P245 f := And.intro ((g35 E).2 h.2.2.1) v244
  have v246 : P246 f := And.intro v245 v204
  exact v246
theorem valid (E : Eqs s u f) : f 63 < f 246 ↔ Valid s u :=
  ((gt_zero (n63 E) rfl).trans (says_pos (b246 E))).trans ⟨back E, forth E⟩
theorem t52 (E : Eqs s u f) : f 52 = (c9 s u) := (add_of (r52 E) (l0 E) (t51 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 247 = (c15 s u) := (pick_yes (r247 E) (valid E) h).trans (t52 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 247 = (s 0) := (pick_no (r247 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t248 (E : Eqs s u f) : f 248 = (c4 s u) := (add_of (r248 E) (l1 E) (t56 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 249 = (c16 s u) := (pick_yes (r249 E) (valid E) h).trans (t248 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 249 = (s 1) := (pick_no (r249 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t250 (E : Eqs s u f) : f 250 = (c14 s u) := (add_of (r250 E) (l2 E) (t62 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 251 = (c17 s u) := (pick_yes (r251 E) (valid E) h).trans (t250 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 251 = (s 2) := (pick_no (r251 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t253 (E : Eqs s u f) : f 253 = (c21 s u) := (unless_of (r253 E) ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r252 E) (t248 E) (l13 E)))) (l3 E) (n30 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 254 = (c21 s u) := (pick_yes (r254 E) (valid E) h).trans (t253 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 254 = (s 3) := (pick_no (r254 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 255 = (c18 s u) := (pick_yes (r255 E) (valid E) h).trans (t37 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 255 = (s 4) := (pick_no (r255 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 256 = (c19 s u) := (pick_yes (r256 E) (valid E) h).trans (t60 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 256 = (s 5) := (pick_no (r256 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e10 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t258 (E : Eqs s u f) : f 258 = (c12 s u) := ((mul_of (r258 E) (t60 E) (rcp_of (r257 E) (l19 E))).trans (e10 (c11 s u) (u 11)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 259 = (c20 s u) := (pick_yes (r259 E) (valid E) h).trans (t258 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 259 = (s 6) := (pick_no (r259 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 260 = (0:ℝ) := (pick_yes (r260 E) (valid E) h).trans (n63 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 260 = (1:ℝ) := (pick_no (r260 E) (valid E) h).trans (n30 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 30350496207249634760629845439202301645215002556737094924396758941517026417650434048 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 718725116398810291125212090542207365542367209506651782260557903730690750414848 k = true → prog.defR s u k := closed_sound (C := 718725116398810291125212090542207365542367209506651782260557903730690750414848) (K := []) (N := [19, 31, 35, 42, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l19 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1))) (And.intro (ne_of (add_of (r31 (eqs s u)) (t26 (eqs s u)) (n30 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p26 s u) from (mul_pos (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ)))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1))))) (by norm_num : (0:ℝ) < (1:ℝ))))) (And.intro (ne_of (add_of (r35 (eqs s u)) (t22 (eqs s u)) (mul_of (r34 (eqs s u)) (t33 (eqs s u)) (t33 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p22 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) h.1.2.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) h.1.2.2.1.2.2.1))) (mul_pos (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) h.1.1.2.2.1) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1)))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.2.2.1))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1))))))) (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) h.1.1.2.2.1) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1)))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.2.2.1))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1))))))))))) (And.intro (ne_of (add_of (r42 (eqs s u)) (l15 (eqs s u)) (t33 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) h.1.1.2.2.1) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1)))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.2.2.1))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1)))))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (t24 (eqs s u)) (t44 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1) (mul_pos (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ)))) (show (0:ℝ) < (c7 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.1.2.2.1)) (add_pos (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) h.1.1.2.2.1) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1)))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.2.2.1))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1))))))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1)))))))) trivial))))) trivial
theorem d192 (s u : ℕ → ℝ) : prog.defR s u 192 := (defR_ite (k := 171) (c := .gt) (a := 185) (b := 63) (x := 191) (y := 63) wf (by decide +kernel) (by decide +kernel) (dU s u 185 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 6179022020771263876900855213470046650791355414308550868992) (K := []) (N := [31]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r31 (eqs s u)) (t26 (eqs s u)) (n30 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p26 s u) from (mul_pos (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.2.2)))))) (by norm_num : (0:ℝ) < (1:ℝ))))) trivial) trivial 191 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))))
theorem d199 (s u : ℕ → ℝ) : prog.defR s u 199 := (defR_ite (k := 178) (c := .gt) (a := 192) (b := 63) (x := 198) (y := 63) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 790914818658721776243309467324165968429072034574768214638592) (K := []) (N := [31, 35, 42, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r31 (eqs s u)) (t26 (eqs s u)) (n30 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p26 s u) from (mul_pos (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2)))))) (by norm_num : (0:ℝ) < (1:ℝ))))) (And.intro (ne_of (add_of (r35 (eqs s u)) (t22 (eqs s u)) (mul_of (r34 (eqs s u)) (t33 (eqs s u)) (t33 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p22 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.2.2)))) (mul_pos (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2)))))))) (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2)))))))))))) (And.intro (ne_of (add_of (r42 (eqs s u)) (l15 (eqs s u)) (t33 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.2.2)) (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2))))))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (t24 (eqs s u)) (t44 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))) (show (0:ℝ) < (c7 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.2.2))) (add_pos (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.2.2)))))))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.2.1.1.1.1.1.2.2))))))))) trivial)))) trivial 198 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))))
theorem d204 (s u : ℕ → ℝ) : prog.defR s u 204 := (defR_ite (k := 183) (c := .gt) (a := 199) (b := 63) (x := 203) (y := 63) wf (by decide +kernel) (by decide +kernel) (d199 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 24104070663884854133129431385117439040250914853103636137902080) (K := []) (N := [31, 35, 42, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r31 (eqs s u)) (t26 (eqs s u)) (n30 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p26 s u) from (mul_pos (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2)))))) (by norm_num : (0:ℝ) < (1:ℝ))))) (And.intro (ne_of (add_of (r35 (eqs s u)) (t22 (eqs s u)) (mul_of (r34 (eqs s u)) (t33 (eqs s u)) (t33 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (p22 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.2.2)))) (mul_pos (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2)))))))) (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2)))))))))))) (And.intro (ne_of (add_of (r42 (eqs s u)) (l15 (eqs s u)) (t33 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.2.2)) (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2))))))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (t24 (eqs s u)) (t44 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (show (0:ℝ) < (p24 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))) (show (0:ℝ) < (c7 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2))) (add_pos (show (0:ℝ) < (c2 s u) from (div_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2))))) (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.2.2)))))) (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.2.2)))))))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.2.2))))))))) trivial)))) trivial 203 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))))
theorem d246 (s u : ℕ → ℝ) : prog.defR s u 246 := (defR_ite (k := 225) (c := .gt) (a := 245) (b := 63) (x := 204) (y := 63) wf (by decide +kernel) (by decide +kernel) (dU s u 245 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (d204 s u)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 226) (c := .gt) (a := 246) (b := 63) (x := 52) (y := 0) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 248 := dV h 248 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 228) (c := .gt) (a := 246) (b := 63) (x := 248) (y := 1) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 250 := dV h 250 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 230) (c := .gt) (a := 246) (b := 63) (x := 250) (y := 2) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 253 := dV h 253 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 233) (c := .gt) (a := 246) (b := 63) (x := 253) (y := 3) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 37 := dV h 37 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 234) (c := .gt) (a := 246) (b := 63) (x := 37) (y := 4) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 60 := dV h 60 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 235) (c := .gt) (a := 246) (b := 63) (x := 60) (y := 5) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 258 := dV h 258 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 238) (c := .gt) (a := 246) (b := 63) (x := 258) (y := 6) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 63 := dV h 63 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 239) (c := .gt) (a := 246) (b := 63) (x := 63) (y := 30) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 30 (by decide +kernel) (by decide +kernel)))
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
