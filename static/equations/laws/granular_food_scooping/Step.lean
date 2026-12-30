import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract granular_food_scooping, SHA-256 3cf489260ae95eb72548eec5cec21c046c873f8c3da3ae5e301c541c19e59ac9. `s j` are the states, `u k` the inputs:
(s 0) s_scoop
(s 1) v_scoop
(s 2) m_bowl
(s 3) bowl_full
(s 4) F_cut
(s 5) F_total
(s 6) P_diss
(s 7) invalid
(u 0) m_tool
(u 1) w_blade
(u 2) rho_bulk
(u 3) c_coh
(u 4) N_gamma
(u 5) N_c
(u 6) N_q
(u 7) eta_fill
(u 8) c_grain
(u 9) m_cap
(u 10) dt
(u 11) F_drive
(u 12) z_depth
(u 13) q_sur
-/

/-- F_wdg -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((((((u 2) * (196133/20000:ℝ)) * ((u 12) ^ 2)) * (u 4)) + (((u 3) * (u 12)) * (u 5))) + (((u 13) * (u 12)) * (u 6))))
/-- r_m -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((((u 7) * (u 2)) * (u 1)) * (u 12)) * (s 1))
/-- m_eff -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 0) + (s 2))
/-- r_v -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((u 11) - (c0 s u)) - (((u 8) + (c1 s u)) * (s 1))) / ((c2 s u) + ((u 10) * ((u 8) + (c1 s u)))))
/-- v_next -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 10) * (c3 s u)))
/-- r_s -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.s_scoop -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 10) * (c5 s u)))
/-- next.v_scoop -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 10) * (c3 s u)))
/-- next.m_bowl -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 10) * (c1 s u)))
/-- next.F_cut -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.F_total -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((c0 s u) + ((u 8) * (c4 s u)))
/-- next.P_diss -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((((c0 s u) + ((u 8) * (c4 s u))) * (c4 s u)) + (((1/2:ℝ) * (c1 s u)) * ((c4 s u) ^ 2)))
/-- next.bowl_full -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (sel ((u 9) ≤ (c8 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (2/5:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (3/2:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (5:ℝ)) ∧ ((1/100:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (3/20:ℝ)) ∧ ((400:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1800:ℝ)) ∧ ((10:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (2000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (15:ℝ)) ∧ ((1/2:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (20:ℝ)) ∧ ((1/2:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (20:ℝ)) ∧ ((1/10:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (200:ℝ)) ∧ ((1/20:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (3/2:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1/50:ℝ)) ∧ ((0:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (200:ℝ))
def Ranges4 (s u : ℕ → ℝ) : Prop := ((1/500:ℝ) ≤ (u 12)) ∧ ((u 12) ≤ (3/50:ℝ)) ∧ ((0:ℝ) ≤ (u 13)) ∧ ((u 13) ≤ (2000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u ∧ Ranges4 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ (((u 10) * ((u 8) + (c1 s u))) ≤ ((2:ℝ) * ((u 0) + (s 2)))) ∧ ((((-(4:ℝ)) * (u 10)) * (c3 s u)) ≤ (1:ℝ)) ∧ (((-(u 10)) * (c3 s u)) ≤ (s 1)) ∧ ((((4:ℝ) * (u 10)) * (c3 s u)) ≤ (1:ℝ)) ∧ (((u 10) * (c3 s u)) ≤ ((1:ℝ) - (s 1))) ∧ (((u 10) * (c5 s u)) ≤ ((2/5:ℝ) - (s 0)))
def Requires1 (s u : ℕ → ℝ) : Prop := (((u 10) * (c1 s u)) ≤ ((3/2:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c6 s u), (c7 s u), (c8 s u), (c12 s u), (c9 s u), (c10 s u), (c11 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 14, [
    .lit 0x40239d013a92a305 (196133) 20000,
    .bin .mul 10 22,
    .bin .mul 20 20,
    .bin .mul 23 24,
    .bin .mul 12 25,
    .bin .mul 11 20,
    .bin .mul 13 27,
    .bin .add 26 28,
    .bin .mul 20 21,
    .bin .mul 14 30,
    .bin .add 29 31,
    .bin .mul 9 32,
    .bin .sub 19 33,
    .bin .mul 10 15,
    .bin .mul 9 35,
    .bin .mul 20 36,
    .bin .mul 1 37,
    .bin .add 16 38,
    .bin .mul 1 39,
    .bin .sub 34 40,
    .bin .add 2 8,
    .bin .mul 18 39,
    .bin .add 42 43,
    .una .rcp 44,
    .bin .mul 41 45,
    .bin .mul 18 46,
    .bin .add 1 47,
    .bin .mul 18 48,
    .bin .add 0 49,
    .bin .mul 18 38,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 55 54 52 54,
    .bin .sub 52 56,
    .lit 0x3fd999999999999a (2) 5,
    .bin .sub 0 58,
    .ite .gt 59 54 54 57,
    .una .neg 1,
    .ite .gt 61 54 52 54,
    .bin .sub 52 62,
    .bin .sub 1 52,
    .ite .gt 64 54 54 63,
    .ite .gt 60 54 65 54,
    .una .neg 2,
    .ite .gt 67 54 52 54,
    .bin .sub 52 68,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .sub 2 70,
    .ite .gt 71 54 54 69,
    .ite .gt 66 54 72 54,
    .una .neg 3,
    .ite .gt 74 54 52 54,
    .bin .sub 52 75,
    .bin .sub 3 52,
    .ite .gt 77 54 54 76,
    .ite .gt 73 54 78 54,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 80 8,
    .ite .gt 81 54 52 54,
    .bin .sub 52 82,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 8 84,
    .ite .gt 85 54 54 83,
    .ite .gt 79 54 86 54,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 88 9,
    .ite .gt 89 54 52 54,
    .bin .sub 52 90,
    .lit 0x3fc3333333333333 (3) 20,
    .bin .sub 9 92,
    .ite .gt 93 54 54 91,
    .ite .gt 87 54 94 54,
    .lit 0x4079000000000000 (400) 1,
    .bin .sub 96 10,
    .ite .gt 97 54 52 54,
    .bin .sub 52 98,
    .lit 0x409c200000000000 (1800) 1,
    .bin .sub 10 100,
    .ite .gt 101 54 54 99,
    .ite .gt 95 54 102 54,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 104 11,
    .ite .gt 105 54 52 54,
    .bin .sub 52 106,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 11 108,
    .ite .gt 109 54 54 107,
    .ite .gt 103 54 110 54,
    .bin .sub 53 12,
    .ite .gt 112 54 52 54,
    .bin .sub 52 113,
    .lit 0x402e000000000000 (15) 1,
    .bin .sub 12 115,
    .ite .gt 116 54 54 114,
    .ite .gt 111 54 117 54,
    .bin .sub 53 13,
    .ite .gt 119 54 52 54,
    .bin .sub 52 120,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 13 122,
    .ite .gt 123 54 54 121,
    .ite .gt 118 54 124 54,
    .bin .sub 53 14,
    .ite .gt 126 54 52 54,
    .bin .sub 52 127,
    .bin .sub 14 122,
    .ite .gt 129 54 54 128,
    .ite .gt 125 54 130 54,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 132 15,
    .ite .gt 133 54 52 54,
    .bin .sub 52 134,
    .bin .sub 15 52,
    .ite .gt 136 54 54 135,
    .ite .gt 131 54 137 54,
    .bin .sub 53 16,
    .ite .gt 139 54 52 54,
    .bin .sub 52 140,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 16 142,
    .ite .gt 143 54 54 141,
    .ite .gt 138 54 144 54,
    .bin .sub 80 17,
    .ite .gt 146 54 52 54,
    .bin .sub 52 147,
    .bin .sub 17 70,
    .ite .gt 149 54 54 148,
    .ite .gt 145 54 150 54,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 152 18,
    .ite .gt 153 54 52 54,
    .bin .sub 52 154,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 18 156,
    .ite .gt 157 54 54 155,
    .ite .gt 151 54 158 54,
    .una .neg 19,
    .ite .gt 160 54 52 54,
    .bin .sub 52 161,
    .bin .sub 19 142,
    .ite .gt 163 54 54 162,
    .ite .gt 159 54 164 54,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 166 20,
    .ite .gt 167 54 52 54,
    .bin .sub 52 168,
    .lit 0x3faeb851eb851eb8 (3) 50,
    .bin .sub 20 170,
    .ite .gt 171 54 54 169,
    .ite .gt 165 54 172 54,
    .una .neg 21,
    .ite .gt 174 54 52 54,
    .bin .sub 52 175,
    .bin .sub 21 108,
    .ite .gt 177 54 54 176,
    .ite .gt 173 54 178 54,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 42 180,
    .bin .sub 43 181,
    .ite .gt 182 54 54 179,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .bin .mul 18 185,
    .bin .mul 46 186,
    .bin .sub 187 52,
    .una .neg 18,
    .bin .mul 46 189,
    .bin .sub 190 1,
    .ite .gt 191 54 52 54,
    .bin .sub 52 192,
    .ite .gt 188 54 54 193,
    .ite .gt 183 54 194 54,
    .bin .mul 18 184,
    .bin .mul 46 196,
    .bin .sub 197 52,
    .bin .sub 52 1,
    .bin .sub 47 199,
    .ite .gt 200 54 52 54,
    .bin .sub 52 201,
    .ite .gt 198 54 54 202,
    .ite .gt 195 54 203 54,
    .bin .sub 58 0,
    .bin .sub 49 205,
    .ite .gt 206 54 52 54,
    .bin .sub 52 207,
    .ite .gt 204 54 208 54,
    .bin .sub 70 2,
    .bin .sub 51 210,
    .ite .gt 211 54 54 209,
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
    .una .abs 21,
    .bin .add 247 248,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 250 249,
    .ite .gt 251 54 52 54,
    .una .neg 7,
    .ite .gt 253 54 54 252,
    .ite .gt 7 54 54 254,
    .ite .gt 255 54 212 54,
    .ite .gt 256 54 50 0,
    .ite .gt 256 54 48 1,
    .bin .add 2 51,
    .ite .gt 256 54 259 2,
    .bin .sub 17 259,
    .ite .gt 261 54 3 52,
    .ite .gt 256 54 262 3,
    .ite .gt 256 54 33 4,
    .bin .mul 16 48,
    .bin .add 33 265,
    .ite .gt 256 54 266 5,
    .bin .mul 48 266,
    .bin .mul 38 53,
    .bin .mul 48 48,
    .bin .mul 269 270,
    .bin .add 268 271,
    .ite .gt 256 54 272 6,
    .ite .gt 256 54 54 52,
    .lit 0x3fd999999999999a (3602879701896397) 9007199254740992,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3faeb851eb851eb8 (1080863910568919) 18014398509481984],
  [257, 258, 260, 263, 264, 267, 273, 274], [⟨.ge, 0, 54⟩, ⟨.le, 0, 275⟩, ⟨.ge, 1, 54⟩, ⟨.le, 1, 52⟩, ⟨.ge, 2, 54⟩, ⟨.le, 2, 70⟩, ⟨.ge, 3, 54⟩, ⟨.le, 3, 52⟩, ⟨.ge, 7, 54⟩, ⟨.le, 7, 54⟩, ⟨.ge, 8, 276⟩, ⟨.le, 8, 84⟩, ⟨.ge, 9, 277⟩, ⟨.le, 9, 278⟩, ⟨.ge, 10, 96⟩, ⟨.le, 10, 100⟩, ⟨.ge, 11, 104⟩, ⟨.le, 11, 108⟩, ⟨.ge, 12, 53⟩, ⟨.le, 12, 115⟩, ⟨.ge, 13, 53⟩, ⟨.le, 13, 122⟩, ⟨.ge, 14, 53⟩, ⟨.le, 14, 122⟩, ⟨.ge, 15, 279⟩, ⟨.le, 15, 52⟩, ⟨.ge, 16, 53⟩, ⟨.le, 16, 142⟩, ⟨.ge, 17, 276⟩, ⟨.le, 17, 70⟩, ⟨.ge, 18, 280⟩, ⟨.le, 18, 281⟩, ⟨.ge, 19, 54⟩, ⟨.le, 19, 142⟩, ⟨.ge, 20, 282⟩, ⟨.le, 20, 283⟩, ⟨.ge, 21, 54⟩, ⟨.le, 21, 108⟩]⟩

def B0 : List Node := [.lit 0x40239d013a92a305 (196133) 20000, .bin .mul 10 22, .bin .mul 20 20, .bin .mul 23 24, .bin .mul 12 25, .bin .mul 11 20, .bin .mul 13 27, .bin .add 26 28, .bin .mul 20 21, .bin .mul 14 30, .bin .add 29 31, .bin .mul 9 32, .bin .sub 19 33, .bin .mul 10 15, .bin .mul 9 35, .bin .mul 20 36, .bin .mul 1 37, .bin .add 16 38, .bin .mul 1 39, .bin .sub 34 40, .bin .add 2 8, .bin .mul 18 39, .bin .add 42 43, .una .rcp 44, .bin .mul 41 45]
def B1 : List Node := [.bin .mul 18 46, .bin .add 1 47, .bin .mul 18 48, .bin .add 0 49, .bin .mul 18 38, .lit 0x3ff0000000000000 (1) 1, .lit 0x3fe0000000000000 (1) 2, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 55 54 52 54, .bin .sub 52 56, .lit 0x3fd999999999999a (2) 5, .bin .sub 0 58, .ite .gt 59 54 54 57, .una .neg 1, .ite .gt 61 54 52 54, .bin .sub 52 62, .bin .sub 1 52, .ite .gt 64 54 54 63, .ite .gt 60 54 65 54, .una .neg 2, .ite .gt 67 54 52 54, .bin .sub 52 68, .lit 0x3ff8000000000000 (3) 2, .bin .sub 2 70]
def B2 : List Node := [.ite .gt 71 54 54 69, .ite .gt 66 54 72 54, .una .neg 3, .ite .gt 74 54 52 54, .bin .sub 52 75, .bin .sub 3 52, .ite .gt 77 54 54 76, .ite .gt 73 54 78 54, .lit 0x3fa999999999999a (1) 20, .bin .sub 80 8, .ite .gt 81 54 52 54, .bin .sub 52 82, .lit 0x4014000000000000 (5) 1, .bin .sub 8 84, .ite .gt 85 54 54 83, .ite .gt 79 54 86 54, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 88 9, .ite .gt 89 54 52 54, .bin .sub 52 90, .lit 0x3fc3333333333333 (3) 20, .bin .sub 9 92, .ite .gt 93 54 54 91, .ite .gt 87 54 94 54, .lit 0x4079000000000000 (400) 1]
def B3 : List Node := [.bin .sub 96 10, .ite .gt 97 54 52 54, .bin .sub 52 98, .lit 0x409c200000000000 (1800) 1, .bin .sub 10 100, .ite .gt 101 54 54 99, .ite .gt 95 54 102 54, .lit 0x4024000000000000 (10) 1, .bin .sub 104 11, .ite .gt 105 54 52 54, .bin .sub 52 106, .lit 0x409f400000000000 (2000) 1, .bin .sub 11 108, .ite .gt 109 54 54 107, .ite .gt 103 54 110 54, .bin .sub 53 12, .ite .gt 112 54 52 54, .bin .sub 52 113, .lit 0x402e000000000000 (15) 1, .bin .sub 12 115, .ite .gt 116 54 54 114, .ite .gt 111 54 117 54, .bin .sub 53 13, .ite .gt 119 54 52 54, .bin .sub 52 120]
def B4 : List Node := [.lit 0x4034000000000000 (20) 1, .bin .sub 13 122, .ite .gt 123 54 54 121, .ite .gt 118 54 124 54, .bin .sub 53 14, .ite .gt 126 54 52 54, .bin .sub 52 127, .bin .sub 14 122, .ite .gt 129 54 54 128, .ite .gt 125 54 130 54, .lit 0x3fb999999999999a (1) 10, .bin .sub 132 15, .ite .gt 133 54 52 54, .bin .sub 52 134, .bin .sub 15 52, .ite .gt 136 54 54 135, .ite .gt 131 54 137 54, .bin .sub 53 16, .ite .gt 139 54 52 54, .bin .sub 52 140, .lit 0x4069000000000000 (200) 1, .bin .sub 16 142, .ite .gt 143 54 54 141, .ite .gt 138 54 144 54, .bin .sub 80 17]
def B5 : List Node := [.ite .gt 146 54 52 54, .bin .sub 52 147, .bin .sub 17 70, .ite .gt 149 54 54 148, .ite .gt 145 54 150 54, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 152 18, .ite .gt 153 54 52 54, .bin .sub 52 154, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 18 156, .ite .gt 157 54 54 155, .ite .gt 151 54 158 54, .una .neg 19, .ite .gt 160 54 52 54, .bin .sub 52 161, .bin .sub 19 142, .ite .gt 163 54 54 162, .ite .gt 159 54 164 54, .lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 166 20, .ite .gt 167 54 52 54, .bin .sub 52 168, .lit 0x3faeb851eb851eb8 (3) 50, .bin .sub 20 170]
def B6 : List Node := [.ite .gt 171 54 54 169, .ite .gt 165 54 172 54, .una .neg 21, .ite .gt 174 54 52 54, .bin .sub 52 175, .bin .sub 21 108, .ite .gt 177 54 54 176, .ite .gt 173 54 178 54, .lit 0x4000000000000000 (2) 1, .bin .mul 42 180, .bin .sub 43 181, .ite .gt 182 54 54 179, .lit 0x4010000000000000 (4) 1, .lit 0xc010000000000000 (-4) 1, .bin .mul 18 185, .bin .mul 46 186, .bin .sub 187 52, .una .neg 18, .bin .mul 46 189, .bin .sub 190 1, .ite .gt 191 54 52 54, .bin .sub 52 192, .ite .gt 188 54 54 193, .ite .gt 183 54 194 54, .bin .mul 18 184]
def B7 : List Node := [.bin .mul 46 196, .bin .sub 197 52, .bin .sub 52 1, .bin .sub 47 199, .ite .gt 200 54 52 54, .bin .sub 52 201, .ite .gt 198 54 54 202, .ite .gt 195 54 203 54, .bin .sub 58 0, .bin .sub 49 205, .ite .gt 206 54 52 54, .bin .sub 52 207, .ite .gt 204 54 208 54, .bin .sub 70 2, .bin .sub 51 210, .ite .gt 211 54 54 209, .una .abs 0, .una .abs 1, .bin .add 213 214, .una .abs 2, .bin .add 215 216, .una .abs 3, .bin .add 217 218, .una .abs 7, .bin .add 219 220]
def B8 : List Node := [.una .abs 8, .bin .add 221 222, .una .abs 9, .bin .add 223 224, .una .abs 10, .bin .add 225 226, .una .abs 11, .bin .add 227 228, .una .abs 12, .bin .add 229 230, .una .abs 13, .bin .add 231 232, .una .abs 14, .bin .add 233 234, .una .abs 15, .bin .add 235 236, .una .abs 16, .bin .add 237 238, .una .abs 17, .bin .add 239 240, .una .abs 18, .bin .add 241 242, .una .abs 19, .bin .add 243 244, .una .abs 20]
def B9 : List Node := [.bin .add 245 246, .una .abs 21, .bin .add 247 248, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 250 249, .ite .gt 251 54 52 54, .una .neg 7, .ite .gt 253 54 54 252, .ite .gt 7 54 54 254, .ite .gt 255 54 212 54, .ite .gt 256 54 50 0, .ite .gt 256 54 48 1, .bin .add 2 51, .ite .gt 256 54 259 2, .bin .sub 17 259, .ite .gt 261 54 3 52, .ite .gt 256 54 262 3, .ite .gt 256 54 33 4, .bin .mul 16 48, .bin .add 33 265, .ite .gt 256 54 266 5, .bin .mul 48 266, .bin .mul 38 53, .bin .mul 48 48, .bin .mul 269 270]
def B10 : List Node := [.bin .add 268 271, .ite .gt 256 54 272 6, .ite .gt 256 54 54 52, .lit 0x3fd999999999999a (3602879701896397) 9007199254740992, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3faeb851eb851eb8 (1080863910568919) 18014398509481984]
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
  input : ∀ k < 14, f (8 + k) = u k
  rows : Rows f T0 22
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 22 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 22 ∧ Rows f T1 47 := rows_append B0 T1 22 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 47 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 47 ∧ Rows f T2 72 := rows_append B1 T2 47 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 72 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 72 ∧ Rows f T3 97 := rows_append B2 T3 72 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 97 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 97 ∧ Rows f T4 122 := rows_append B3 T4 97 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 122 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 122 ∧ Rows f T5 147 := rows_append B4 T5 122 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 147 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 147 ∧ Rows f T6 172 := rows_append B5 T6 147 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 172 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 172 ∧ Rows f T7 197 := rows_append B6 T7 172 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 197 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 197 ∧ Rows f T8 222 := rows_append B7 T8 197 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 222 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 222 ∧ Rows f T9 247 := rows_append B8 T9 222 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 247 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 247 ∧ Rows f T10 272 := rows_append B9 T10 247 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 272 := (k9 E).2
theorem S0 (E : Eqs s u f) : f 22 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 23 = f 10 * f 22 ∧ f 24 = f 20 * f 20 ∧ f 25 = f 23 * f 24 ∧ f 26 = f 12 * f 25 ∧ f 27 = f 11 * f 20 ∧ f 28 = f 13 * f 27 ∧ f 29 = f 26 + f 28 ∧ f 30 = f 20 * f 21 ∧ f 31 = f 14 * f 30 ∧ f 32 = f 29 + f 31 ∧ f 33 = f 9 * f 32 ∧ f 34 = f 19 - f 33 ∧ f 35 = f 10 * f 15 ∧ f 36 = f 9 * f 35 ∧ f 37 = f 20 * f 36 ∧ f 38 = f 1 * f 37 ∧ f 39 = f 16 + f 38 ∧ f 40 = f 1 * f 39 ∧ f 41 = f 34 - f 40 ∧ f 42 = f 2 + f 8 ∧ f 43 = f 18 * f 39 ∧ f 44 = f 42 + f 43 ∧ f 45 = (f 44)⁻¹ ∧ f 46 = f 41 * f 45 ∧ True := (k0 E).1
theorem r22 (E : Eqs s u f) : f 22 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S0 E).1
theorem r23 (E : Eqs s u f) : f 23 = f 10 * f 22 := (S0 E).2.1
theorem r24 (E : Eqs s u f) : f 24 = f 20 * f 20 := (S0 E).2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 23 * f 24 := (S0 E).2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 12 * f 25 := (S0 E).2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 11 * f 20 := (S0 E).2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 13 * f 27 := (S0 E).2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 26 + f 28 := (S0 E).2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 20 * f 21 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 14 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 29 + f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 9 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 19 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 10 * f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 9 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 20 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 1 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 16 + f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 1 * f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 34 - f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 2 + f 8 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 18 * f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 42 + f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (f 44)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 41 * f 45 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 47 = f 18 * f 46 ∧ f 48 = f 1 + f 47 ∧ f 49 = f 18 * f 48 ∧ f 50 = f 0 + f 49 ∧ f 51 = f 18 * f 38 ∧ f 52 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 54 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 55 = -f 0 ∧ f 56 = sel (f 54 < f 55) (f 52) (f 54) ∧ f 57 = f 52 - f 56 ∧ f 58 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 59 = f 0 - f 58 ∧ f 60 = sel (f 54 < f 59) (f 54) (f 57) ∧ f 61 = -f 1 ∧ f 62 = sel (f 54 < f 61) (f 52) (f 54) ∧ f 63 = f 52 - f 62 ∧ f 64 = f 1 - f 52 ∧ f 65 = sel (f 54 < f 64) (f 54) (f 63) ∧ f 66 = sel (f 54 < f 60) (f 65) (f 54) ∧ f 67 = -f 2 ∧ f 68 = sel (f 54 < f 67) (f 52) (f 54) ∧ f 69 = f 52 - f 68 ∧ f 70 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 71 = f 2 - f 70 ∧ True := (k1 E).1
theorem r47 (E : Eqs s u f) : f 47 = f 18 * f 46 := (S1 E).1
theorem r48 (E : Eqs s u f) : f 48 = f 1 + f 47 := (S1 E).2.1
theorem r49 (E : Eqs s u f) : f 49 = f 18 * f 48 := (S1 E).2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 0 + f 49 := (S1 E).2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 18 * f 38 := (S1 E).2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 54 < f 55) (f 52) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 52 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 0 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 54 < f 59) (f 54) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 54 < f 61) (f 52) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 52 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 1 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 54 < f 64) (f 54) (f 63) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 54 < f 60) (f 65) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 54 < f 67) (f 52) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 52 - f 68 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 2 - f 70 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 72 = sel (f 54 < f 71) (f 54) (f 69) ∧ f 73 = sel (f 54 < f 66) (f 72) (f 54) ∧ f 74 = -f 3 ∧ f 75 = sel (f 54 < f 74) (f 52) (f 54) ∧ f 76 = f 52 - f 75 ∧ f 77 = f 3 - f 52 ∧ f 78 = sel (f 54 < f 77) (f 54) (f 76) ∧ f 79 = sel (f 54 < f 73) (f 78) (f 54) ∧ f 80 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 81 = f 80 - f 8 ∧ f 82 = sel (f 54 < f 81) (f 52) (f 54) ∧ f 83 = f 52 - f 82 ∧ f 84 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 85 = f 8 - f 84 ∧ f 86 = sel (f 54 < f 85) (f 54) (f 83) ∧ f 87 = sel (f 54 < f 79) (f 86) (f 54) ∧ f 88 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 89 = f 88 - f 9 ∧ f 90 = sel (f 54 < f 89) (f 52) (f 54) ∧ f 91 = f 52 - f 90 ∧ f 92 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 93 = f 9 - f 92 ∧ f 94 = sel (f 54 < f 93) (f 54) (f 91) ∧ f 95 = sel (f 54 < f 87) (f 94) (f 54) ∧ f 96 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 54 < f 71) (f 54) (f 69) := (S2 E).1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 54 < f 66) (f 72) (f 54) := (S2 E).2.1
theorem r74 (E : Eqs s u f) : f 74 = -f 3 := (S2 E).2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 54 < f 74) (f 52) (f 54) := (S2 E).2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 52 - f 75 := (S2 E).2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 3 - f 52 := (S2 E).2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 54 < f 77) (f 54) (f 76) := (S2 E).2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 54 < f 73) (f 78) (f 54) := (S2 E).2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 80 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 54 < f 81) (f 52) (f 54) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 52 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 8 - f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 54 < f 85) (f 54) (f 83) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 54 < f 79) (f 86) (f 54) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 88 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 54 < f 89) (f 52) (f 54) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 52 - f 90 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 9 - f 92 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 54 < f 93) (f 54) (f 91) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 54 < f 87) (f 94) (f 54) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 97 = f 96 - f 10 ∧ f 98 = sel (f 54 < f 97) (f 52) (f 54) ∧ f 99 = f 52 - f 98 ∧ f 100 = (((1800) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 101 = f 10 - f 100 ∧ f 102 = sel (f 54 < f 101) (f 54) (f 99) ∧ f 103 = sel (f 54 < f 95) (f 102) (f 54) ∧ f 104 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 105 = f 104 - f 11 ∧ f 106 = sel (f 54 < f 105) (f 52) (f 54) ∧ f 107 = f 52 - f 106 ∧ f 108 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 109 = f 11 - f 108 ∧ f 110 = sel (f 54 < f 109) (f 54) (f 107) ∧ f 111 = sel (f 54 < f 103) (f 110) (f 54) ∧ f 112 = f 53 - f 12 ∧ f 113 = sel (f 54 < f 112) (f 52) (f 54) ∧ f 114 = f 52 - f 113 ∧ f 115 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 116 = f 12 - f 115 ∧ f 117 = sel (f 54 < f 116) (f 54) (f 114) ∧ f 118 = sel (f 54 < f 111) (f 117) (f 54) ∧ f 119 = f 53 - f 13 ∧ f 120 = sel (f 54 < f 119) (f 52) (f 54) ∧ f 121 = f 52 - f 120 ∧ True := (k3 E).1
theorem r97 (E : Eqs s u f) : f 97 = f 96 - f 10 := (S3 E).1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 54 < f 97) (f 52) (f 54) := (S3 E).2.1
theorem r99 (E : Eqs s u f) : f 99 = f 52 - f 98 := (S3 E).2.2.1
theorem r100 (E : Eqs s u f) : f 100 = (((1800) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 10 - f 100 := (S3 E).2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 54 < f 101) (f 54) (f 99) := (S3 E).2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 54 < f 95) (f 102) (f 54) := (S3 E).2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 104 - f 11 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 54 < f 105) (f 52) (f 54) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 52 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 11 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 54 < f 109) (f 54) (f 107) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 54 < f 103) (f 110) (f 54) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 53 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 54 < f 112) (f 52) (f 54) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 52 - f 113 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 12 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 54 < f 116) (f 54) (f 114) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 54 < f 111) (f 117) (f 54) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 53 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 54 < f 119) (f 52) (f 54) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 52 - f 120 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 122 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 123 = f 13 - f 122 ∧ f 124 = sel (f 54 < f 123) (f 54) (f 121) ∧ f 125 = sel (f 54 < f 118) (f 124) (f 54) ∧ f 126 = f 53 - f 14 ∧ f 127 = sel (f 54 < f 126) (f 52) (f 54) ∧ f 128 = f 52 - f 127 ∧ f 129 = f 14 - f 122 ∧ f 130 = sel (f 54 < f 129) (f 54) (f 128) ∧ f 131 = sel (f 54 < f 125) (f 130) (f 54) ∧ f 132 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 133 = f 132 - f 15 ∧ f 134 = sel (f 54 < f 133) (f 52) (f 54) ∧ f 135 = f 52 - f 134 ∧ f 136 = f 15 - f 52 ∧ f 137 = sel (f 54 < f 136) (f 54) (f 135) ∧ f 138 = sel (f 54 < f 131) (f 137) (f 54) ∧ f 139 = f 53 - f 16 ∧ f 140 = sel (f 54 < f 139) (f 52) (f 54) ∧ f 141 = f 52 - f 140 ∧ f 142 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 143 = f 16 - f 142 ∧ f 144 = sel (f 54 < f 143) (f 54) (f 141) ∧ f 145 = sel (f 54 < f 138) (f 144) (f 54) ∧ f 146 = f 80 - f 17 ∧ True := (k4 E).1
theorem r122 (E : Eqs s u f) : f 122 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).1
theorem r123 (E : Eqs s u f) : f 123 = f 13 - f 122 := (S4 E).2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 54 < f 123) (f 54) (f 121) := (S4 E).2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 54 < f 118) (f 124) (f 54) := (S4 E).2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 53 - f 14 := (S4 E).2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 54 < f 126) (f 52) (f 54) := (S4 E).2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 52 - f 127 := (S4 E).2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 14 - f 122 := (S4 E).2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 54 < f 129) (f 54) (f 128) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 54 < f 125) (f 130) (f 54) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 132 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 54 < f 133) (f 52) (f 54) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 52 - f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 15 - f 52 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 54 < f 136) (f 54) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 54 < f 131) (f 137) (f 54) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 53 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 54 < f 139) (f 52) (f 54) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 52 - f 140 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 16 - f 142 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 54 < f 143) (f 54) (f 141) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 54 < f 138) (f 144) (f 54) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 80 - f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 147 = sel (f 54 < f 146) (f 52) (f 54) ∧ f 148 = f 52 - f 147 ∧ f 149 = f 17 - f 70 ∧ f 150 = sel (f 54 < f 149) (f 54) (f 148) ∧ f 151 = sel (f 54 < f 145) (f 150) (f 54) ∧ f 152 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 153 = f 152 - f 18 ∧ f 154 = sel (f 54 < f 153) (f 52) (f 54) ∧ f 155 = f 52 - f 154 ∧ f 156 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 157 = f 18 - f 156 ∧ f 158 = sel (f 54 < f 157) (f 54) (f 155) ∧ f 159 = sel (f 54 < f 151) (f 158) (f 54) ∧ f 160 = -f 19 ∧ f 161 = sel (f 54 < f 160) (f 52) (f 54) ∧ f 162 = f 52 - f 161 ∧ f 163 = f 19 - f 142 ∧ f 164 = sel (f 54 < f 163) (f 54) (f 162) ∧ f 165 = sel (f 54 < f 159) (f 164) (f 54) ∧ f 166 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 167 = f 166 - f 20 ∧ f 168 = sel (f 54 < f 167) (f 52) (f 54) ∧ f 169 = f 52 - f 168 ∧ f 170 = (((3) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 171 = f 20 - f 170 ∧ True := (k5 E).1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 54 < f 146) (f 52) (f 54) := (S5 E).1
theorem r148 (E : Eqs s u f) : f 148 = f 52 - f 147 := (S5 E).2.1
theorem r149 (E : Eqs s u f) : f 149 = f 17 - f 70 := (S5 E).2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 54 < f 149) (f 54) (f 148) := (S5 E).2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 54 < f 145) (f 150) (f 54) := (S5 E).2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 152 - f 18 := (S5 E).2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 54 < f 153) (f 52) (f 54) := (S5 E).2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 52 - f 154 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 18 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 54 < f 157) (f 54) (f 155) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 54 < f 151) (f 158) (f 54) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = -f 19 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 54 < f 160) (f 52) (f 54) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 52 - f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 19 - f 142 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 54 < f 163) (f 54) (f 162) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 54 < f 159) (f 164) (f 54) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 166 - f 20 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 54 < f 167) (f 52) (f 54) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 52 - f 168 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = (((3) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 20 - f 170 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 172 = sel (f 54 < f 171) (f 54) (f 169) ∧ f 173 = sel (f 54 < f 165) (f 172) (f 54) ∧ f 174 = -f 21 ∧ f 175 = sel (f 54 < f 174) (f 52) (f 54) ∧ f 176 = f 52 - f 175 ∧ f 177 = f 21 - f 108 ∧ f 178 = sel (f 54 < f 177) (f 54) (f 176) ∧ f 179 = sel (f 54 < f 173) (f 178) (f 54) ∧ f 180 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 181 = f 42 * f 180 ∧ f 182 = f 43 - f 181 ∧ f 183 = sel (f 54 < f 182) (f 54) (f 179) ∧ f 184 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 185 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 186 = f 18 * f 185 ∧ f 187 = f 46 * f 186 ∧ f 188 = f 187 - f 52 ∧ f 189 = -f 18 ∧ f 190 = f 46 * f 189 ∧ f 191 = f 190 - f 1 ∧ f 192 = sel (f 54 < f 191) (f 52) (f 54) ∧ f 193 = f 52 - f 192 ∧ f 194 = sel (f 54 < f 188) (f 54) (f 193) ∧ f 195 = sel (f 54 < f 183) (f 194) (f 54) ∧ f 196 = f 18 * f 184 ∧ True := (k6 E).1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 54 < f 171) (f 54) (f 169) := (S6 E).1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 54 < f 165) (f 172) (f 54) := (S6 E).2.1
theorem r174 (E : Eqs s u f) : f 174 = -f 21 := (S6 E).2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 54 < f 174) (f 52) (f 54) := (S6 E).2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 52 - f 175 := (S6 E).2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 21 - f 108 := (S6 E).2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 54 < f 177) (f 54) (f 176) := (S6 E).2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 54 < f 173) (f 178) (f 54) := (S6 E).2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 42 * f 180 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 43 - f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 54 < f 182) (f 54) (f 179) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 18 * f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 46 * f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 187 - f 52 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = -f 18 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 46 * f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 190 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 54 < f 191) (f 52) (f 54) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 52 - f 192 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 54 < f 188) (f 54) (f 193) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 54 < f 183) (f 194) (f 54) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 18 * f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 197 = f 46 * f 196 ∧ f 198 = f 197 - f 52 ∧ f 199 = f 52 - f 1 ∧ f 200 = f 47 - f 199 ∧ f 201 = sel (f 54 < f 200) (f 52) (f 54) ∧ f 202 = f 52 - f 201 ∧ f 203 = sel (f 54 < f 198) (f 54) (f 202) ∧ f 204 = sel (f 54 < f 195) (f 203) (f 54) ∧ f 205 = f 58 - f 0 ∧ f 206 = f 49 - f 205 ∧ f 207 = sel (f 54 < f 206) (f 52) (f 54) ∧ f 208 = f 52 - f 207 ∧ f 209 = sel (f 54 < f 204) (f 208) (f 54) ∧ f 210 = f 70 - f 2 ∧ f 211 = f 51 - f 210 ∧ f 212 = sel (f 54 < f 211) (f 54) (f 209) ∧ f 213 = |f 0| ∧ f 214 = |f 1| ∧ f 215 = f 213 + f 214 ∧ f 216 = |f 2| ∧ f 217 = f 215 + f 216 ∧ f 218 = |f 3| ∧ f 219 = f 217 + f 218 ∧ f 220 = |f 7| ∧ f 221 = f 219 + f 220 ∧ True := (k7 E).1
theorem r197 (E : Eqs s u f) : f 197 = f 46 * f 196 := (S7 E).1
theorem r198 (E : Eqs s u f) : f 198 = f 197 - f 52 := (S7 E).2.1
theorem r199 (E : Eqs s u f) : f 199 = f 52 - f 1 := (S7 E).2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 47 - f 199 := (S7 E).2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 54 < f 200) (f 52) (f 54) := (S7 E).2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 52 - f 201 := (S7 E).2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 54 < f 198) (f 54) (f 202) := (S7 E).2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 54 < f 195) (f 203) (f 54) := (S7 E).2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 58 - f 0 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 49 - f 205 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 54 < f 206) (f 52) (f 54) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 52 - f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 54 < f 204) (f 208) (f 54) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 70 - f 2 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 51 - f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = sel (f 54 < f 211) (f 54) (f 209) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 213 + f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 215 + f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = f 217 + f 218 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = f 219 + f 220 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 222 = |f 8| ∧ f 223 = f 221 + f 222 ∧ f 224 = |f 9| ∧ f 225 = f 223 + f 224 ∧ f 226 = |f 10| ∧ f 227 = f 225 + f 226 ∧ f 228 = |f 11| ∧ f 229 = f 227 + f 228 ∧ f 230 = |f 12| ∧ f 231 = f 229 + f 230 ∧ f 232 = |f 13| ∧ f 233 = f 231 + f 232 ∧ f 234 = |f 14| ∧ f 235 = f 233 + f 234 ∧ f 236 = |f 15| ∧ f 237 = f 235 + f 236 ∧ f 238 = |f 16| ∧ f 239 = f 237 + f 238 ∧ f 240 = |f 17| ∧ f 241 = f 239 + f 240 ∧ f 242 = |f 18| ∧ f 243 = f 241 + f 242 ∧ f 244 = |f 19| ∧ f 245 = f 243 + f 244 ∧ f 246 = |f 20| ∧ True := (k8 E).1
theorem r222 (E : Eqs s u f) : f 222 = |f 8| := (S8 E).1
theorem r223 (E : Eqs s u f) : f 223 = f 221 + f 222 := (S8 E).2.1
theorem r224 (E : Eqs s u f) : f 224 = |f 9| := (S8 E).2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 223 + f 224 := (S8 E).2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 10| := (S8 E).2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 225 + f 226 := (S8 E).2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = |f 11| := (S8 E).2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 227 + f 228 := (S8 E).2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = |f 12| := (S8 E).2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 229 + f 230 := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = |f 13| := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 231 + f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = |f 14| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 233 + f 234 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 235 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 237 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 239 + f 240 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = f 241 + f 242 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = |f 19| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = f 243 + f 244 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r246 (E : Eqs s u f) : f 246 = |f 20| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 247 = f 245 + f 246 ∧ f 248 = |f 21| ∧ f 249 = f 247 + f 248 ∧ f 250 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 251 = f 250 - f 249 ∧ f 252 = sel (f 54 < f 251) (f 52) (f 54) ∧ f 253 = -f 7 ∧ f 254 = sel (f 54 < f 253) (f 54) (f 252) ∧ f 255 = sel (f 54 < f 7) (f 54) (f 254) ∧ f 256 = sel (f 54 < f 255) (f 212) (f 54) ∧ f 257 = sel (f 54 < f 256) (f 50) (f 0) ∧ f 258 = sel (f 54 < f 256) (f 48) (f 1) ∧ f 259 = f 2 + f 51 ∧ f 260 = sel (f 54 < f 256) (f 259) (f 2) ∧ f 261 = f 17 - f 259 ∧ f 262 = sel (f 54 < f 261) (f 3) (f 52) ∧ f 263 = sel (f 54 < f 256) (f 262) (f 3) ∧ f 264 = sel (f 54 < f 256) (f 33) (f 4) ∧ f 265 = f 16 * f 48 ∧ f 266 = f 33 + f 265 ∧ f 267 = sel (f 54 < f 256) (f 266) (f 5) ∧ f 268 = f 48 * f 266 ∧ f 269 = f 38 * f 53 ∧ f 270 = f 48 * f 48 ∧ f 271 = f 269 * f 270 ∧ True := (k9 E).1
theorem r247 (E : Eqs s u f) : f 247 = f 245 + f 246 := (S9 E).1
theorem r248 (E : Eqs s u f) : f 248 = |f 21| := (S9 E).2.1
theorem r249 (E : Eqs s u f) : f 249 = f 247 + f 248 := (S9 E).2.2.1
theorem r250 (E : Eqs s u f) : f 250 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = f 250 - f 249 := (S9 E).2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 54 < f 251) (f 52) (f 54) := (S9 E).2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = -f 7 := (S9 E).2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = sel (f 54 < f 253) (f 54) (f 252) := (S9 E).2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = sel (f 54 < f 7) (f 54) (f 254) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = sel (f 54 < f 255) (f 212) (f 54) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = sel (f 54 < f 256) (f 50) (f 0) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = sel (f 54 < f 256) (f 48) (f 1) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = f 2 + f 51 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = sel (f 54 < f 256) (f 259) (f 2) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = f 17 - f 259 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = sel (f 54 < f 261) (f 3) (f 52) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = sel (f 54 < f 256) (f 262) (f 3) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = sel (f 54 < f 256) (f 33) (f 4) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = f 16 * f 48 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = f 33 + f 265 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = sel (f 54 < f 256) (f 266) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = f 48 * f 266 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = f 38 * f 53 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r270 (E : Eqs s u f) : f 270 = f 48 * f 48 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r271 (E : Eqs s u f) : f 271 = f 269 * f 270 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 272 = f 268 + f 271 ∧ f 273 = sel (f 54 < f 256) (f 272) (f 6) ∧ f 274 = sel (f 54 < f 256) (f 54) (f 52) ∧ f 275 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 276 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 277 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 278 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 279 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 280 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 281 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 282 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 283 = (((1080863910568919) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ True := a10 E
theorem r272 (E : Eqs s u f) : f 272 = f 268 + f 271 := (S10 E).1
theorem r273 (E : Eqs s u f) : f 273 = sel (f 54 < f 256) (f 272) (f 6) := (S10 E).2.1
theorem r274 (E : Eqs s u f) : f 274 = sel (f 54 < f 256) (f 54) (f 52) := (S10 E).2.2.1
theorem r275 (E : Eqs s u f) : f 275 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S10 E).2.2.2.1
theorem r276 (E : Eqs s u f) : f 276 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S10 E).2.2.2.2.1
theorem r277 (E : Eqs s u f) : f 277 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.1
theorem r278 (E : Eqs s u f) : f 278 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.1
theorem r279 (E : Eqs s u f) : f 279 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.1
theorem r280 (E : Eqs s u f) : f 280 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.1
theorem r281 (E : Eqs s u f) : f 281 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.1
theorem r282 (E : Eqs s u f) : f 282 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.1
theorem r283 (E : Eqs s u f) : f 283 = (((1080863910568919) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l21 (E : Eqs s u f) : f 21 = (u 13) := E.input 13 (by decide)
theorem n22 (E : Eqs s u f) : f 22 = (196133/20000:ℝ) := lit_of (r22 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (1:ℝ) := lit_of (r52 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (1/2:ℝ) := lit_of (r53 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (0:ℝ) := lit_of (r54 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (2/5:ℝ) := lit_of (r58 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (3/2:ℝ) := lit_of (r70 E) (by norm_num)
theorem n80 (E : Eqs s u f) : f 80 = (1/20:ℝ) := lit_of (r80 E) (by norm_num)
theorem n84 (E : Eqs s u f) : f 84 = (5:ℝ) := lit_of (r84 E) (by norm_num)
theorem n88 (E : Eqs s u f) : f 88 = (1/100:ℝ) := lit_of (r88 E) (by norm_num)
theorem n92 (E : Eqs s u f) : f 92 = (3/20:ℝ) := lit_of (r92 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (400:ℝ) := lit_of (r96 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (1800:ℝ) := lit_of (r100 E) (by norm_num)
theorem n104 (E : Eqs s u f) : f 104 = (10:ℝ) := lit_of (r104 E) (by norm_num)
theorem n108 (E : Eqs s u f) : f 108 = (2000:ℝ) := lit_of (r108 E) (by norm_num)
theorem n115 (E : Eqs s u f) : f 115 = (15:ℝ) := lit_of (r115 E) (by norm_num)
theorem n122 (E : Eqs s u f) : f 122 = (20:ℝ) := lit_of (r122 E) (by norm_num)
theorem n132 (E : Eqs s u f) : f 132 = (1/10:ℝ) := lit_of (r132 E) (by norm_num)
theorem n142 (E : Eqs s u f) : f 142 = (200:ℝ) := lit_of (r142 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (1/100000:ℝ) := lit_of (r152 E) (by norm_num)
theorem n156 (E : Eqs s u f) : f 156 = (1/50:ℝ) := lit_of (r156 E) (by norm_num)
theorem n166 (E : Eqs s u f) : f 166 = (1/500:ℝ) := lit_of (r166 E) (by norm_num)
theorem n170 (E : Eqs s u f) : f 170 = (3/50:ℝ) := lit_of (r170 E) (by norm_num)
theorem n180 (E : Eqs s u f) : f 180 = (2:ℝ) := lit_of (r180 E) (by norm_num)
theorem n184 (E : Eqs s u f) : f 184 = (4:ℝ) := lit_of (r184 E) (by norm_num)
theorem n185 (E : Eqs s u f) : f 185 = (-4:ℝ) := lit_of (r185 E) (by norm_num)
theorem n250 (E : Eqs s u f) : f 250 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r250 E) (by norm_num)
theorem n275 (E : Eqs s u f) : f 275 = (3602879701896397/9007199254740992:ℝ) := lit_of (r275 E) (by norm_num)
theorem n276 (E : Eqs s u f) : f 276 = (3602879701896397/72057594037927936:ℝ) := lit_of (r276 E) (by norm_num)
theorem n277 (E : Eqs s u f) : f 277 = (5764607523034235/576460752303423488:ℝ) := lit_of (r277 E) (by norm_num)
theorem n278 (E : Eqs s u f) : f 278 = (5404319552844595/36028797018963968:ℝ) := lit_of (r278 E) (by norm_num)
theorem n279 (E : Eqs s u f) : f 279 = (3602879701896397/36028797018963968:ℝ) := lit_of (r279 E) (by norm_num)
theorem n280 (E : Eqs s u f) : f 280 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r280 E) (by norm_num)
theorem n281 (E : Eqs s u f) : f 281 = (5764607523034235/288230376151711744:ℝ) := lit_of (r281 E) (by norm_num)
theorem n282 (E : Eqs s u f) : f 282 = (1152921504606847/576460752303423488:ℝ) := lit_of (r282 E) (by norm_num)
theorem n283 (E : Eqs s u f) : f 283 = (1080863910568919/18014398509481984:ℝ) := lit_of (r283 E) (by norm_num)
def P56 (f : ℕ → ℝ) : Prop := (f 54 < f 55)
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_if (r56 E) (n52 E) (n54 E) Iff.rfl
def P57 (f : ℕ → ℝ) : Prop := ¬P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_not (r57 E) (n52 E) (b56 E)
def P60 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 59) ∧ P57 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_and_not (r60 E) Iff.rfl (n54 E) (b57 E)
def P62 (f : ℕ → ℝ) : Prop := (f 54 < f 61)
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_if (r62 E) (n52 E) (n54 E) Iff.rfl
def P63 (f : ℕ → ℝ) : Prop := ¬P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_not (r63 E) (n52 E) (b62 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 64) ∧ P63 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n54 E) (b63 E)
def P66 (f : ℕ → ℝ) : Prop := P60 f ∧ P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and (r66 E) ((gt_zero (n54 E) rfl).trans (says_pos (b60 E))) (b65 E) (n54 E)
def P68 (f : ℕ → ℝ) : Prop := (f 54 < f 67)
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_if (r68 E) (n52 E) (n54 E) Iff.rfl
def P69 (f : ℕ → ℝ) : Prop := ¬P68 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_not (r69 E) (n52 E) (b68 E)
def P72 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 71) ∧ P69 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and_not (r72 E) Iff.rfl (n54 E) (b69 E)
def P73 (f : ℕ → ℝ) : Prop := P66 f ∧ P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and (r73 E) ((gt_zero (n54 E) rfl).trans (says_pos (b66 E))) (b72 E) (n54 E)
def P75 (f : ℕ → ℝ) : Prop := (f 54 < f 74)
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_if (r75 E) (n52 E) (n54 E) Iff.rfl
def P76 (f : ℕ → ℝ) : Prop := ¬P75 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_not (r76 E) (n52 E) (b75 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 77) ∧ P76 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n54 E) (b76 E)
def P79 (f : ℕ → ℝ) : Prop := P73 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n54 E) rfl).trans (says_pos (b73 E))) (b78 E) (n54 E)
def P82 (f : ℕ → ℝ) : Prop := (f 54 < f 81)
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_if (r82 E) (n52 E) (n54 E) Iff.rfl
def P83 (f : ℕ → ℝ) : Prop := ¬P82 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_not (r83 E) (n52 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 85) ∧ P83 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and_not (r86 E) Iff.rfl (n54 E) (b83 E)
def P87 (f : ℕ → ℝ) : Prop := P79 f ∧ P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and (r87 E) ((gt_zero (n54 E) rfl).trans (says_pos (b79 E))) (b86 E) (n54 E)
def P90 (f : ℕ → ℝ) : Prop := (f 54 < f 89)
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_if (r90 E) (n52 E) (n54 E) Iff.rfl
def P91 (f : ℕ → ℝ) : Prop := ¬P90 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_not (r91 E) (n52 E) (b90 E)
def P94 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 93) ∧ P91 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and_not (r94 E) Iff.rfl (n54 E) (b91 E)
def P95 (f : ℕ → ℝ) : Prop := P87 f ∧ P94 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and (r95 E) ((gt_zero (n54 E) rfl).trans (says_pos (b87 E))) (b94 E) (n54 E)
def P98 (f : ℕ → ℝ) : Prop := (f 54 < f 97)
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_if (r98 E) (n52 E) (n54 E) Iff.rfl
def P99 (f : ℕ → ℝ) : Prop := ¬P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_not (r99 E) (n52 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 101) ∧ P99 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n54 E) (b99 E)
def P103 (f : ℕ → ℝ) : Prop := P95 f ∧ P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and (r103 E) ((gt_zero (n54 E) rfl).trans (says_pos (b95 E))) (b102 E) (n54 E)
def P106 (f : ℕ → ℝ) : Prop := (f 54 < f 105)
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_if (r106 E) (n52 E) (n54 E) Iff.rfl
def P107 (f : ℕ → ℝ) : Prop := ¬P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_not (r107 E) (n52 E) (b106 E)
def P110 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 109) ∧ P107 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_and_not (r110 E) Iff.rfl (n54 E) (b107 E)
def P111 (f : ℕ → ℝ) : Prop := P103 f ∧ P110 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and (r111 E) ((gt_zero (n54 E) rfl).trans (says_pos (b103 E))) (b110 E) (n54 E)
def P113 (f : ℕ → ℝ) : Prop := (f 54 < f 112)
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_if (r113 E) (n52 E) (n54 E) Iff.rfl
def P114 (f : ℕ → ℝ) : Prop := ¬P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_not (r114 E) (n52 E) (b113 E)
def P117 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 116) ∧ P114 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_and_not (r117 E) Iff.rfl (n54 E) (b114 E)
def P118 (f : ℕ → ℝ) : Prop := P111 f ∧ P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and (r118 E) ((gt_zero (n54 E) rfl).trans (says_pos (b111 E))) (b117 E) (n54 E)
def P120 (f : ℕ → ℝ) : Prop := (f 54 < f 119)
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_if (r120 E) (n52 E) (n54 E) Iff.rfl
def P121 (f : ℕ → ℝ) : Prop := ¬P120 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_not (r121 E) (n52 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 123) ∧ P121 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and_not (r124 E) Iff.rfl (n54 E) (b121 E)
def P125 (f : ℕ → ℝ) : Prop := P118 f ∧ P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and (r125 E) ((gt_zero (n54 E) rfl).trans (says_pos (b118 E))) (b124 E) (n54 E)
def P127 (f : ℕ → ℝ) : Prop := (f 54 < f 126)
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_if (r127 E) (n52 E) (n54 E) Iff.rfl
def P128 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_not (r128 E) (n52 E) (b127 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 129) ∧ P128 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n54 E) (b128 E)
def P131 (f : ℕ → ℝ) : Prop := P125 f ∧ P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and (r131 E) ((gt_zero (n54 E) rfl).trans (says_pos (b125 E))) (b130 E) (n54 E)
def P134 (f : ℕ → ℝ) : Prop := (f 54 < f 133)
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_if (r134 E) (n52 E) (n54 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_not (r135 E) (n52 E) (b134 E)
def P137 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 136) ∧ P135 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and_not (r137 E) Iff.rfl (n54 E) (b135 E)
def P138 (f : ℕ → ℝ) : Prop := P131 f ∧ P137 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and (r138 E) ((gt_zero (n54 E) rfl).trans (says_pos (b131 E))) (b137 E) (n54 E)
def P140 (f : ℕ → ℝ) : Prop := (f 54 < f 139)
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_if (r140 E) (n52 E) (n54 E) Iff.rfl
def P141 (f : ℕ → ℝ) : Prop := ¬P140 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_not (r141 E) (n52 E) (b140 E)
def P144 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 143) ∧ P141 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and_not (r144 E) Iff.rfl (n54 E) (b141 E)
def P145 (f : ℕ → ℝ) : Prop := P138 f ∧ P144 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and (r145 E) ((gt_zero (n54 E) rfl).trans (says_pos (b138 E))) (b144 E) (n54 E)
def P147 (f : ℕ → ℝ) : Prop := (f 54 < f 146)
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_if (r147 E) (n52 E) (n54 E) Iff.rfl
def P148 (f : ℕ → ℝ) : Prop := ¬P147 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_not (r148 E) (n52 E) (b147 E)
def P150 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 149) ∧ P148 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and_not (r150 E) Iff.rfl (n54 E) (b148 E)
def P151 (f : ℕ → ℝ) : Prop := P145 f ∧ P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_and (r151 E) ((gt_zero (n54 E) rfl).trans (says_pos (b145 E))) (b150 E) (n54 E)
def P154 (f : ℕ → ℝ) : Prop := (f 54 < f 153)
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_if (r154 E) (n52 E) (n54 E) Iff.rfl
def P155 (f : ℕ → ℝ) : Prop := ¬P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_not (r155 E) (n52 E) (b154 E)
def P158 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 157) ∧ P155 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and_not (r158 E) Iff.rfl (n54 E) (b155 E)
def P159 (f : ℕ → ℝ) : Prop := P151 f ∧ P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_and (r159 E) ((gt_zero (n54 E) rfl).trans (says_pos (b151 E))) (b158 E) (n54 E)
def P161 (f : ℕ → ℝ) : Prop := (f 54 < f 160)
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_if (r161 E) (n52 E) (n54 E) Iff.rfl
def P162 (f : ℕ → ℝ) : Prop := ¬P161 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_not (r162 E) (n52 E) (b161 E)
def P164 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 163) ∧ P162 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and_not (r164 E) Iff.rfl (n54 E) (b162 E)
def P165 (f : ℕ → ℝ) : Prop := P159 f ∧ P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_and (r165 E) ((gt_zero (n54 E) rfl).trans (says_pos (b159 E))) (b164 E) (n54 E)
def P168 (f : ℕ → ℝ) : Prop := (f 54 < f 167)
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_if (r168 E) (n52 E) (n54 E) Iff.rfl
def P169 (f : ℕ → ℝ) : Prop := ¬P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_not (r169 E) (n52 E) (b168 E)
def P172 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 171) ∧ P169 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_and_not (r172 E) Iff.rfl (n54 E) (b169 E)
def P173 (f : ℕ → ℝ) : Prop := P165 f ∧ P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_and (r173 E) ((gt_zero (n54 E) rfl).trans (says_pos (b165 E))) (b172 E) (n54 E)
def P175 (f : ℕ → ℝ) : Prop := (f 54 < f 174)
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_if (r175 E) (n52 E) (n54 E) Iff.rfl
def P176 (f : ℕ → ℝ) : Prop := ¬P175 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_not (r176 E) (n52 E) (b175 E)
def P178 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 177) ∧ P176 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_and_not (r178 E) Iff.rfl (n54 E) (b176 E)
def P179 (f : ℕ → ℝ) : Prop := P173 f ∧ P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_and (r179 E) ((gt_zero (n54 E) rfl).trans (says_pos (b173 E))) (b178 E) (n54 E)
def P183 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 182) ∧ P179 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_and_not (r183 E) Iff.rfl (n54 E) (b179 E)
def P192 (f : ℕ → ℝ) : Prop := (f 54 < f 191)
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_if (r192 E) (n52 E) (n54 E) Iff.rfl
def P193 (f : ℕ → ℝ) : Prop := ¬P192 f
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_not (r193 E) (n52 E) (b192 E)
def P194 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 188) ∧ P193 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_and_not (r194 E) Iff.rfl (n54 E) (b193 E)
def P195 (f : ℕ → ℝ) : Prop := P183 f ∧ P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and (r195 E) ((gt_zero (n54 E) rfl).trans (says_pos (b183 E))) (b194 E) (n54 E)
def P201 (f : ℕ → ℝ) : Prop := (f 54 < f 200)
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_if (r201 E) (n52 E) (n54 E) Iff.rfl
def P202 (f : ℕ → ℝ) : Prop := ¬P201 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_not (r202 E) (n52 E) (b201 E)
def P203 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 198) ∧ P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_and_not (r203 E) Iff.rfl (n54 E) (b202 E)
def P204 (f : ℕ → ℝ) : Prop := P195 f ∧ P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and (r204 E) ((gt_zero (n54 E) rfl).trans (says_pos (b195 E))) (b203 E) (n54 E)
def P207 (f : ℕ → ℝ) : Prop := (f 54 < f 206)
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_if (r207 E) (n52 E) (n54 E) Iff.rfl
def P208 (f : ℕ → ℝ) : Prop := ¬P207 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_not (r208 E) (n52 E) (b207 E)
def P209 (f : ℕ → ℝ) : Prop := P204 f ∧ P208 f
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_and (r209 E) ((gt_zero (n54 E) rfl).trans (says_pos (b204 E))) (b208 E) (n54 E)
def P212 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 211) ∧ P209 f
theorem b212 (E : Eqs s u f) : Says (f 212) (P212 f) := says_and_not (r212 E) Iff.rfl (n54 E) (b209 E)
def P252 (f : ℕ → ℝ) : Prop := (f 54 < f 251)
theorem b252 (E : Eqs s u f) : Says (f 252) (P252 f) := says_if (r252 E) (n52 E) (n54 E) Iff.rfl
def P254 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 253) ∧ P252 f
theorem b254 (E : Eqs s u f) : Says (f 254) (P254 f) := says_and_not (r254 E) Iff.rfl (n54 E) (b252 E)
def P255 (f : ℕ → ℝ) : Prop := ¬(f 54 < f 7) ∧ P254 f
theorem b255 (E : Eqs s u f) : Says (f 255) (P255 f) := says_and_not (r255 E) Iff.rfl (n54 E) (b254 E)
def P256 (f : ℕ → ℝ) : Prop := P255 f ∧ P212 f
theorem b256 (E : Eqs s u f) : Says (f 256) (P256 f) := says_and (r256 E) ((gt_zero (n54 E) rfl).trans (says_pos (b255 E))) (b212 E) (n54 E)
def P274 (f : ℕ → ℝ) : Prop := ¬P256 f
theorem b274 (E : Eqs s u f) : Says (f 274) (P274 f) := says_unless (r274 E) (n54 E) (n52 E) ((gt_zero (n54 E) rfl).trans (says_pos (b256 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 54 < f 55) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((neg_of (r55 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 54 < f 59) ↔ ((s 0) ≤ (2/5:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r59 E) (l0 E) (n58 E))))
theorem g2 (E : Eqs s u f) : ¬(f 54 < f 61) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((neg_of (r61 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 54 < f 64) ↔ ((s 1) ≤ (1:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r64 E) (l1 E) (n52 E))))
theorem g4 (E : Eqs s u f) : ¬(f 54 < f 67) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((neg_of (r67 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 54 < f 71) ↔ ((s 2) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r71 E) (l2 E) (n70 E))))
theorem g6 (E : Eqs s u f) : ¬(f 54 < f 74) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((neg_of (r74 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 54 < f 77) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r77 E) (l3 E) (n52 E))))
theorem g8 (E : Eqs s u f) : ¬(f 54 < f 81) ↔ ((1/20:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r81 E) (n80 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 54 < f 85) ↔ ((u 0) ≤ (5:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r85 E) (l8 E) (n84 E))))
theorem g10 (E : Eqs s u f) : ¬(f 54 < f 89) ↔ ((1/100:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r89 E) (n88 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 54 < f 93) ↔ ((u 1) ≤ (3/20:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r93 E) (l9 E) (n92 E))))
theorem g12 (E : Eqs s u f) : ¬(f 54 < f 97) ↔ ((400:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r97 E) (n96 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 54 < f 101) ↔ ((u 2) ≤ (1800:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r101 E) (l10 E) (n100 E))))
theorem g14 (E : Eqs s u f) : ¬(f 54 < f 105) ↔ ((10:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r105 E) (n104 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 54 < f 109) ↔ ((u 3) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r109 E) (l11 E) (n108 E))))
theorem g16 (E : Eqs s u f) : ¬(f 54 < f 112) ↔ ((1/2:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r112 E) (n53 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 54 < f 116) ↔ ((u 4) ≤ (15:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r116 E) (l12 E) (n115 E))))
theorem g18 (E : Eqs s u f) : ¬(f 54 < f 119) ↔ ((1/2:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r119 E) (n53 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 54 < f 123) ↔ ((u 5) ≤ (20:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r123 E) (l13 E) (n122 E))))
theorem g20 (E : Eqs s u f) : ¬(f 54 < f 126) ↔ ((1/2:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r126 E) (n53 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 54 < f 129) ↔ ((u 6) ≤ (20:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r129 E) (l14 E) (n122 E))))
theorem g22 (E : Eqs s u f) : ¬(f 54 < f 133) ↔ ((1/10:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r133 E) (n132 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 54 < f 136) ↔ ((u 7) ≤ (1:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r136 E) (l15 E) (n52 E))))
theorem g24 (E : Eqs s u f) : ¬(f 54 < f 139) ↔ ((1/2:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r139 E) (n53 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 54 < f 143) ↔ ((u 8) ≤ (200:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r143 E) (l16 E) (n142 E))))
theorem g26 (E : Eqs s u f) : ¬(f 54 < f 146) ↔ ((1/20:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r146 E) (n80 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 54 < f 149) ↔ ((u 9) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r149 E) (l17 E) (n70 E))))
theorem g28 (E : Eqs s u f) : ¬(f 54 < f 153) ↔ ((1/100000:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r153 E) (n152 E) (l18 E))))
theorem g29 (E : Eqs s u f) : ¬(f 54 < f 157) ↔ ((u 10) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r157 E) (l18 E) (n156 E))))
theorem g30 (E : Eqs s u f) : ¬(f 54 < f 160) ↔ ((0:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((neg_of (r160 E) (l19 E)).trans (e0 (u 11)))))
theorem g31 (E : Eqs s u f) : ¬(f 54 < f 163) ↔ ((u 11) ≤ (200:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r163 E) (l19 E) (n142 E))))
theorem g32 (E : Eqs s u f) : ¬(f 54 < f 167) ↔ ((1/500:ℝ) ≤ (u 12)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r167 E) (n166 E) (l20 E))))
theorem g33 (E : Eqs s u f) : ¬(f 54 < f 171) ↔ ((u 12) ≤ (3/50:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r171 E) (l20 E) (n170 E))))
theorem g34 (E : Eqs s u f) : ¬(f 54 < f 174) ↔ ((0:ℝ) ≤ (u 13)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((neg_of (r174 E) (l21 E)).trans (e0 (u 13)))))
theorem g35 (E : Eqs s u f) : ¬(f 54 < f 177) ↔ ((u 13) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r177 E) (l21 E) (n108 E))))
theorem g36 (E : Eqs s u f) : ¬(f 54 < f 253) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((neg_of (r253 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g37 (E : Eqs s u f) : ¬(f 54 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem e2 (x0 x1 x2 x3 x4 : ℝ) : (x0 * (x1 * (x2 * (x3 * x4)))) = ((((x4 * x3) * x2) * x1) * x0) := by field_identity
theorem t38 (E : Eqs s u f) : f 38 = (c1 s u) := ((mul_of (r38 E) (l1 E) (mul_of (r37 E) (l20 E) (mul_of (r36 E) (l9 E) (mul_of (r35 E) (l10 E) (l15 E))))).trans (e2 (s 1) (u 12) (u 1) (u 2) (u 7)))
noncomputable def p39 (s u : ℕ → ℝ) : ℝ := ((u 8) + (c1 s u))
theorem t39 (E : Eqs s u f) : f 39 = (p39 s u) := (add_of (r39 E) (l16 E) (t38 E))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((u 10) * (p39 s u))
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (mul_of (r43 E) (l18 E) (t39 E))
theorem e3 (x0 x1 : ℝ) : (x0 + x1) = (x1 + x0) := by field_identity
theorem t42 (E : Eqs s u f) : f 42 = (c2 s u) := ((add_of (r42 E) (l2 E) (l8 E)).trans (e3 (s 2) (u 0)))
theorem e4 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * (x1 + x2)) - ((x3 + x4) * (2:ℝ))) = ((x0 * (x1 + x2)) - ((2:ℝ) * (x3 + x4))) := by field_identity
theorem g38 (E : Eqs s u f) : ¬(f 54 < f 182) ↔ (((u 10) * ((u 8) + (c1 s u))) ≤ ((2:ℝ) * ((u 0) + (s 2)))) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((sub_of (r182 E) (t43 E) (mul_of (r181 E) (t42 E) (n180 E))).trans (e4 (u 10) (u 8) (c1 s u) (u 0) (s 2)))))
theorem e5 (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : (x0 * (((x1 * ((x2 * (196133/20000:ℝ)) * (x3 * x3))) + (x4 * (x5 * x3))) + (x6 * (x3 * x7)))) = (x0 * (((((x2 * (196133/20000:ℝ)) * (x3 ^ 2)) * x1) + ((x5 * x3) * x4)) + ((x7 * x3) * x6))) := by field_identity
theorem t33 (E : Eqs s u f) : f 33 = (c0 s u) := ((mul_of (r33 E) (l9 E) (add_of (r32 E) (add_of (r29 E) (mul_of (r26 E) (l12 E) (mul_of (r25 E) (mul_of (r23 E) (l10 E) (n22 E)) (mul_of (r24 E) (l20 E) (l20 E)))) (mul_of (r28 E) (l13 E) (mul_of (r27 E) (l11 E) (l20 E)))) (mul_of (r31 E) (l14 E) (mul_of (r30 E) (l20 E) (l21 E))))).trans (e5 (u 1) (u 4) (u 2) (u 12) (u 5) (u 3) (u 6) (u 13)))
theorem e6 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : (((x0 - x1) - (x2 * (x3 + x4))) * ((x5 + (x6 * (x3 + x4)))⁻¹)) = (((x0 - x1) - ((x3 + x4) * x2)) / (x5 + (x6 * (x3 + x4)))) := by field_identity
theorem t46 (E : Eqs s u f) : f 46 = (c3 s u) := ((mul_of (r46 E) (sub_of (r41 E) (sub_of (r34 E) (l19 E) (t33 E)) (mul_of (r40 E) (l1 E) (t39 E))) (rcp_of (r45 E) (add_of (r44 E) (t42 E) (t43 E)))).trans (e6 (u 11) (c0 s u) (s 1) (u 8) (c1 s u) (c2 s u) (u 10)))
theorem e7 (x0 x1 : ℝ) : ((x0 * (x1 * (-4:ℝ))) - (1:ℝ)) = ((((-(4:ℝ)) * x1) * x0) - (1:ℝ)) := by field_identity
theorem g39 (E : Eqs s u f) : ¬(f 54 < f 188) ↔ ((((-(4:ℝ)) * (u 10)) * (c3 s u)) ≤ (1:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((sub_of (r188 E) (mul_of (r187 E) (t46 E) (mul_of (r186 E) (l18 E) (n185 E))) (n52 E)).trans (e7 (c3 s u) (u 10)))))
theorem e8 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - x2) = (((-x1) * x0) - x2) := by field_identity
theorem g40 (E : Eqs s u f) : ¬(f 54 < f 191) ↔ (((-(u 10)) * (c3 s u)) ≤ (s 1)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((sub_of (r191 E) (mul_of (r190 E) (t46 E) (neg_of (r189 E) (l18 E))) (l1 E)).trans (e8 (c3 s u) (u 10) (s 1)))))
theorem e9 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (1:ℝ)) = ((((4:ℝ) * x1) * x0) - (1:ℝ)) := by field_identity
theorem g41 (E : Eqs s u f) : ¬(f 54 < f 198) ↔ ((((4:ℝ) * (u 10)) * (c3 s u)) ≤ (1:ℝ)) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff ((sub_of (r198 E) (mul_of (r197 E) (t46 E) (mul_of (r196 E) (l18 E) (n184 E))) (n52 E)).trans (e9 (c3 s u) (u 10)))))
noncomputable def p47 (s u : ℕ → ℝ) : ℝ := ((u 10) * (c3 s u))
theorem t47 (E : Eqs s u f) : f 47 = (p47 s u) := (mul_of (r47 E) (l18 E) (t46 E))
theorem g42 (E : Eqs s u f) : ¬(f 54 < f 200) ↔ (((u 10) * (c3 s u)) ≤ ((1:ℝ) - (s 1))) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r200 E) (t47 E) (sub_of (r199 E) (n52 E) (l1 E)))))
theorem t48 (E : Eqs s u f) : f 48 = (c4 s u) := (add_of (r48 E) (l1 E) (t47 E))
noncomputable def p49 (s u : ℕ → ℝ) : ℝ := ((u 10) * (c4 s u))
theorem t49 (E : Eqs s u f) : f 49 = (p49 s u) := (mul_of (r49 E) (l18 E) (t48 E))
theorem g43 (E : Eqs s u f) : ¬(f 54 < f 206) ↔ (((u 10) * (c5 s u)) ≤ ((2/5:ℝ) - (s 0))) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r206 E) (t49 E) (sub_of (r205 E) (n58 E) (l0 E)))))
noncomputable def p51 (s u : ℕ → ℝ) : ℝ := ((u 10) * (c1 s u))
theorem t51 (E : Eqs s u f) : f 51 = (p51 s u) := (mul_of (r51 E) (l18 E) (t38 E))
theorem g44 (E : Eqs s u f) : ¬(f 54 < f 211) ↔ (((u 10) * (c1 s u)) ≤ ((3/2:ℝ) - (s 2))) := ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r211 E) (t51 E) (sub_of (r210 E) (n70 E) (l2 E)))))
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (2/5:ℝ) := abs_le_of (r213 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (1:ℝ) := abs_le_of (r214 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (7/5:ℝ) := add_bound (r215 E) (m213 E h) (m214 E h) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (3/2:ℝ) := abs_le_of (r216 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (29/10:ℝ) := add_bound (r217 E) (m215 E h) (m216 E h) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (1:ℝ) := abs_le_of (r218 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (39/10:ℝ) := add_bound (r219 E) (m217 E h) (m218 E h) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (0:ℝ) := abs_le_of (r220 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (39/10:ℝ) := add_bound (r221 E) (m219 E h) (m220 E h) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (5:ℝ) := abs_le_of (r222 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (89/10:ℝ) := add_bound (r223 E) (m221 E h) (m222 E h) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (3/20:ℝ) := abs_le_of (r224 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (181/20:ℝ) := add_bound (r225 E) (m223 E h) (m224 E h) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (1800:ℝ) := abs_le_of (r226 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (36181/20:ℝ) := add_bound (r227 E) (m225 E h) (m226 E h) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (2000:ℝ) := abs_le_of (r228 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (76181/20:ℝ) := add_bound (r229 E) (m227 E h) (m228 E h) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (15:ℝ) := abs_le_of (r230 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (76481/20:ℝ) := add_bound (r231 E) (m229 E h) (m230 E h) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (20:ℝ) := abs_le_of (r232 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (76881/20:ℝ) := add_bound (r233 E) (m231 E h) (m232 E h) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (20:ℝ) := abs_le_of (r234 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (77281/20:ℝ) := add_bound (r235 E) (m233 E h) (m234 E h) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (1:ℝ) := abs_le_of (r236 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (77301/20:ℝ) := add_bound (r237 E) (m235 E h) (m236 E h) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (200:ℝ) := abs_le_of (r238 E) (l16 E) h.1.2.2.2.1.1 h.1.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (81301/20:ℝ) := add_bound (r239 E) (m237 E h) (m238 E h) (by norm_num)
theorem m240 (E : Eqs s u f) (h : Valid s u) : f 240 ≤ (3/2:ℝ) := abs_le_of (r240 E) (l17 E) h.1.2.2.2.1.2.2.1 h.1.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m241 (E : Eqs s u f) (h : Valid s u) : f 241 ≤ (81331/20:ℝ) := add_bound (r241 E) (m239 E h) (m240 E h) (by norm_num)
theorem m242 (E : Eqs s u f) (h : Valid s u) : f 242 ≤ (1/50:ℝ) := abs_le_of (r242 E) (l18 E) h.1.2.2.2.1.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m243 (E : Eqs s u f) (h : Valid s u) : f 243 ≤ (406657/100:ℝ) := add_bound (r243 E) (m241 E h) (m242 E h) (by norm_num)
theorem m244 (E : Eqs s u f) (h : Valid s u) : f 244 ≤ (200:ℝ) := abs_le_of (r244 E) (l19 E) h.1.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m245 (E : Eqs s u f) (h : Valid s u) : f 245 ≤ (426657/100:ℝ) := add_bound (r245 E) (m243 E h) (m244 E h) (by norm_num)
theorem m246 (E : Eqs s u f) (h : Valid s u) : f 246 ≤ (3/50:ℝ) := abs_le_of (r246 E) (l20 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m247 (E : Eqs s u f) (h : Valid s u) : f 247 ≤ (426663/100:ℝ) := add_bound (r247 E) (m245 E h) (m246 E h) (by norm_num)
theorem m248 (E : Eqs s u f) (h : Valid s u) : f 248 ≤ (2000:ℝ) := abs_le_of (r248 E) (l21 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m249 (E : Eqs s u f) (h : Valid s u) : f 249 ≤ (626663/100:ℝ) := add_bound (r249 E) (m247 E h) (m248 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P256 f) : Valid s u := by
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
  have q52 := q49.1
  have q53 := q49.2
  have q54 := q47.1
  have q55 := q47.2
  have q56 := q45.1
  have q57 := q45.2
  have q58 := q43.1
  have q59 := q43.2
  have q60 := q41.1
  have q61 := q41.2
  have q62 := q39.1
  have q63 := q39.2
  have q64 := q37.1
  have q65 := q37.2
  have q66 := q35.1
  have q67 := q35.2
  have q68 := q33.1
  have q69 := q33.2
  have q70 := q31.1
  have q71 := q31.2
  have q72 := q29.1
  have q73 := q29.2
  have q74 := q27.1
  have q75 := q27.2
  have q76 := q25.1
  have q77 := q25.2
  have q78 := q23.1
  have q79 := q23.2
  have q80 := q21.1
  have q81 := q21.2
  have q82 := q19.1
  have q83 := q19.2
  have q84 := q17.1
  have q85 := q17.2
  have q86 := q13.1
  have q87 := q13.2
  have q88 := q11.1
  have q89 := q11.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q51) (And.intro ((g1 E).1 q50) (And.intro ((g2 E).1 q53) (And.intro ((g3 E).1 q52) (And.intro ((g4 E).1 q55) (And.intro ((g5 E).1 q54) (And.intro ((g6 E).1 q57) ((g7 E).1 q56)))))))) (And.intro (And.intro ((g8 E).1 q59) (And.intro ((g9 E).1 q58) (And.intro ((g10 E).1 q61) (And.intro ((g11 E).1 q60) (And.intro ((g12 E).1 q63) (And.intro ((g13 E).1 q62) (And.intro ((g14 E).1 q65) ((g15 E).1 q64)))))))) (And.intro (And.intro ((g16 E).1 q67) (And.intro ((g17 E).1 q66) (And.intro ((g18 E).1 q69) (And.intro ((g19 E).1 q68) (And.intro ((g20 E).1 q71) (And.intro ((g21 E).1 q70) (And.intro ((g22 E).1 q73) ((g23 E).1 q72)))))))) (And.intro (And.intro ((g24 E).1 q75) (And.intro ((g25 E).1 q74) (And.intro ((g26 E).1 q77) (And.intro ((g27 E).1 q76) (And.intro ((g28 E).1 q79) (And.intro ((g29 E).1 q78) (And.intro ((g30 E).1 q81) ((g31 E).1 q80)))))))) (And.intro ((g32 E).1 q83) (And.intro ((g33 E).1 q82) (And.intro ((g34 E).1 q85) ((g35 E).1 q84)))))))) (And.intro (And.intro ((g36 E).1 q4) (And.intro ((g37 E).1 q2) (And.intro ((g38 E).1 q14) (And.intro ((g39 E).1 q86) (And.intro ((g40 E).1 q87) (And.intro ((g41 E).1 q88) (And.intro ((g42 E).1 q89) ((g43 E).1 q9)))))))) ((g44 E).1 q6)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P256 f := by
  have v60 : P60 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v65 : P65 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v66 : P66 f := And.intro v60 v65
  have v72 : P72 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v73 : P73 f := And.intro v66 v72
  have v78 : P78 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v79 : P79 f := And.intro v73 v78
  have v86 : P86 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v87 : P87 f := And.intro v79 v86
  have v94 : P94 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v95 : P95 f := And.intro v87 v94
  have v102 : P102 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v103 : P103 f := And.intro v95 v102
  have v110 : P110 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v111 : P111 f := And.intro v103 v110
  have v117 : P117 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v118 : P118 f := And.intro v111 v117
  have v124 : P124 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v125 : P125 f := And.intro v118 v124
  have v130 : P130 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v131 : P131 f := And.intro v125 v130
  have v137 : P137 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v138 : P138 f := And.intro v131 v137
  have v144 : P144 f := And.intro ((g25 E).2 h.1.2.2.2.1.2.1) ((g24 E).2 h.1.2.2.2.1.1)
  have v145 : P145 f := And.intro v138 v144
  have v150 : P150 f := And.intro ((g27 E).2 h.1.2.2.2.1.2.2.2.1) ((g26 E).2 h.1.2.2.2.1.2.2.1)
  have v151 : P151 f := And.intro v145 v150
  have v158 : P158 f := And.intro ((g29 E).2 h.1.2.2.2.1.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.1.2.2.2.2.1)
  have v159 : P159 f := And.intro v151 v158
  have v164 : P164 f := And.intro ((g31 E).2 h.1.2.2.2.1.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.1.2.2.2.2.2.2.1)
  have v165 : P165 f := And.intro v159 v164
  have v172 : P172 f := And.intro ((g33 E).2 h.1.2.2.2.2.2.1) ((g32 E).2 h.1.2.2.2.2.1)
  have v173 : P173 f := And.intro v165 v172
  have v178 : P178 f := And.intro ((g35 E).2 h.1.2.2.2.2.2.2.2) ((g34 E).2 h.1.2.2.2.2.2.2.1)
  have v179 : P179 f := And.intro v173 v178
  have v183 : P183 f := And.intro ((g38 E).2 h.2.1.2.2.1) v179
  have v194 : P194 f := And.intro ((g39 E).2 h.2.1.2.2.2.1) ((g40 E).2 h.2.1.2.2.2.2.1)
  have v195 : P195 f := And.intro v183 v194
  have v203 : P203 f := And.intro ((g41 E).2 h.2.1.2.2.2.2.2.1) ((g42 E).2 h.2.1.2.2.2.2.2.2.1)
  have v204 : P204 f := And.intro v195 v203
  have v209 : P209 f := And.intro v204 ((g43 E).2 h.2.1.2.2.2.2.2.2.2)
  have v212 : P212 f := And.intro ((g44 E).2 h.2.2) v209
  have v254 : P254 f := And.intro ((g36 E).2 h.2.1.1) ((gt_zero (n54 E) rfl).2 (fits (r251 E) (n250 E) (m249 E h) (by norm_num)))
  have v255 : P255 f := And.intro ((g37 E).2 h.2.1.2.1) v254
  have v256 : P256 f := And.intro v255 v212
  exact v256
theorem valid (E : Eqs s u f) : f 54 < f 256 ↔ Valid s u :=
  ((gt_zero (n54 E) rfl).trans (says_pos (b256 E))).trans ⟨back E, forth E⟩
theorem t50 (E : Eqs s u f) : f 50 = (c6 s u) := (add_of (r50 E) (l0 E) (t49 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 257 = (c6 s u) := (pick_yes (r257 E) (valid E) h).trans (t50 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 257 = (s 0) := (pick_no (r257 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 258 = (c7 s u) := (pick_yes (r258 E) (valid E) h).trans (t48 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 258 = (s 1) := (pick_no (r258 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t259 (E : Eqs s u f) : f 259 = (c8 s u) := (add_of (r259 E) (l2 E) (t51 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 260 = (c8 s u) := (pick_yes (r260 E) (valid E) h).trans (t259 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 260 = (s 2) := (pick_no (r260 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t262 (E : Eqs s u f) : f 262 = (c12 s u) := (unless_of (r262 E) ((not_congr (gt_zero (n54 E) rfl)).trans (le_iff (sub_of (r261 E) (l17 E) (t259 E)))) (l3 E) (n52 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 263 = (c12 s u) := (pick_yes (r263 E) (valid E) h).trans (t262 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 263 = (s 3) := (pick_no (r263 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 264 = (c9 s u) := (pick_yes (r264 E) (valid E) h).trans (t33 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 264 = (s 4) := (pick_no (r264 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t266 (E : Eqs s u f) : f 266 = (c10 s u) := (add_of (r266 E) (t33 E) (mul_of (r265 E) (l16 E) (t48 E)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 267 = (c10 s u) := (pick_yes (r267 E) (valid E) h).trans (t266 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 267 = (s 5) := (pick_no (r267 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e10 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 + (x2 * x0))) + ((x3 * (1/2:ℝ)) * (x0 * x0))) = (((x1 + (x2 * x0)) * x0) + (((1/2:ℝ) * x3) * (x0 ^ 2))) := by field_identity
theorem t272 (E : Eqs s u f) : f 272 = (c11 s u) := ((add_of (r272 E) (mul_of (r268 E) (t48 E) (t266 E)) (mul_of (r271 E) (mul_of (r269 E) (t38 E) (n53 E)) (mul_of (r270 E) (t48 E) (t48 E)))).trans (e10 (c4 s u) (c0 s u) (u 8) (c1 s u)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 273 = (c11 s u) := (pick_yes (r273 E) (valid E) h).trans (t272 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 273 = (s 6) := (pick_no (r273 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 274 = (0:ℝ) := (pick_yes (r274 E) (valid E) h).trans (n54 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 274 = (1:ℝ) := (pick_no (r274 E) (valid E) h).trans (n52 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 31022954599694013113710411497164941923331634150753811003708243625015449434064311812096 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 14880672972065978906273954425436500414039432269350800165838773036036191115351687168 k = true → prog.defR s u k := closed_sound (C := 14880672972065978906273954425436500414039432269350800165838773036036191115351687168) (K := []) (N := [44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r44 (eqs s u)) (t42 (eqs s u)) (t43 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1) (le_trans (le_refl (0:ℝ)) h.1.1.2.2.2.2.1))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1.2.2.2.2.1) (show (0:ℝ) < (p39 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.1.1) (show (0:ℝ) ≤ (c1 s u) from (mul_nonneg (le_of_lt (mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (400:ℝ)) h.1.2.1.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.2.2.2.1))) (le_trans (le_refl (0:ℝ)) h.1.1.2.2.1)))))))))) trivial) trivial
theorem d195 (s u : ℕ → ℝ) : prog.defR s u 195 := (defR_ite (k := 173) (c := .gt) (a := 183) (b := 54) (x := 194) (y := 54) wf (by decide +kernel) (by decide +kernel) (dU s u 183 (by decide +kernel) (by decide +kernel)) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 50167774025785737667218848280792521434943066562538021847040) (K := []) (N := [44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r44 (eqs s u)) (t42 (eqs s u)) (t43 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.2.2)) (show (0:ℝ) < (p39 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c1 s u) from (mul_nonneg (le_of_lt (mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (400:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.2.2)))) (le_trans (le_refl (0:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b183 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))))))) trivial) trivial 194 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 54 (by decide +kernel) (by decide +kernel))))
theorem d204 (s u : ℕ → ℝ) : prog.defR s u 204 := (defR_ite (k := 182) (c := .gt) (a := 195) (b := 54) (x := 203) (y := 54) wf (by decide +kernel) (by decide +kernel) (d195 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 25610599600306311370671754580239713382644548136038688859619328) (K := []) (N := [44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r44 (eqs s u)) (t42 (eqs s u)) (t43 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.2.2)) (show (0:ℝ) < (p39 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c1 s u) from (mul_nonneg (le_of_lt (mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (400:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.2.2)))) (le_trans (le_refl (0:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))))))) trivial) trivial 203 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 54 (by decide +kernel) (by decide +kernel))))
theorem d209 (s u : ℕ → ℝ) : prog.defR s u 209 := (defR_ite (k := 187) (c := .gt) (a := 204) (b := 54) (x := 208) (y := 54) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 771330261244315332260141804323758049210657437327614835135873024) (K := []) (N := [44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r44 (eqs s u)) (t42 (eqs s u)) (t43 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2)) (show (0:ℝ) < (p39 s u) from (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c1 s u) from (mul_nonneg (le_of_lt (mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (400:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g32 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.2.2)))) (le_trans (le_refl (0:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n54 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))))))) trivial) trivial 208 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 54 (by decide +kernel) (by decide +kernel))))
theorem d212 (s u : ℕ → ℝ) : prog.defR s u 212 := (defR_ite (k := 190) (c := .gt) (a := 211) (b := 54) (x := 54) (y := 209) wf (by decide +kernel) (by decide +kernel) (dU s u 211 (by decide +kernel) (by decide +kernel)) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 54 (by decide +kernel) (by decide +kernel))) (fun t0 => (d209 s u)))
theorem d256 (s u : ℕ → ℝ) : prog.defR s u 256 := (defR_ite (k := 234) (c := .gt) (a := 255) (b := 54) (x := 212) (y := 54) wf (by decide +kernel) (by decide +kernel) (dU s u 255 (by decide +kernel) (by decide +kernel)) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t0 => (d212 s u)) (fun t0 => (dU s u 54 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 50 := dV h 50 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 235) (c := .gt) (a := 256) (b := 54) (x := 50) (y := 0) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 48 := dV h 48 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 236) (c := .gt) (a := 256) (b := 54) (x := 48) (y := 1) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 259 := (dU s u 259 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 238) (c := .gt) (a := 256) (b := 54) (x := 259) (y := 2) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 262 := (dU s u 262 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 241) (c := .gt) (a := 256) (b := 54) (x := 262) (y := 3) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 33 := dV h 33 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 242) (c := .gt) (a := 256) (b := 54) (x := 33) (y := 4) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 266 := dV h 266 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 245) (c := .gt) (a := 256) (b := 54) (x := 266) (y := 5) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 272 := dV h 272 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 251) (c := .gt) (a := 256) (b := 54) (x := 272) (y := 6) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 54 := (dU s u 54 (by decide +kernel) (by decide +kernel))
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 252) (c := .gt) (a := 256) (b := 54) (x := 54) (y := 52) wf (by decide +kernel) (by decide +kernel) (d256 s u) (dU s u 54 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 52 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 14 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 14 7 Valid next := judged

#print axioms verdict
