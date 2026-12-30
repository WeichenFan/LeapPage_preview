import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract timing_belt_creep_stretch, SHA-256 38743afd51d947dd9fbdf26b1ce386bf7c07d9047ea58d2c6a3823d079c8369f. `s j` are the states, `u k` the inputs:
(s 0) e_span
(s 1) v_pulley
(s 2) e_creep
(s 3) tooth_jump_risk
(s 4) F_belt
(s 5) T_slack
(s 6) P_diss
(s 7) invalid
(u 0) m_pulley
(u 1) k_span
(u 2) eta_cord
(u 3) c_pulley
(u 4) T_pre
(u 5) dt
(u 6) v_drive
(u 7) F_push
-/

/-- M_eff -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) + ((u 5) * (u 3)))
/-- E_eff -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 2) + (((2:ℝ) * (u 5)) * (u 1)))
/-- D_sys -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((((u 2) + (((4:ℝ) * (u 5)) * (u 1))) * (c0 s u)) + ((((2:ℝ) * ((u 5) ^ 2)) * (u 1)) * (c1 s u)))
/-- es_num -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((c0 s u) * (((c1 s u) * ((s 0) + ((u 5) * (u 6)))) + ((((2:ℝ) * (u 5)) * (u 1)) * (s 2)))) - (((u 5) * (c1 s u)) * (((u 0) * (s 1)) - ((u 5) * (u 7)))))
/-- es_next -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((c3 s u) / (c2 s u))
/-- Fb_val -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((2:ℝ) * (u 1)) * (c4 s u))
/-- r_v -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((c5 s u) - (u 7)) - ((u 3) * (s 1))) / (c0 s u))
/-- vp_next -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c6 s u)))
/-- r_cr -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((((2:ℝ) * (u 1)) * ((c4 s u) - (s 2))) / (c1 s u))
/-- ec_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 5) * (c8 s u)))
/-- r_es -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((u 6) - (c7 s u)) - (c8 s u))
/-- Ts_val -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((u 4) - ((u 1) * ((abs (c4 s u)) + (abs (c9 s u)))))
/-- next.e_span -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (c10 s u)))
/-- next.v_pulley -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c6 s u)))
/-- next.e_creep -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 5) * (c8 s u)))
/-- next.F_belt -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.T_slack -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.P_diss -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (((u 3) * ((c7 s u) ^ 2)) + ((((c5 s u) - (((2:ℝ) * (u 1)) * (c9 s u))) ^ 2) / (u 2)))
/-- next.tooth_jump_risk -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (sel ((c16 s u) ≤ (45:ℝ)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-3/200:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/200:ℝ)) ∧ ((-2:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (2:ℝ)) ∧ ((-1/125:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1/125:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/5:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (20:ℝ)) ∧ ((10000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (200000:ℝ)) ∧ ((2000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (500000:ℝ)) ∧ ((1/2:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (150:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((60:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (400:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/50:ℝ)) ∧ ((-2:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (2:ℝ)) ∧ ((-350:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (350:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((5:ℝ) ≤ (c11 s u)) ∧ (((-3/200:ℝ) - (s 0)) ≤ ((u 5) * (c10 s u))) ∧ (((u 5) * (c10 s u)) ≤ ((3/200:ℝ) - (s 0))) ∧ (((-2:ℝ) - (s 1)) ≤ ((u 5) * (c6 s u))) ∧ (((u 5) * (c6 s u)) ≤ ((2:ℝ) - (s 1))) ∧ (((-1/125:ℝ) - (s 2)) ≤ ((u 5) * (c8 s u)))
def Requires1 (s u : ℕ → ℝ) : Prop := (((u 5) * (c8 s u)) ≤ ((1/125:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c12 s u), (c13 s u), (c14 s u), (c18 s u), (c15 s u), (c16 s u), (c17 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 8, [
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 9 16,
    .bin .mul 11 13,
    .bin .add 8 18,
    .bin .mul 13 16,
    .bin .mul 9 20,
    .bin .add 10 21,
    .bin .mul 13 14,
    .bin .add 0 23,
    .bin .mul 22 24,
    .bin .mul 2 21,
    .bin .add 25 26,
    .bin .mul 19 27,
    .bin .mul 13 22,
    .bin .mul 1 8,
    .bin .mul 13 15,
    .bin .sub 30 31,
    .bin .mul 29 32,
    .bin .sub 28 33,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 13 35,
    .bin .mul 9 36,
    .bin .add 10 37,
    .bin .mul 19 38,
    .bin .mul 13 13,
    .bin .mul 16 40,
    .bin .mul 9 41,
    .bin .mul 22 42,
    .bin .add 39 43,
    .una .rcp 44,
    .bin .mul 34 45,
    .bin .mul 17 46,
    .bin .sub 47 15,
    .bin .mul 1 11,
    .bin .sub 48 49,
    .una .rcp 19,
    .bin .mul 50 51,
    .bin .mul 13 52,
    .bin .add 1 53,
    .bin .sub 14 54,
    .bin .sub 46 2,
    .bin .mul 17 56,
    .una .rcp 22,
    .bin .mul 57 58,
    .bin .sub 55 59,
    .bin .mul 13 60,
    .bin .add 0 61,
    .bin .mul 13 59,
    .bin .add 2 63,
    .una .abs 46,
    .una .abs 64,
    .bin .add 65 66,
    .bin .mul 9 67,
    .bin .sub 12 68,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3f8eb851eb851eb8 (3) 200,
    .lit 0xbf8eb851eb851eb8 (-3) 200,
    .bin .sub 72 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 73 74 70 74,
    .bin .sub 70 75,
    .bin .sub 0 71,
    .ite .gt 77 74 74 76,
    .lit 0xc000000000000000 (-2) 1,
    .bin .sub 79 1,
    .ite .gt 80 74 70 74,
    .bin .sub 70 81,
    .bin .sub 1 16,
    .ite .gt 83 74 74 82,
    .ite .gt 78 74 84 74,
    .lit 0x3f80624dd2f1a9fc (1) 125,
    .lit 0xbf80624dd2f1a9fc (-1) 125,
    .bin .sub 87 2,
    .ite .gt 88 74 70 74,
    .bin .sub 70 89,
    .bin .sub 2 86,
    .ite .gt 91 74 74 90,
    .ite .gt 85 74 92 74,
    .una .neg 3,
    .ite .gt 94 74 70 74,
    .bin .sub 70 95,
    .bin .sub 3 70,
    .ite .gt 97 74 74 96,
    .ite .gt 93 74 98 74,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 100 8,
    .ite .gt 101 74 70 74,
    .bin .sub 70 102,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 8 104,
    .ite .gt 105 74 74 103,
    .ite .gt 99 74 106 74,
    .lit 0x40c3880000000000 (10000) 1,
    .bin .sub 108 9,
    .ite .gt 109 74 70 74,
    .bin .sub 70 110,
    .lit 0x41086a0000000000 (200000) 1,
    .bin .sub 9 112,
    .ite .gt 113 74 74 111,
    .ite .gt 107 74 114 74,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 116 10,
    .ite .gt 117 74 70 74,
    .bin .sub 70 118,
    .lit 0x411e848000000000 (500000) 1,
    .bin .sub 10 120,
    .ite .gt 121 74 74 119,
    .ite .gt 115 74 122 74,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 124 11,
    .ite .gt 125 74 70 74,
    .bin .sub 70 126,
    .lit 0x4062c00000000000 (150) 1,
    .bin .sub 11 128,
    .ite .gt 129 74 74 127,
    .ite .gt 123 74 130 74,
    .lit 0x404e000000000000 (60) 1,
    .bin .sub 132 12,
    .ite .gt 133 74 70 74,
    .bin .sub 70 134,
    .lit 0x4079000000000000 (400) 1,
    .bin .sub 12 136,
    .ite .gt 137 74 74 135,
    .ite .gt 131 74 138 74,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 140 13,
    .ite .gt 141 74 70 74,
    .bin .sub 70 142,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 13 144,
    .ite .gt 145 74 74 143,
    .ite .gt 139 74 146 74,
    .bin .sub 79 14,
    .ite .gt 148 74 70 74,
    .bin .sub 70 149,
    .bin .sub 14 16,
    .ite .gt 151 74 74 150,
    .ite .gt 147 74 152 74,
    .lit 0x4075e00000000000 (350) 1,
    .lit 0xc075e00000000000 (-350) 1,
    .bin .sub 155 15,
    .ite .gt 156 74 70 74,
    .bin .sub 70 157,
    .bin .sub 15 154,
    .ite .gt 159 74 74 158,
    .ite .gt 153 74 160 74,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 162 69,
    .ite .gt 163 74 70 74,
    .bin .sub 70 164,
    .ite .gt 161 74 165 74,
    .bin .sub 73 61,
    .ite .gt 167 74 70 74,
    .bin .sub 70 168,
    .ite .gt 166 74 169 74,
    .bin .sub 71 0,
    .bin .sub 61 171,
    .ite .gt 172 74 70 74,
    .bin .sub 70 173,
    .ite .gt 170 74 174 74,
    .bin .sub 80 53,
    .ite .gt 176 74 70 74,
    .bin .sub 70 177,
    .ite .gt 175 74 178 74,
    .bin .sub 16 1,
    .bin .sub 53 180,
    .ite .gt 181 74 70 74,
    .bin .sub 70 182,
    .ite .gt 179 74 183 74,
    .bin .sub 88 63,
    .ite .gt 185 74 70 74,
    .bin .sub 70 186,
    .ite .gt 184 74 187 74,
    .bin .sub 86 2,
    .bin .sub 63 189,
    .ite .gt 190 74 70 74,
    .bin .sub 70 191,
    .ite .gt 188 74 192 74,
    .una .abs 0,
    .una .abs 1,
    .bin .add 194 195,
    .una .abs 2,
    .bin .add 196 197,
    .una .abs 3,
    .bin .add 198 199,
    .una .abs 7,
    .bin .add 200 201,
    .una .abs 8,
    .bin .add 202 203,
    .una .abs 9,
    .bin .add 204 205,
    .una .abs 10,
    .bin .add 206 207,
    .una .abs 11,
    .bin .add 208 209,
    .una .abs 12,
    .bin .add 210 211,
    .una .abs 13,
    .bin .add 212 213,
    .una .abs 14,
    .bin .add 214 215,
    .una .abs 15,
    .bin .add 216 217,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 219 218,
    .ite .gt 220 74 70 74,
    .una .neg 7,
    .ite .gt 222 74 74 221,
    .ite .gt 7 74 74 223,
    .ite .gt 224 74 193 74,
    .ite .gt 225 74 62 0,
    .ite .gt 225 74 54 1,
    .ite .gt 225 74 64 2,
    .lit 0x4046800000000000 (45) 1,
    .bin .sub 69 229,
    .ite .gt 230 74 3 70,
    .ite .gt 225 74 231 3,
    .ite .gt 225 74 47 4,
    .ite .gt 225 74 69 5,
    .bin .mul 54 54,
    .bin .mul 11 235,
    .bin .mul 17 64,
    .bin .sub 47 237,
    .bin .mul 238 238,
    .una .rcp 10,
    .bin .mul 239 240,
    .bin .add 236 241,
    .ite .gt 225 74 242 6,
    .ite .gt 225 74 74 70,
    .lit 0xbf8eb851eb851eb8 (-1080863910568919) 72057594037927936,
    .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936,
    .lit 0xbf80624dd2f1a9fc (-1152921504606847) 144115188075855872,
    .lit 0x3f80624dd2f1a9fc (1152921504606847) 144115188075855872,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744],
  [226, 227, 228, 232, 233, 234, 243, 244], [⟨.ge, 0, 245⟩, ⟨.le, 0, 246⟩, ⟨.ge, 1, 79⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 247⟩, ⟨.le, 2, 248⟩, ⟨.ge, 3, 74⟩, ⟨.le, 3, 70⟩, ⟨.ge, 7, 74⟩, ⟨.le, 7, 74⟩, ⟨.ge, 8, 249⟩, ⟨.le, 8, 104⟩, ⟨.ge, 9, 108⟩, ⟨.le, 9, 112⟩, ⟨.ge, 10, 116⟩, ⟨.le, 10, 120⟩, ⟨.ge, 11, 124⟩, ⟨.le, 11, 128⟩, ⟨.ge, 12, 132⟩, ⟨.le, 12, 136⟩, ⟨.ge, 13, 250⟩, ⟨.le, 13, 251⟩, ⟨.ge, 14, 79⟩, ⟨.le, 14, 16⟩, ⟨.ge, 15, 155⟩, ⟨.le, 15, 154⟩]⟩

def B0 : List Node := [.lit 0x4000000000000000 (2) 1, .bin .mul 9 16, .bin .mul 11 13, .bin .add 8 18, .bin .mul 13 16, .bin .mul 9 20, .bin .add 10 21, .bin .mul 13 14, .bin .add 0 23, .bin .mul 22 24, .bin .mul 2 21, .bin .add 25 26, .bin .mul 19 27, .bin .mul 13 22, .bin .mul 1 8, .bin .mul 13 15, .bin .sub 30 31, .bin .mul 29 32, .bin .sub 28 33, .lit 0x4010000000000000 (4) 1, .bin .mul 13 35, .bin .mul 9 36, .bin .add 10 37, .bin .mul 19 38, .bin .mul 13 13]
def B1 : List Node := [.bin .mul 16 40, .bin .mul 9 41, .bin .mul 22 42, .bin .add 39 43, .una .rcp 44, .bin .mul 34 45, .bin .mul 17 46, .bin .sub 47 15, .bin .mul 1 11, .bin .sub 48 49, .una .rcp 19, .bin .mul 50 51, .bin .mul 13 52, .bin .add 1 53, .bin .sub 14 54, .bin .sub 46 2, .bin .mul 17 56, .una .rcp 22, .bin .mul 57 58, .bin .sub 55 59, .bin .mul 13 60, .bin .add 0 61, .bin .mul 13 59, .bin .add 2 63, .una .abs 46]
def B2 : List Node := [.una .abs 64, .bin .add 65 66, .bin .mul 9 67, .bin .sub 12 68, .lit 0x3ff0000000000000 (1) 1, .lit 0x3f8eb851eb851eb8 (3) 200, .lit 0xbf8eb851eb851eb8 (-3) 200, .bin .sub 72 0, .lit 0x0000000000000000 (0) 1, .ite .gt 73 74 70 74, .bin .sub 70 75, .bin .sub 0 71, .ite .gt 77 74 74 76, .lit 0xc000000000000000 (-2) 1, .bin .sub 79 1, .ite .gt 80 74 70 74, .bin .sub 70 81, .bin .sub 1 16, .ite .gt 83 74 74 82, .ite .gt 78 74 84 74, .lit 0x3f80624dd2f1a9fc (1) 125, .lit 0xbf80624dd2f1a9fc (-1) 125, .bin .sub 87 2, .ite .gt 88 74 70 74, .bin .sub 70 89]
def B3 : List Node := [.bin .sub 2 86, .ite .gt 91 74 74 90, .ite .gt 85 74 92 74, .una .neg 3, .ite .gt 94 74 70 74, .bin .sub 70 95, .bin .sub 3 70, .ite .gt 97 74 74 96, .ite .gt 93 74 98 74, .lit 0x3fc999999999999a (1) 5, .bin .sub 100 8, .ite .gt 101 74 70 74, .bin .sub 70 102, .lit 0x4034000000000000 (20) 1, .bin .sub 8 104, .ite .gt 105 74 74 103, .ite .gt 99 74 106 74, .lit 0x40c3880000000000 (10000) 1, .bin .sub 108 9, .ite .gt 109 74 70 74, .bin .sub 70 110, .lit 0x41086a0000000000 (200000) 1, .bin .sub 9 112, .ite .gt 113 74 74 111, .ite .gt 107 74 114 74]
def B4 : List Node := [.lit 0x409f400000000000 (2000) 1, .bin .sub 116 10, .ite .gt 117 74 70 74, .bin .sub 70 118, .lit 0x411e848000000000 (500000) 1, .bin .sub 10 120, .ite .gt 121 74 74 119, .ite .gt 115 74 122 74, .lit 0x3fe0000000000000 (1) 2, .bin .sub 124 11, .ite .gt 125 74 70 74, .bin .sub 70 126, .lit 0x4062c00000000000 (150) 1, .bin .sub 11 128, .ite .gt 129 74 74 127, .ite .gt 123 74 130 74, .lit 0x404e000000000000 (60) 1, .bin .sub 132 12, .ite .gt 133 74 70 74, .bin .sub 70 134, .lit 0x4079000000000000 (400) 1, .bin .sub 12 136, .ite .gt 137 74 74 135, .ite .gt 131 74 138 74, .lit 0x3ee4f8b588e368f1 (1) 100000]
def B5 : List Node := [.bin .sub 140 13, .ite .gt 141 74 70 74, .bin .sub 70 142, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 13 144, .ite .gt 145 74 74 143, .ite .gt 139 74 146 74, .bin .sub 79 14, .ite .gt 148 74 70 74, .bin .sub 70 149, .bin .sub 14 16, .ite .gt 151 74 74 150, .ite .gt 147 74 152 74, .lit 0x4075e00000000000 (350) 1, .lit 0xc075e00000000000 (-350) 1, .bin .sub 155 15, .ite .gt 156 74 70 74, .bin .sub 70 157, .bin .sub 15 154, .ite .gt 159 74 74 158, .ite .gt 153 74 160 74, .lit 0x4014000000000000 (5) 1, .bin .sub 162 69, .ite .gt 163 74 70 74, .bin .sub 70 164]
def B6 : List Node := [.ite .gt 161 74 165 74, .bin .sub 73 61, .ite .gt 167 74 70 74, .bin .sub 70 168, .ite .gt 166 74 169 74, .bin .sub 71 0, .bin .sub 61 171, .ite .gt 172 74 70 74, .bin .sub 70 173, .ite .gt 170 74 174 74, .bin .sub 80 53, .ite .gt 176 74 70 74, .bin .sub 70 177, .ite .gt 175 74 178 74, .bin .sub 16 1, .bin .sub 53 180, .ite .gt 181 74 70 74, .bin .sub 70 182, .ite .gt 179 74 183 74, .bin .sub 88 63, .ite .gt 185 74 70 74, .bin .sub 70 186, .ite .gt 184 74 187 74, .bin .sub 86 2, .bin .sub 63 189]
def B7 : List Node := [.ite .gt 190 74 70 74, .bin .sub 70 191, .ite .gt 188 74 192 74, .una .abs 0, .una .abs 1, .bin .add 194 195, .una .abs 2, .bin .add 196 197, .una .abs 3, .bin .add 198 199, .una .abs 7, .bin .add 200 201, .una .abs 8, .bin .add 202 203, .una .abs 9, .bin .add 204 205, .una .abs 10, .bin .add 206 207, .una .abs 11, .bin .add 208 209, .una .abs 12, .bin .add 210 211, .una .abs 13, .bin .add 212 213, .una .abs 14]
def B8 : List Node := [.bin .add 214 215, .una .abs 15, .bin .add 216 217, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 219 218, .ite .gt 220 74 70 74, .una .neg 7, .ite .gt 222 74 74 221, .ite .gt 7 74 74 223, .ite .gt 224 74 193 74, .ite .gt 225 74 62 0, .ite .gt 225 74 54 1, .ite .gt 225 74 64 2, .lit 0x4046800000000000 (45) 1, .bin .sub 69 229, .ite .gt 230 74 3 70, .ite .gt 225 74 231 3, .ite .gt 225 74 47 4, .ite .gt 225 74 69 5, .bin .mul 54 54, .bin .mul 11 235, .bin .mul 17 64, .bin .sub 47 237, .bin .mul 238 238, .una .rcp 10]
def B9 : List Node := [.bin .mul 239 240, .bin .add 236 241, .ite .gt 225 74 242 6, .ite .gt 225 74 74 70, .lit 0xbf8eb851eb851eb8 (-1080863910568919) 72057594037927936, .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936, .lit 0xbf80624dd2f1a9fc (-1152921504606847) 144115188075855872, .lit 0x3f80624dd2f1a9fc (1152921504606847) 144115188075855872, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744]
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
  input : ∀ k < 8, f (8 + k) = u k
  rows : Rows f T0 16
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 16 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 16 ∧ Rows f T1 41 := rows_append B0 T1 16 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 41 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 41 ∧ Rows f T2 66 := rows_append B1 T2 41 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 66 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 66 ∧ Rows f T3 91 := rows_append B2 T3 66 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 91 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 91 ∧ Rows f T4 116 := rows_append B3 T4 91 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 116 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 116 ∧ Rows f T5 141 := rows_append B4 T5 116 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 141 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 141 ∧ Rows f T6 166 := rows_append B5 T6 141 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 166 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 166 ∧ Rows f T7 191 := rows_append B6 T7 166 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 191 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 191 ∧ Rows f T8 216 := rows_append B7 T8 191 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 216 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 216 ∧ Rows f T9 241 := rows_append B8 T9 216 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 241 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 16 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 17 = f 9 * f 16 ∧ f 18 = f 11 * f 13 ∧ f 19 = f 8 + f 18 ∧ f 20 = f 13 * f 16 ∧ f 21 = f 9 * f 20 ∧ f 22 = f 10 + f 21 ∧ f 23 = f 13 * f 14 ∧ f 24 = f 0 + f 23 ∧ f 25 = f 22 * f 24 ∧ f 26 = f 2 * f 21 ∧ f 27 = f 25 + f 26 ∧ f 28 = f 19 * f 27 ∧ f 29 = f 13 * f 22 ∧ f 30 = f 1 * f 8 ∧ f 31 = f 13 * f 15 ∧ f 32 = f 30 - f 31 ∧ f 33 = f 29 * f 32 ∧ f 34 = f 28 - f 33 ∧ f 35 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 36 = f 13 * f 35 ∧ f 37 = f 9 * f 36 ∧ f 38 = f 10 + f 37 ∧ f 39 = f 19 * f 38 ∧ f 40 = f 13 * f 13 ∧ True := (k0 E).1
theorem r16 (E : Eqs s u f) : f 16 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 9 * f 16 := (S0 E).2.1
theorem r18 (E : Eqs s u f) : f 18 = f 11 * f 13 := (S0 E).2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 8 + f 18 := (S0 E).2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 13 * f 16 := (S0 E).2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 9 * f 20 := (S0 E).2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 10 + f 21 := (S0 E).2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 13 * f 14 := (S0 E).2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 0 + f 23 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 22 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 2 * f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 25 + f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 19 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 13 * f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 1 * f 8 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 13 * f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 30 - f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 29 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 28 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 13 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 9 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 10 + f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 19 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 13 * f 13 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 41 = f 16 * f 40 ∧ f 42 = f 9 * f 41 ∧ f 43 = f 22 * f 42 ∧ f 44 = f 39 + f 43 ∧ f 45 = (f 44)⁻¹ ∧ f 46 = f 34 * f 45 ∧ f 47 = f 17 * f 46 ∧ f 48 = f 47 - f 15 ∧ f 49 = f 1 * f 11 ∧ f 50 = f 48 - f 49 ∧ f 51 = (f 19)⁻¹ ∧ f 52 = f 50 * f 51 ∧ f 53 = f 13 * f 52 ∧ f 54 = f 1 + f 53 ∧ f 55 = f 14 - f 54 ∧ f 56 = f 46 - f 2 ∧ f 57 = f 17 * f 56 ∧ f 58 = (f 22)⁻¹ ∧ f 59 = f 57 * f 58 ∧ f 60 = f 55 - f 59 ∧ f 61 = f 13 * f 60 ∧ f 62 = f 0 + f 61 ∧ f 63 = f 13 * f 59 ∧ f 64 = f 2 + f 63 ∧ f 65 = |f 46| ∧ True := (k1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 16 * f 40 := (S1 E).1
theorem r42 (E : Eqs s u f) : f 42 = f 9 * f 41 := (S1 E).2.1
theorem r43 (E : Eqs s u f) : f 43 = f 22 * f 42 := (S1 E).2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 39 + f 43 := (S1 E).2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (f 44)⁻¹ := (S1 E).2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 34 * f 45 := (S1 E).2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 17 * f 46 := (S1 E).2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 47 - f 15 := (S1 E).2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 1 * f 11 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 48 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = (f 19)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 50 * f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 13 * f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 + f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 14 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 46 - f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 17 * f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (f 22)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 57 * f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 55 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 13 * f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 0 + f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 13 * f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 2 + f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = |f 46| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 66 = |f 64| ∧ f 67 = f 65 + f 66 ∧ f 68 = f 9 * f 67 ∧ f 69 = f 12 - f 68 ∧ f 70 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 71 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 72 = (((-3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 73 = f 72 - f 0 ∧ f 74 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 75 = sel (f 74 < f 73) (f 70) (f 74) ∧ f 76 = f 70 - f 75 ∧ f 77 = f 0 - f 71 ∧ f 78 = sel (f 74 < f 77) (f 74) (f 76) ∧ f 79 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 80 = f 79 - f 1 ∧ f 81 = sel (f 74 < f 80) (f 70) (f 74) ∧ f 82 = f 70 - f 81 ∧ f 83 = f 1 - f 16 ∧ f 84 = sel (f 74 < f 83) (f 74) (f 82) ∧ f 85 = sel (f 74 < f 78) (f 84) (f 74) ∧ f 86 = (((1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) ∧ f 87 = (((-1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) ∧ f 88 = f 87 - f 2 ∧ f 89 = sel (f 74 < f 88) (f 70) (f 74) ∧ f 90 = f 70 - f 89 ∧ True := (k2 E).1
theorem r66 (E : Eqs s u f) : f 66 = |f 64| := (S2 E).1
theorem r67 (E : Eqs s u f) : f 67 = f 65 + f 66 := (S2 E).2.1
theorem r68 (E : Eqs s u f) : f 68 = f 9 * f 67 := (S2 E).2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 12 - f 68 := (S2 E).2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = (((-3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 72 - f 0 := (S2 E).2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 74 < f 73) (f 70) (f 74) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 70 - f 75 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 0 - f 71 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 74 < f 77) (f 74) (f 76) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 79 - f 1 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 74 < f 80) (f 70) (f 74) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 70 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 1 - f 16 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 74 < f 83) (f 74) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 74 < f 78) (f 84) (f 74) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((-1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 2 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 74 < f 88) (f 70) (f 74) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 70 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 91 = f 2 - f 86 ∧ f 92 = sel (f 74 < f 91) (f 74) (f 90) ∧ f 93 = sel (f 74 < f 85) (f 92) (f 74) ∧ f 94 = -f 3 ∧ f 95 = sel (f 74 < f 94) (f 70) (f 74) ∧ f 96 = f 70 - f 95 ∧ f 97 = f 3 - f 70 ∧ f 98 = sel (f 74 < f 97) (f 74) (f 96) ∧ f 99 = sel (f 74 < f 93) (f 98) (f 74) ∧ f 100 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 101 = f 100 - f 8 ∧ f 102 = sel (f 74 < f 101) (f 70) (f 74) ∧ f 103 = f 70 - f 102 ∧ f 104 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 105 = f 8 - f 104 ∧ f 106 = sel (f 74 < f 105) (f 74) (f 103) ∧ f 107 = sel (f 74 < f 99) (f 106) (f 74) ∧ f 108 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 109 = f 108 - f 9 ∧ f 110 = sel (f 74 < f 109) (f 70) (f 74) ∧ f 111 = f 70 - f 110 ∧ f 112 = (((200000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 113 = f 9 - f 112 ∧ f 114 = sel (f 74 < f 113) (f 74) (f 111) ∧ f 115 = sel (f 74 < f 107) (f 114) (f 74) ∧ True := (k3 E).1
theorem r91 (E : Eqs s u f) : f 91 = f 2 - f 86 := (S3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 74 < f 91) (f 74) (f 90) := (S3 E).2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 74 < f 85) (f 92) (f 74) := (S3 E).2.2.1
theorem r94 (E : Eqs s u f) : f 94 = -f 3 := (S3 E).2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 74 < f 94) (f 70) (f 74) := (S3 E).2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 70 - f 95 := (S3 E).2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 3 - f 70 := (S3 E).2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 74 < f 97) (f 74) (f 96) := (S3 E).2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 74 < f 93) (f 98) (f 74) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 100 - f 8 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 74 < f 101) (f 70) (f 74) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 70 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 8 - f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 74 < f 105) (f 74) (f 103) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 74 < f 99) (f 106) (f 74) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 108 - f 9 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 74 < f 109) (f 70) (f 74) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 70 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = (((200000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 9 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 74 < f 113) (f 74) (f 111) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 74 < f 107) (f 114) (f 74) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 116 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 117 = f 116 - f 10 ∧ f 118 = sel (f 74 < f 117) (f 70) (f 74) ∧ f 119 = f 70 - f 118 ∧ f 120 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 121 = f 10 - f 120 ∧ f 122 = sel (f 74 < f 121) (f 74) (f 119) ∧ f 123 = sel (f 74 < f 115) (f 122) (f 74) ∧ f 124 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 125 = f 124 - f 11 ∧ f 126 = sel (f 74 < f 125) (f 70) (f 74) ∧ f 127 = f 70 - f 126 ∧ f 128 = (((150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 129 = f 11 - f 128 ∧ f 130 = sel (f 74 < f 129) (f 74) (f 127) ∧ f 131 = sel (f 74 < f 123) (f 130) (f 74) ∧ f 132 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 133 = f 132 - f 12 ∧ f 134 = sel (f 74 < f 133) (f 70) (f 74) ∧ f 135 = f 70 - f 134 ∧ f 136 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 137 = f 12 - f 136 ∧ f 138 = sel (f 74 < f 137) (f 74) (f 135) ∧ f 139 = sel (f 74 < f 131) (f 138) (f 74) ∧ f 140 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ True := (k4 E).1
theorem r116 (E : Eqs s u f) : f 116 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).1
theorem r117 (E : Eqs s u f) : f 117 = f 116 - f 10 := (S4 E).2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 74 < f 117) (f 70) (f 74) := (S4 E).2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 70 - f 118 := (S4 E).2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 10 - f 120 := (S4 E).2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 74 < f 121) (f 74) (f 119) := (S4 E).2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 74 < f 115) (f 122) (f 74) := (S4 E).2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 124 - f 11 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 74 < f 125) (f 70) (f 74) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 70 - f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 11 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 74 < f 129) (f 74) (f 127) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 74 < f 123) (f 130) (f 74) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 132 - f 12 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 74 < f 133) (f 70) (f 74) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 70 - f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 12 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 74 < f 137) (f 74) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 74 < f 131) (f 138) (f 74) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 141 = f 140 - f 13 ∧ f 142 = sel (f 74 < f 141) (f 70) (f 74) ∧ f 143 = f 70 - f 142 ∧ f 144 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 145 = f 13 - f 144 ∧ f 146 = sel (f 74 < f 145) (f 74) (f 143) ∧ f 147 = sel (f 74 < f 139) (f 146) (f 74) ∧ f 148 = f 79 - f 14 ∧ f 149 = sel (f 74 < f 148) (f 70) (f 74) ∧ f 150 = f 70 - f 149 ∧ f 151 = f 14 - f 16 ∧ f 152 = sel (f 74 < f 151) (f 74) (f 150) ∧ f 153 = sel (f 74 < f 147) (f 152) (f 74) ∧ f 154 = (((350) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 155 = (((-350) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 156 = f 155 - f 15 ∧ f 157 = sel (f 74 < f 156) (f 70) (f 74) ∧ f 158 = f 70 - f 157 ∧ f 159 = f 15 - f 154 ∧ f 160 = sel (f 74 < f 159) (f 74) (f 158) ∧ f 161 = sel (f 74 < f 153) (f 160) (f 74) ∧ f 162 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 163 = f 162 - f 69 ∧ f 164 = sel (f 74 < f 163) (f 70) (f 74) ∧ f 165 = f 70 - f 164 ∧ True := (k5 E).1
theorem r141 (E : Eqs s u f) : f 141 = f 140 - f 13 := (S5 E).1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 74 < f 141) (f 70) (f 74) := (S5 E).2.1
theorem r143 (E : Eqs s u f) : f 143 = f 70 - f 142 := (S5 E).2.2.1
theorem r144 (E : Eqs s u f) : f 144 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S5 E).2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 13 - f 144 := (S5 E).2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 74 < f 145) (f 74) (f 143) := (S5 E).2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 74 < f 139) (f 146) (f 74) := (S5 E).2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 79 - f 14 := (S5 E).2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 74 < f 148) (f 70) (f 74) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 70 - f 149 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 14 - f 16 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 74 < f 151) (f 74) (f 150) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 74 < f 147) (f 152) (f 74) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = (((350) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((-350) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 155 - f 15 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 74 < f 156) (f 70) (f 74) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 70 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 15 - f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 74 < f 159) (f 74) (f 158) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 74 < f 153) (f 160) (f 74) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 162 - f 69 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 74 < f 163) (f 70) (f 74) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 70 - f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 166 = sel (f 74 < f 161) (f 165) (f 74) ∧ f 167 = f 73 - f 61 ∧ f 168 = sel (f 74 < f 167) (f 70) (f 74) ∧ f 169 = f 70 - f 168 ∧ f 170 = sel (f 74 < f 166) (f 169) (f 74) ∧ f 171 = f 71 - f 0 ∧ f 172 = f 61 - f 171 ∧ f 173 = sel (f 74 < f 172) (f 70) (f 74) ∧ f 174 = f 70 - f 173 ∧ f 175 = sel (f 74 < f 170) (f 174) (f 74) ∧ f 176 = f 80 - f 53 ∧ f 177 = sel (f 74 < f 176) (f 70) (f 74) ∧ f 178 = f 70 - f 177 ∧ f 179 = sel (f 74 < f 175) (f 178) (f 74) ∧ f 180 = f 16 - f 1 ∧ f 181 = f 53 - f 180 ∧ f 182 = sel (f 74 < f 181) (f 70) (f 74) ∧ f 183 = f 70 - f 182 ∧ f 184 = sel (f 74 < f 179) (f 183) (f 74) ∧ f 185 = f 88 - f 63 ∧ f 186 = sel (f 74 < f 185) (f 70) (f 74) ∧ f 187 = f 70 - f 186 ∧ f 188 = sel (f 74 < f 184) (f 187) (f 74) ∧ f 189 = f 86 - f 2 ∧ f 190 = f 63 - f 189 ∧ True := (k6 E).1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 74 < f 161) (f 165) (f 74) := (S6 E).1
theorem r167 (E : Eqs s u f) : f 167 = f 73 - f 61 := (S6 E).2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 74 < f 167) (f 70) (f 74) := (S6 E).2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 70 - f 168 := (S6 E).2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 74 < f 166) (f 169) (f 74) := (S6 E).2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 71 - f 0 := (S6 E).2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 61 - f 171 := (S6 E).2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 74 < f 172) (f 70) (f 74) := (S6 E).2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 70 - f 173 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 74 < f 170) (f 174) (f 74) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 80 - f 53 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 74 < f 176) (f 70) (f 74) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 70 - f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 74 < f 175) (f 178) (f 74) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 16 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 53 - f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 74 < f 181) (f 70) (f 74) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 70 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 74 < f 179) (f 183) (f 74) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 88 - f 63 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 74 < f 185) (f 70) (f 74) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 70 - f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 74 < f 184) (f 187) (f 74) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 86 - f 2 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 63 - f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 191 = sel (f 74 < f 190) (f 70) (f 74) ∧ f 192 = f 70 - f 191 ∧ f 193 = sel (f 74 < f 188) (f 192) (f 74) ∧ f 194 = |f 0| ∧ f 195 = |f 1| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 2| ∧ f 198 = f 196 + f 197 ∧ f 199 = |f 3| ∧ f 200 = f 198 + f 199 ∧ f 201 = |f 7| ∧ f 202 = f 200 + f 201 ∧ f 203 = |f 8| ∧ f 204 = f 202 + f 203 ∧ f 205 = |f 9| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 10| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 11| ∧ f 210 = f 208 + f 209 ∧ f 211 = |f 12| ∧ f 212 = f 210 + f 211 ∧ f 213 = |f 13| ∧ f 214 = f 212 + f 213 ∧ f 215 = |f 14| ∧ True := (k7 E).1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 74 < f 190) (f 70) (f 74) := (S7 E).1
theorem r192 (E : Eqs s u f) : f 192 = f 70 - f 191 := (S7 E).2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 74 < f 188) (f 192) (f 74) := (S7 E).2.2.1
theorem r194 (E : Eqs s u f) : f 194 = |f 0| := (S7 E).2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 1| := (S7 E).2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 2| := (S7 E).2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 11| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = |f 12| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 210 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 13| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 212 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = |f 14| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 216 = f 214 + f 215 ∧ f 217 = |f 15| ∧ f 218 = f 216 + f 217 ∧ f 219 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 220 = f 219 - f 218 ∧ f 221 = sel (f 74 < f 220) (f 70) (f 74) ∧ f 222 = -f 7 ∧ f 223 = sel (f 74 < f 222) (f 74) (f 221) ∧ f 224 = sel (f 74 < f 7) (f 74) (f 223) ∧ f 225 = sel (f 74 < f 224) (f 193) (f 74) ∧ f 226 = sel (f 74 < f 225) (f 62) (f 0) ∧ f 227 = sel (f 74 < f 225) (f 54) (f 1) ∧ f 228 = sel (f 74 < f 225) (f 64) (f 2) ∧ f 229 = (((45) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 230 = f 69 - f 229 ∧ f 231 = sel (f 74 < f 230) (f 3) (f 70) ∧ f 232 = sel (f 74 < f 225) (f 231) (f 3) ∧ f 233 = sel (f 74 < f 225) (f 47) (f 4) ∧ f 234 = sel (f 74 < f 225) (f 69) (f 5) ∧ f 235 = f 54 * f 54 ∧ f 236 = f 11 * f 235 ∧ f 237 = f 17 * f 64 ∧ f 238 = f 47 - f 237 ∧ f 239 = f 238 * f 238 ∧ f 240 = (f 10)⁻¹ ∧ True := (k8 E).1
theorem r216 (E : Eqs s u f) : f 216 = f 214 + f 215 := (S8 E).1
theorem r217 (E : Eqs s u f) : f 217 = |f 15| := (S8 E).2.1
theorem r218 (E : Eqs s u f) : f 218 = f 216 + f 217 := (S8 E).2.2.1
theorem r219 (E : Eqs s u f) : f 219 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = f 219 - f 218 := (S8 E).2.2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = sel (f 74 < f 220) (f 70) (f 74) := (S8 E).2.2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = -f 7 := (S8 E).2.2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 74 < f 222) (f 74) (f 221) := (S8 E).2.2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 74 < f 7) (f 74) (f 223) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 74 < f 224) (f 193) (f 74) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = sel (f 74 < f 225) (f 62) (f 0) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = sel (f 74 < f 225) (f 54) (f 1) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = sel (f 74 < f 225) (f 64) (f 2) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = (((45) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 69 - f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = sel (f 74 < f 230) (f 3) (f 70) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = sel (f 74 < f 225) (f 231) (f 3) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = sel (f 74 < f 225) (f 47) (f 4) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = sel (f 74 < f 225) (f 69) (f 5) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 54 * f 54 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = f 11 * f 235 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 17 * f 64 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = f 47 - f 237 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 238 * f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = (f 10)⁻¹ := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 241 = f 239 * f 240 ∧ f 242 = f 236 + f 241 ∧ f 243 = sel (f 74 < f 225) (f 242) (f 6) ∧ f 244 = sel (f 74 < f 225) (f 74) (f 70) ∧ f 245 = (((-1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 246 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 247 = (((-1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ f 248 = (((1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ f 249 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 250 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 251 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := a9 E
theorem r241 (E : Eqs s u f) : f 241 = f 239 * f 240 := (S9 E).1
theorem r242 (E : Eqs s u f) : f 242 = f 236 + f 241 := (S9 E).2.1
theorem r243 (E : Eqs s u f) : f 243 = sel (f 74 < f 225) (f 242) (f 6) := (S9 E).2.2.1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 74 < f 225) (f 74) (f 70) := (S9 E).2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = (((-1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.1
theorem r246 (E : Eqs s u f) : f 246 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = (((-1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = (((1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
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
theorem n16 (E : Eqs s u f) : f 16 = (2:ℝ) := lit_of (r16 E) (by norm_num)
theorem n35 (E : Eqs s u f) : f 35 = (4:ℝ) := lit_of (r35 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1:ℝ) := lit_of (r70 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (3/200:ℝ) := lit_of (r71 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (-3/200:ℝ) := lit_of (r72 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (0:ℝ) := lit_of (r74 E) (by norm_num)
theorem n79 (E : Eqs s u f) : f 79 = (-2:ℝ) := lit_of (r79 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (1/125:ℝ) := lit_of (r86 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (-1/125:ℝ) := lit_of (r87 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (1/5:ℝ) := lit_of (r100 E) (by norm_num)
theorem n104 (E : Eqs s u f) : f 104 = (20:ℝ) := lit_of (r104 E) (by norm_num)
theorem n108 (E : Eqs s u f) : f 108 = (10000:ℝ) := lit_of (r108 E) (by norm_num)
theorem n112 (E : Eqs s u f) : f 112 = (200000:ℝ) := lit_of (r112 E) (by norm_num)
theorem n116 (E : Eqs s u f) : f 116 = (2000:ℝ) := lit_of (r116 E) (by norm_num)
theorem n120 (E : Eqs s u f) : f 120 = (500000:ℝ) := lit_of (r120 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (1/2:ℝ) := lit_of (r124 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (150:ℝ) := lit_of (r128 E) (by norm_num)
theorem n132 (E : Eqs s u f) : f 132 = (60:ℝ) := lit_of (r132 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (400:ℝ) := lit_of (r136 E) (by norm_num)
theorem n140 (E : Eqs s u f) : f 140 = (1/100000:ℝ) := lit_of (r140 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (1/50:ℝ) := lit_of (r144 E) (by norm_num)
theorem n154 (E : Eqs s u f) : f 154 = (350:ℝ) := lit_of (r154 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (-350:ℝ) := lit_of (r155 E) (by norm_num)
theorem n162 (E : Eqs s u f) : f 162 = (5:ℝ) := lit_of (r162 E) (by norm_num)
theorem n219 (E : Eqs s u f) : f 219 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r219 E) (by norm_num)
theorem n229 (E : Eqs s u f) : f 229 = (45:ℝ) := lit_of (r229 E) (by norm_num)
theorem n245 (E : Eqs s u f) : f 245 = (-1080863910568919/72057594037927936:ℝ) := lit_of (r245 E) (by norm_num)
theorem n246 (E : Eqs s u f) : f 246 = (1080863910568919/72057594037927936:ℝ) := lit_of (r246 E) (by norm_num)
theorem n247 (E : Eqs s u f) : f 247 = (-1152921504606847/144115188075855872:ℝ) := lit_of (r247 E) (by norm_num)
theorem n248 (E : Eqs s u f) : f 248 = (1152921504606847/144115188075855872:ℝ) := lit_of (r248 E) (by norm_num)
theorem n249 (E : Eqs s u f) : f 249 = (3602879701896397/18014398509481984:ℝ) := lit_of (r249 E) (by norm_num)
theorem n250 (E : Eqs s u f) : f 250 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r250 E) (by norm_num)
theorem n251 (E : Eqs s u f) : f 251 = (5764607523034235/288230376151711744:ℝ) := lit_of (r251 E) (by norm_num)
def P75 (f : ℕ → ℝ) : Prop := (f 74 < f 73)
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_if (r75 E) (n70 E) (n74 E) Iff.rfl
def P76 (f : ℕ → ℝ) : Prop := ¬P75 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_not (r76 E) (n70 E) (b75 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 77) ∧ P76 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n74 E) (b76 E)
def P81 (f : ℕ → ℝ) : Prop := (f 74 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n70 E) (n74 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n70 E) (b81 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 83) ∧ P82 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n74 E) (b82 E)
def P85 (f : ℕ → ℝ) : Prop := P78 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n74 E) rfl).trans (says_pos (b78 E))) (b84 E) (n74 E)
def P89 (f : ℕ → ℝ) : Prop := (f 74 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n70 E) (n74 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n70 E) (b89 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 91) ∧ P90 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n74 E) (b90 E)
def P93 (f : ℕ → ℝ) : Prop := P85 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n74 E) rfl).trans (says_pos (b85 E))) (b92 E) (n74 E)
def P95 (f : ℕ → ℝ) : Prop := (f 74 < f 94)
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_if (r95 E) (n70 E) (n74 E) Iff.rfl
def P96 (f : ℕ → ℝ) : Prop := ¬P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_not (r96 E) (n70 E) (b95 E)
def P98 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 97) ∧ P96 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and_not (r98 E) Iff.rfl (n74 E) (b96 E)
def P99 (f : ℕ → ℝ) : Prop := P93 f ∧ P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and (r99 E) ((gt_zero (n74 E) rfl).trans (says_pos (b93 E))) (b98 E) (n74 E)
def P102 (f : ℕ → ℝ) : Prop := (f 74 < f 101)
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_if (r102 E) (n70 E) (n74 E) Iff.rfl
def P103 (f : ℕ → ℝ) : Prop := ¬P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_not (r103 E) (n70 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 105) ∧ P103 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n74 E) (b103 E)
def P107 (f : ℕ → ℝ) : Prop := P99 f ∧ P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and (r107 E) ((gt_zero (n74 E) rfl).trans (says_pos (b99 E))) (b106 E) (n74 E)
def P110 (f : ℕ → ℝ) : Prop := (f 74 < f 109)
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_if (r110 E) (n70 E) (n74 E) Iff.rfl
def P111 (f : ℕ → ℝ) : Prop := ¬P110 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_not (r111 E) (n70 E) (b110 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 113) ∧ P111 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n74 E) (b111 E)
def P115 (f : ℕ → ℝ) : Prop := P107 f ∧ P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n74 E) rfl).trans (says_pos (b107 E))) (b114 E) (n74 E)
def P118 (f : ℕ → ℝ) : Prop := (f 74 < f 117)
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_if (r118 E) (n70 E) (n74 E) Iff.rfl
def P119 (f : ℕ → ℝ) : Prop := ¬P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_not (r119 E) (n70 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 121) ∧ P119 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and_not (r122 E) Iff.rfl (n74 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := P115 f ∧ P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and (r123 E) ((gt_zero (n74 E) rfl).trans (says_pos (b115 E))) (b122 E) (n74 E)
def P126 (f : ℕ → ℝ) : Prop := (f 74 < f 125)
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_if (r126 E) (n70 E) (n74 E) Iff.rfl
def P127 (f : ℕ → ℝ) : Prop := ¬P126 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_not (r127 E) (n70 E) (b126 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 129) ∧ P127 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n74 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := P123 f ∧ P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and (r131 E) ((gt_zero (n74 E) rfl).trans (says_pos (b123 E))) (b130 E) (n74 E)
def P134 (f : ℕ → ℝ) : Prop := (f 74 < f 133)
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_if (r134 E) (n70 E) (n74 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_not (r135 E) (n70 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 137) ∧ P135 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n74 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := P131 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n74 E) rfl).trans (says_pos (b131 E))) (b138 E) (n74 E)
def P142 (f : ℕ → ℝ) : Prop := (f 74 < f 141)
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_if (r142 E) (n70 E) (n74 E) Iff.rfl
def P143 (f : ℕ → ℝ) : Prop := ¬P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_not (r143 E) (n70 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 145) ∧ P143 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n74 E) (b143 E)
def P147 (f : ℕ → ℝ) : Prop := P139 f ∧ P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and (r147 E) ((gt_zero (n74 E) rfl).trans (says_pos (b139 E))) (b146 E) (n74 E)
def P149 (f : ℕ → ℝ) : Prop := (f 74 < f 148)
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_if (r149 E) (n70 E) (n74 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_not (r150 E) (n70 E) (b149 E)
def P152 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 151) ∧ P150 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_and_not (r152 E) Iff.rfl (n74 E) (b150 E)
def P153 (f : ℕ → ℝ) : Prop := P147 f ∧ P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and (r153 E) ((gt_zero (n74 E) rfl).trans (says_pos (b147 E))) (b152 E) (n74 E)
def P157 (f : ℕ → ℝ) : Prop := (f 74 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n70 E) (n74 E) Iff.rfl
def P158 (f : ℕ → ℝ) : Prop := ¬P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_not (r158 E) (n70 E) (b157 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 159) ∧ P158 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n74 E) (b158 E)
def P161 (f : ℕ → ℝ) : Prop := P153 f ∧ P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n74 E) rfl).trans (says_pos (b153 E))) (b160 E) (n74 E)
def P164 (f : ℕ → ℝ) : Prop := (f 74 < f 163)
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_if (r164 E) (n70 E) (n74 E) Iff.rfl
def P165 (f : ℕ → ℝ) : Prop := ¬P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_not (r165 E) (n70 E) (b164 E)
def P166 (f : ℕ → ℝ) : Prop := P161 f ∧ P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_and (r166 E) ((gt_zero (n74 E) rfl).trans (says_pos (b161 E))) (b165 E) (n74 E)
def P168 (f : ℕ → ℝ) : Prop := (f 74 < f 167)
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_if (r168 E) (n70 E) (n74 E) Iff.rfl
def P169 (f : ℕ → ℝ) : Prop := ¬P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_not (r169 E) (n70 E) (b168 E)
def P170 (f : ℕ → ℝ) : Prop := P166 f ∧ P169 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_and (r170 E) ((gt_zero (n74 E) rfl).trans (says_pos (b166 E))) (b169 E) (n74 E)
def P173 (f : ℕ → ℝ) : Prop := (f 74 < f 172)
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_if (r173 E) (n70 E) (n74 E) Iff.rfl
def P174 (f : ℕ → ℝ) : Prop := ¬P173 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_not (r174 E) (n70 E) (b173 E)
def P175 (f : ℕ → ℝ) : Prop := P170 f ∧ P174 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and (r175 E) ((gt_zero (n74 E) rfl).trans (says_pos (b170 E))) (b174 E) (n74 E)
def P177 (f : ℕ → ℝ) : Prop := (f 74 < f 176)
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_if (r177 E) (n70 E) (n74 E) Iff.rfl
def P178 (f : ℕ → ℝ) : Prop := ¬P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_not (r178 E) (n70 E) (b177 E)
def P179 (f : ℕ → ℝ) : Prop := P175 f ∧ P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_and (r179 E) ((gt_zero (n74 E) rfl).trans (says_pos (b175 E))) (b178 E) (n74 E)
def P182 (f : ℕ → ℝ) : Prop := (f 74 < f 181)
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_if (r182 E) (n70 E) (n74 E) Iff.rfl
def P183 (f : ℕ → ℝ) : Prop := ¬P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_not (r183 E) (n70 E) (b182 E)
def P184 (f : ℕ → ℝ) : Prop := P179 f ∧ P183 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_and (r184 E) ((gt_zero (n74 E) rfl).trans (says_pos (b179 E))) (b183 E) (n74 E)
def P186 (f : ℕ → ℝ) : Prop := (f 74 < f 185)
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_if (r186 E) (n70 E) (n74 E) Iff.rfl
def P187 (f : ℕ → ℝ) : Prop := ¬P186 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_not (r187 E) (n70 E) (b186 E)
def P188 (f : ℕ → ℝ) : Prop := P184 f ∧ P187 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and (r188 E) ((gt_zero (n74 E) rfl).trans (says_pos (b184 E))) (b187 E) (n74 E)
def P191 (f : ℕ → ℝ) : Prop := (f 74 < f 190)
theorem b191 (E : Eqs s u f) : Says (f 191) (P191 f) := says_if (r191 E) (n70 E) (n74 E) Iff.rfl
def P192 (f : ℕ → ℝ) : Prop := ¬P191 f
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_not (r192 E) (n70 E) (b191 E)
def P193 (f : ℕ → ℝ) : Prop := P188 f ∧ P192 f
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_and (r193 E) ((gt_zero (n74 E) rfl).trans (says_pos (b188 E))) (b192 E) (n74 E)
def P221 (f : ℕ → ℝ) : Prop := (f 74 < f 220)
theorem b221 (E : Eqs s u f) : Says (f 221) (P221 f) := says_if (r221 E) (n70 E) (n74 E) Iff.rfl
def P223 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 222) ∧ P221 f
theorem b223 (E : Eqs s u f) : Says (f 223) (P223 f) := says_and_not (r223 E) Iff.rfl (n74 E) (b221 E)
def P224 (f : ℕ → ℝ) : Prop := ¬(f 74 < f 7) ∧ P223 f
theorem b224 (E : Eqs s u f) : Says (f 224) (P224 f) := says_and_not (r224 E) Iff.rfl (n74 E) (b223 E)
def P225 (f : ℕ → ℝ) : Prop := P224 f ∧ P193 f
theorem b225 (E : Eqs s u f) : Says (f 225) (P225 f) := says_and (r225 E) ((gt_zero (n74 E) rfl).trans (says_pos (b224 E))) (b193 E) (n74 E)
def P244 (f : ℕ → ℝ) : Prop := ¬P225 f
theorem b244 (E : Eqs s u f) : Says (f 244) (P244 f) := says_unless (r244 E) (n74 E) (n70 E) ((gt_zero (n74 E) rfl).trans (says_pos (b225 E)))
noncomputable def p73 (s u : ℕ → ℝ) : ℝ := ((-3/200:ℝ) - (s 0))
theorem t73 (E : Eqs s u f) : f 73 = (p73 s u) := (sub_of (r73 E) (n72 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 74 < f 73) ↔ ((-3/200:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (t73 E)))
theorem g1 (E : Eqs s u f) : ¬(f 74 < f 77) ↔ ((s 0) ≤ (3/200:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r77 E) (l0 E) (n71 E))))
noncomputable def p80 (s u : ℕ → ℝ) : ℝ := ((-2:ℝ) - (s 1))
theorem t80 (E : Eqs s u f) : f 80 = (p80 s u) := (sub_of (r80 E) (n79 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 74 < f 80) ↔ ((-2:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (t80 E)))
theorem g3 (E : Eqs s u f) : ¬(f 74 < f 83) ↔ ((s 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r83 E) (l1 E) (n16 E))))
noncomputable def p88 (s u : ℕ → ℝ) : ℝ := ((-1/125:ℝ) - (s 2))
theorem t88 (E : Eqs s u f) : f 88 = (p88 s u) := (sub_of (r88 E) (n87 E) (l2 E))
theorem g4 (E : Eqs s u f) : ¬(f 74 < f 88) ↔ ((-1/125:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (t88 E)))
theorem g5 (E : Eqs s u f) : ¬(f 74 < f 91) ↔ ((s 2) ≤ (1/125:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r91 E) (l2 E) (n86 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 74 < f 94) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff ((neg_of (r94 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 74 < f 97) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r97 E) (l3 E) (n70 E))))
theorem g8 (E : Eqs s u f) : ¬(f 74 < f 101) ↔ ((1/5:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r101 E) (n100 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 74 < f 105) ↔ ((u 0) ≤ (20:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r105 E) (l8 E) (n104 E))))
theorem g10 (E : Eqs s u f) : ¬(f 74 < f 109) ↔ ((10000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r109 E) (n108 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 74 < f 113) ↔ ((u 1) ≤ (200000:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r113 E) (l9 E) (n112 E))))
theorem g12 (E : Eqs s u f) : ¬(f 74 < f 117) ↔ ((2000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r117 E) (n116 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 74 < f 121) ↔ ((u 2) ≤ (500000:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r121 E) (l10 E) (n120 E))))
theorem g14 (E : Eqs s u f) : ¬(f 74 < f 125) ↔ ((1/2:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r125 E) (n124 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 74 < f 129) ↔ ((u 3) ≤ (150:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r129 E) (l11 E) (n128 E))))
theorem g16 (E : Eqs s u f) : ¬(f 74 < f 133) ↔ ((60:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r133 E) (n132 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 74 < f 137) ↔ ((u 4) ≤ (400:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r137 E) (l12 E) (n136 E))))
theorem g18 (E : Eqs s u f) : ¬(f 74 < f 141) ↔ ((1/100000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r141 E) (n140 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 74 < f 145) ↔ ((u 5) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r145 E) (l13 E) (n144 E))))
theorem g20 (E : Eqs s u f) : ¬(f 74 < f 148) ↔ ((-2:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r148 E) (n79 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 74 < f 151) ↔ ((u 6) ≤ (2:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r151 E) (l14 E) (n16 E))))
theorem g22 (E : Eqs s u f) : ¬(f 74 < f 156) ↔ ((-350:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r156 E) (n155 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 74 < f 159) ↔ ((u 7) ≤ (350:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r159 E) (l15 E) (n154 E))))
theorem g24 (E : Eqs s u f) : ¬(f 74 < f 222) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff ((neg_of (r222 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 74 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem e2 (x0 x1 x2 : ℝ) : (x0 + (x1 * x2)) = (x0 + (x2 * x1)) := by field_identity
theorem t19 (E : Eqs s u f) : f 19 = (c0 s u) := ((add_of (r19 E) (l8 E) (mul_of (r18 E) (l11 E) (l13 E))).trans (e2 (u 0) (u 3) (u 5)))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((u 5) * (2:ℝ)))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (l9 E) (mul_of (r20 E) (l13 E) (n16 E)))
theorem e3 (x0 x1 x2 : ℝ) : (x0 + (x1 * (x2 * (2:ℝ)))) = (x0 + (((2:ℝ) * x2) * x1)) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c1 s u) := ((add_of (r22 E) (l10 E) (t21 E)).trans (e3 (u 2) (u 1) (u 5)))
theorem e4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ((x0 * ((x1 * (x2 + (x3 * x4))) + (x5 * (x6 * (x3 * (2:ℝ)))))) - ((x3 * x1) * ((x7 * x8) - (x3 * x9)))) = ((x0 * ((x1 * (x2 + (x3 * x4))) + ((((2:ℝ) * x3) * x6) * x5))) - ((x3 * x1) * ((x8 * x7) - (x3 * x9)))) := by field_identity
theorem t34 (E : Eqs s u f) : f 34 = (c3 s u) := ((sub_of (r34 E) (mul_of (r28 E) (t19 E) (add_of (r27 E) (mul_of (r25 E) (t22 E) (add_of (r24 E) (l0 E) (mul_of (r23 E) (l13 E) (l14 E)))) (mul_of (r26 E) (l2 E) (t21 E)))) (mul_of (r33 E) (mul_of (r29 E) (l13 E) (t22 E)) (sub_of (r32 E) (mul_of (r30 E) (l1 E) (l8 E)) (mul_of (r31 E) (l13 E) (l15 E))))).trans (e4 (c0 s u) (c1 s u) (s 0) (u 5) (u 6) (s 2) (u 1) (s 1) (u 0) (u 7)))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * (x1 + (x2 * (x3 * (4:ℝ))))) + (x4 * (x2 * ((2:ℝ) * (x3 * x3))))) = (((x1 + (((4:ℝ) * x3) * x2)) * x0) + ((((2:ℝ) * (x3 ^ 2)) * x2) * x4)) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c2 s u) := ((add_of (r44 E) (mul_of (r39 E) (t19 E) (add_of (r38 E) (l10 E) (mul_of (r37 E) (l9 E) (mul_of (r36 E) (l13 E) (n35 E))))) (mul_of (r43 E) (t22 E) (mul_of (r42 E) (l9 E) (mul_of (r41 E) (n16 E) (mul_of (r40 E) (l13 E) (l13 E)))))).trans (e5 (c0 s u) (u 2) (u 1) (u 5) (c1 s u)))
theorem e6 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t46 (E : Eqs s u f) : f 46 = (c4 s u) := ((mul_of (r46 E) (t34 E) (rcp_of (r45 E) (t44 E))).trans (e6 (c3 s u) (c2 s u)))
theorem t65 (E : Eqs s u f) : f 65 = (abs (c4 s u)) := (abs_of (r65 E) (t46 E))
noncomputable def p17 (s u : ℕ → ℝ) : ℝ := ((u 1) * (2:ℝ))
theorem t17 (E : Eqs s u f) : f 17 = (p17 s u) := (mul_of (r17 E) (l9 E) (n16 E))
theorem e7 (x0 x1 x2 x3 : ℝ) : (((x0 * (2:ℝ)) * (x1 - x2)) * (x3⁻¹)) = ((((2:ℝ) * x0) * (x1 - x2)) / x3) := by field_identity
theorem t59 (E : Eqs s u f) : f 59 = (c8 s u) := ((mul_of (r59 E) (mul_of (r57 E) (t17 E) (sub_of (r56 E) (t46 E) (l2 E))) (rcp_of (r58 E) (t22 E))).trans (e7 (u 1) (c4 s u) (s 2) (c1 s u)))
noncomputable def p63 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c8 s u))
theorem t63 (E : Eqs s u f) : f 63 = (p63 s u) := (mul_of (r63 E) (l13 E) (t59 E))
theorem t64 (E : Eqs s u f) : f 64 = (c9 s u) := (add_of (r64 E) (l2 E) (t63 E))
theorem t66 (E : Eqs s u f) : f 66 = (abs (c9 s u)) := (abs_of (r66 E) (t64 E))
theorem t69 (E : Eqs s u f) : f 69 = (c11 s u) := (sub_of (r69 E) (l12 E) (mul_of (r68 E) (l9 E) (add_of (r67 E) (t65 E) (t66 E))))
theorem g26 (E : Eqs s u f) : ¬(f 74 < f 163) ↔ ((5:ℝ) ≤ (c11 s u)) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r163 E) (n162 E) (t69 E))))
theorem e8 (x0 x1 : ℝ) : ((x0 * (2:ℝ)) * x1) = (((2:ℝ) * x0) * x1) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c5 s u) := ((mul_of (r47 E) (t17 E) (t46 E)).trans (e8 (u 1) (c4 s u)))
theorem e9 (x0 x1 x2 x3 x4 : ℝ) : (((x0 - x1) - (x2 * x3)) * (x4⁻¹)) = (((x0 - x1) - (x3 * x2)) / x4) := by field_identity
theorem t52 (E : Eqs s u f) : f 52 = (c6 s u) := ((mul_of (r52 E) (sub_of (r50 E) (sub_of (r48 E) (t47 E) (l15 E)) (mul_of (r49 E) (l1 E) (l11 E))) (rcp_of (r51 E) (t19 E))).trans (e9 (c5 s u) (u 7) (s 1) (u 3) (c0 s u)))
noncomputable def p53 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c6 s u))
theorem t53 (E : Eqs s u f) : f 53 = (p53 s u) := (mul_of (r53 E) (l13 E) (t52 E))
theorem t54 (E : Eqs s u f) : f 54 = (c7 s u) := (add_of (r54 E) (l1 E) (t53 E))
theorem t60 (E : Eqs s u f) : f 60 = (c10 s u) := (sub_of (r60 E) (sub_of (r55 E) (l14 E) (t54 E)) (t59 E))
noncomputable def p61 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c10 s u))
theorem t61 (E : Eqs s u f) : f 61 = (p61 s u) := (mul_of (r61 E) (l13 E) (t60 E))
theorem g27 (E : Eqs s u f) : ¬(f 74 < f 167) ↔ (((-3/200:ℝ) - (s 0)) ≤ ((u 5) * (c10 s u))) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r167 E) (t73 E) (t61 E))))
theorem g28 (E : Eqs s u f) : ¬(f 74 < f 172) ↔ (((u 5) * (c10 s u)) ≤ ((3/200:ℝ) - (s 0))) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r172 E) (t61 E) (sub_of (r171 E) (n71 E) (l0 E)))))
theorem g29 (E : Eqs s u f) : ¬(f 74 < f 176) ↔ (((-2:ℝ) - (s 1)) ≤ ((u 5) * (c6 s u))) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r176 E) (t80 E) (t53 E))))
theorem g30 (E : Eqs s u f) : ¬(f 74 < f 181) ↔ (((u 5) * (c6 s u)) ≤ ((2:ℝ) - (s 1))) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r181 E) (t53 E) (sub_of (r180 E) (n16 E) (l1 E)))))
theorem g31 (E : Eqs s u f) : ¬(f 74 < f 185) ↔ (((-1/125:ℝ) - (s 2)) ≤ ((u 5) * (c8 s u))) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r185 E) (t88 E) (t63 E))))
theorem g32 (E : Eqs s u f) : ¬(f 74 < f 190) ↔ (((u 5) * (c8 s u)) ≤ ((1/125:ℝ) - (s 2))) := ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r190 E) (t63 E) (sub_of (r189 E) (n86 E) (l2 E)))))
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (3/200:ℝ) := abs_le_of (r194 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (2:ℝ) := abs_le_of (r195 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (403/200:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (1/125:ℝ) := abs_le_of (r197 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (2023/1000:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (1:ℝ) := abs_le_of (r199 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (3023/1000:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (0:ℝ) := abs_le_of (r201 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (3023/1000:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (20:ℝ) := abs_le_of (r203 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (23023/1000:ℝ) := add_bound (r204 E) (m202 E h) (m203 E h) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (200000:ℝ) := abs_le_of (r205 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (200023023/1000:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (500000:ℝ) := abs_le_of (r207 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (700023023/1000:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (150:ℝ) := abs_le_of (r209 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (700173023/1000:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (400:ℝ) := abs_le_of (r211 E) (l12 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (700573023/1000:ℝ) := add_bound (r212 E) (m210 E h) (m211 E h) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (1/50:ℝ) := abs_le_of (r213 E) (l13 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (700573043/1000:ℝ) := add_bound (r214 E) (m212 E h) (m213 E h) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (2:ℝ) := abs_le_of (r215 E) (l14 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (700575043/1000:ℝ) := add_bound (r216 E) (m214 E h) (m215 E h) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (350:ℝ) := abs_le_of (r217 E) (l15 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (700925043/1000:ℝ) := add_bound (r218 E) (m216 E h) (m217 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P225 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q45) (And.intro ((g3 E).1 q44) (And.intro ((g4 E).1 q47) (And.intro ((g5 E).1 q46) (And.intro ((g6 E).1 q49) ((g7 E).1 q48)))))))) (And.intro (And.intro ((g8 E).1 q51) (And.intro ((g9 E).1 q50) (And.intro ((g10 E).1 q53) (And.intro ((g11 E).1 q52) (And.intro ((g12 E).1 q55) (And.intro ((g13 E).1 q54) (And.intro ((g14 E).1 q57) ((g15 E).1 q56)))))))) (And.intro ((g16 E).1 q59) (And.intro ((g17 E).1 q58) (And.intro ((g18 E).1 q61) (And.intro ((g19 E).1 q60) (And.intro ((g20 E).1 q63) (And.intro ((g21 E).1 q62) (And.intro ((g22 E).1 q65) ((g23 E).1 q64)))))))))) (And.intro (And.intro ((g24 E).1 q4) (And.intro ((g25 E).1 q2) (And.intro ((g26 E).1 q19) (And.intro ((g27 E).1 q17) (And.intro ((g28 E).1 q15) (And.intro ((g29 E).1 q13) (And.intro ((g30 E).1 q11) ((g31 E).1 q9)))))))) ((g32 E).1 q7)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P225 f := by
  have v78 : P78 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v84 : P84 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v85 : P85 f := And.intro v78 v84
  have v92 : P92 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v93 : P93 f := And.intro v85 v92
  have v98 : P98 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v99 : P99 f := And.intro v93 v98
  have v106 : P106 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v107 : P107 f := And.intro v99 v106
  have v114 : P114 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v115 : P115 f := And.intro v107 v114
  have v122 : P122 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v123 : P123 f := And.intro v115 v122
  have v130 : P130 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v131 : P131 f := And.intro v123 v130
  have v138 : P138 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v139 : P139 f := And.intro v131 v138
  have v146 : P146 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v147 : P147 f := And.intro v139 v146
  have v152 : P152 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v153 : P153 f := And.intro v147 v152
  have v160 : P160 f := And.intro ((g23 E).2 h.1.2.2.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.2.2.2.2.2.2.1)
  have v161 : P161 f := And.intro v153 v160
  have v166 : P166 f := And.intro v161 ((g26 E).2 h.2.1.2.2.1)
  have v170 : P170 f := And.intro v166 ((g27 E).2 h.2.1.2.2.2.1)
  have v175 : P175 f := And.intro v170 ((g28 E).2 h.2.1.2.2.2.2.1)
  have v179 : P179 f := And.intro v175 ((g29 E).2 h.2.1.2.2.2.2.2.1)
  have v184 : P184 f := And.intro v179 ((g30 E).2 h.2.1.2.2.2.2.2.2.1)
  have v188 : P188 f := And.intro v184 ((g31 E).2 h.2.1.2.2.2.2.2.2.2)
  have v193 : P193 f := And.intro v188 ((g32 E).2 h.2.2)
  have v223 : P223 f := And.intro ((g24 E).2 h.2.1.1) ((gt_zero (n74 E) rfl).2 (fits (r220 E) (n219 E) (m218 E h) (by norm_num)))
  have v224 : P224 f := And.intro ((g25 E).2 h.2.1.2.1) v223
  have v225 : P225 f := And.intro v224 v193
  exact v225
theorem valid (E : Eqs s u f) : f 74 < f 225 ↔ Valid s u :=
  ((gt_zero (n74 E) rfl).trans (says_pos (b225 E))).trans ⟨back E, forth E⟩
theorem t62 (E : Eqs s u f) : f 62 = (c12 s u) := (add_of (r62 E) (l0 E) (t61 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 226 = (c12 s u) := (pick_yes (r226 E) (valid E) h).trans (t62 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 226 = (s 0) := (pick_no (r226 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 227 = (c13 s u) := (pick_yes (r227 E) (valid E) h).trans (t54 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 227 = (s 1) := (pick_no (r227 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 228 = (c14 s u) := (pick_yes (r228 E) (valid E) h).trans (t64 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 228 = (s 2) := (pick_no (r228 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t231 (E : Eqs s u f) : f 231 = (c18 s u) := (unless_of (r231 E) ((not_congr (gt_zero (n74 E) rfl)).trans (le_iff (sub_of (r230 E) (t69 E) (n229 E)))) (l3 E) (n70 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 232 = (c18 s u) := (pick_yes (r232 E) (valid E) h).trans (t231 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 232 = (s 3) := (pick_no (r232 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 233 = (c15 s u) := (pick_yes (r233 E) (valid E) h).trans (t47 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 233 = (s 4) := (pick_no (r233 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 234 = (c16 s u) := (pick_yes (r234 E) (valid E) h).trans (t69 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 234 = (s 5) := (pick_no (r234 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p238 (s u : ℕ → ℝ) : ℝ := ((c5 s u) - ((p17 s u) * (c9 s u)))
theorem t238 (E : Eqs s u f) : f 238 = (p238 s u) := (sub_of (r238 E) (t47 E) (mul_of (r237 E) (t17 E) (t64 E)))
theorem e10 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 * (x1 * x1)) + (((x2 - ((x3 * (2:ℝ)) * x4)) * (x2 - ((x3 * (2:ℝ)) * x4))) * (x5⁻¹))) = ((x0 * (x1 ^ 2)) + (((x2 - (((2:ℝ) * x3) * x4)) ^ 2) / x5)) := by field_identity
theorem t242 (E : Eqs s u f) : f 242 = (c17 s u) := ((add_of (r242 E) (mul_of (r236 E) (l11 E) (mul_of (r235 E) (t54 E) (t54 E))) (mul_of (r241 E) (mul_of (r239 E) (t238 E) (t238 E)) (rcp_of (r240 E) (l10 E)))).trans (e10 (u 3) (c7 s u) (c5 s u) (u 1) (c9 s u) (u 2)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 243 = (c17 s u) := (pick_yes (r243 E) (valid E) h).trans (t242 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 243 = (s 6) := (pick_no (r243 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 244 = (0:ℝ) := (pick_yes (r244 E) (valid E) h).trans (n74 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 244 = (1:ℝ) := (pick_no (r244 E) (valid E) h).trans (n70 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 7180467387897540574226040337462578088321411619438884822469960741414227607552 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 14085601575506191869680907370424624320271157023578258911416489538649784320 k = true → prog.defR s u k := closed_sound (C := 14085601575506191869680907370424624320271157023578258911416489538649784320) (K := []) (N := [10, 19, 22, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) h.1.2.1.2.2.2.2.1))) (And.intro (ne_of (t19 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.1.2.2.2.2.2.2.1)))))) (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) h.1.2.1.2.2.2.2.1) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) h.1.2.1.2.2.1)))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) h.1.2.1.2.2.2.2.1) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) h.1.2.1.2.2.1))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.1.2.2.2.2.2.2.1))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) h.1.2.1.2.2.1)) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) h.1.2.1.2.2.2.2.1) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) h.1.2.1.2.2.1))))))))) trivial)))) trivial
theorem d166 (s u : ℕ → ℝ) : prog.defR s u 166 := (defR_ite (k := 150) (c := .gt) (a := 161) (b := 74) (x := 165) (y := 74) wf (by decide +kernel) (by decide +kernel) (dU s u 161 (by decide +kernel) (by decide +kernel)) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 87690098239854175092221089984219487984880558473216) (K := []) (N := [22, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.2.2)))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))))))))) trivial)) trivial 165 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem d170 (s u : ℕ → ℝ) : prog.defR s u 170 := (defR_ite (k := 154) (c := .gt) (a := 166) (b := 74) (x := 169) (y := 74) wf (by decide +kernel) (by decide +kernel) (d166 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1309505467048489014710501610148031354298538913628160) (K := []) (N := [19, 22, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t19 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))))) (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b166 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))))))))) trivial))) trivial 169 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem d175 (s u : ℕ → ℝ) : prog.defR s u 175 := (defR_ite (k := 159) (c := .gt) (a := 170) (b := 74) (x := 174) (y := 74) wf (by decide +kernel) (by decide +kernel) (d170 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 44897330298805337647217198061066650216309896962310144) (K := []) (N := [19, 22, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t19 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b170 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))))))))) trivial))) trivial 174 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem d179 (s u : ℕ → ℝ) : prog.defR s u 179 := (defR_ite (k := 163) (c := .gt) (a := 175) (b := 74) (x := 178) (y := 74) wf (by decide +kernel) (by decide +kernel) (d175 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 670466799128826375531776824380093726638186904218959872) (K := []) (N := [19, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t19 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))))))))) trivial)) trivial 178 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem d184 (s u : ℕ → ℝ) : prog.defR s u 184 := (defR_ite (k := 168) (c := .gt) (a := 179) (b := 74) (x := 183) (y := 74) wf (by decide +kernel) (by decide +kernel) (d179 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 22987433112988332875375205407254657824356653427255607296) (K := []) (N := [19, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t19 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b179 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))))))))) trivial)) trivial 183 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem d188 (s u : ℕ → ℝ) : prog.defR s u 188 := (defR_ite (k := 172) (c := .gt) (a := 184) (b := 74) (x := 187) (y := 74) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 343279001153959104272269734082133504725691509853118201856) (K := []) (N := [22, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)))))))))) trivial)) trivial 187 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem d193 (s u : ℕ → ℝ) : prog.defR s u 193 := (defR_ite (k := 177) (c := .gt) (a := 188) (b := 74) (x := 192) (y := 74) wf (by decide +kernel) (by decide +kernel) (d188 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 11769565753850026432192105168514451921524733723518150049792) (K := []) (N := [22, 44]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (mul_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))))) (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2))) (show (0:ℝ) < (c1 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n74 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)))))))))) trivial)) trivial 192 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem d225 (s u : ℕ → ℝ) : prog.defR s u 225 := (defR_ite (k := 209) (c := .gt) (a := 224) (b := 74) (x := 193) (y := 74) wf (by decide +kernel) (by decide +kernel) (dU s u 224 (by decide +kernel) (by decide +kernel)) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t0 => (d193 s u)) (fun t0 => (dU s u 74 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 62 := dV h 62 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 210) (c := .gt) (a := 225) (b := 74) (x := 62) (y := 0) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 54 := dV h 54 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 211) (c := .gt) (a := 225) (b := 74) (x := 54) (y := 1) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 64 := dV h 64 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 212) (c := .gt) (a := 225) (b := 74) (x := 64) (y := 2) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 231 := dV h 231 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 216) (c := .gt) (a := 225) (b := 74) (x := 231) (y := 3) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 47 := dV h 47 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 217) (c := .gt) (a := 225) (b := 74) (x := 47) (y := 4) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 69 := dV h 69 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 218) (c := .gt) (a := 225) (b := 74) (x := 69) (y := 5) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 242 := dV h 242 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 227) (c := .gt) (a := 225) (b := 74) (x := 242) (y := 6) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 74 := dV h 74 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 228) (c := .gt) (a := 225) (b := 74) (x := 74) (y := 70) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 74 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 70 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 8 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 8 7 Valid next := judged

#print axioms verdict
