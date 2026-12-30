import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract joint_dwell_stiction_breakaway, SHA-256 b3926af5d515fe253e4063bd2c05e5ff4b768fd38aac6018bea6b366df3ac515. `s j` are the states, `u k` the inputs:
(s 0) q_joint
(s 1) w_joint
(s 2) theta_age
(s 3) stiction_broken
(s 4) mu_st
(s 5) tau_fric
(s 6) P_diss
(s 7) invalid
(u 0) I_door
(u 1) F_pin
(u 2) r_pin
(u 3) mu_0
(u 4) dmu_age
(u 5) tau_age
(u 6) L_slip
(u 7) c_hinge
(u 8) c_stick
(u 9) dt
(u 10) tau_open
-/

/-- mu_val -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 3) + (((u 4) * (s 2)) / ((u 5) + (s 2))))
/-- t_brk -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((c0 s u) * (u 1)) * (u 2))
/-- R_imp -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + ((u 9) * (u 10)))
/-- t_st -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 8) * (c2 s u)) / ((u 0) + ((u 9) * ((u 7) + (u 8)))))
/-- tf_val -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (min (c1 s u) (max (-(c1 s u)) (c3 s u)))
/-- r_w -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((((u 10) - (c4 s u)) - ((u 7) * (s 1))) / ((u 0) + ((u 9) * (u 7))))
/-- w_next -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c5 s u)))
/-- r_q -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- v_pin -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((abs (s 1)) * (u 2))
/-- r_th -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((u 6) - ((c8 s u) * (s 2))) / ((u 6) + ((u 9) * (c8 s u))))
/-- next.q_joint -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c7 s u)))
/-- next.w_joint -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c5 s u)))
/-- next.theta_age -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 9) * (c9 s u)))
/-- next.mu_st -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.tau_fric -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.P_diss -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (((c4 s u) * (c6 s u)) + ((u 7) * ((c6 s u) ^ 2)))
/-- next.stiction_broken -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (sel ((1/20:ℝ) ≤ (abs (c11 s u))) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-5/2:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (5/2:ℝ)) ∧ ((-4:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (4:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/100:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (20:ℝ)) ∧ ((10:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (4000:ℝ)) ∧ ((3/1000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/20:ℝ)) ∧ ((3/20:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (9/10:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/50:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/2:ℝ)) ∧ ((1/20:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (20:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/500:ℝ)) ∧ ((1/100:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (15:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((100:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (5000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/20:ℝ)) ∧ ((-60:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (60:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((0:ℝ) ≤ ((s 1) * (c6 s u))) ∧ ((((((u 9) ^ 2) * (u 1)) * ((u 2) ^ 2)) * (u 4)) ≤ ((u 0) * (u 6))) ∧ (((-5/2:ℝ) - (s 0)) ≤ ((u 9) * (c7 s u))) ∧ (((u 9) * (c7 s u)) ≤ ((5/2:ℝ) - (s 0))) ∧ (((-4:ℝ) - (s 1)) ≤ ((u 9) * (c5 s u))) ∧ (((u 9) * (c5 s u)) ≤ ((4:ℝ) - (s 1)))
def Requires1 (s u : ℕ → ℝ) : Prop := (((u 9) * (c9 s u)) ≤ ((1000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c10 s u), (c11 s u), (c12 s u), (c16 s u), (c13 s u), (c14 s u), (c15 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 11, [
    .bin .mul 2 12,
    .bin .add 2 13,
    .una .rcp 20,
    .bin .mul 19 21,
    .bin .add 11 22,
    .bin .mul 9 23,
    .bin .mul 10 24,
    .una .neg 25,
    .bin .mul 1 8,
    .bin .mul 17 18,
    .bin .add 27 28,
    .bin .mul 16 29,
    .bin .add 15 16,
    .bin .mul 17 31,
    .bin .add 8 32,
    .una .rcp 33,
    .bin .mul 30 34,
    .bin .sub 26 35,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 36 37 26 35,
    .bin .sub 25 38,
    .ite .gt 39 37 38 25,
    .bin .sub 18 40,
    .bin .mul 1 15,
    .bin .sub 41 42,
    .bin .mul 15 17,
    .bin .add 8 44,
    .una .rcp 45,
    .bin .mul 43 46,
    .bin .mul 17 47,
    .bin .add 1 48,
    .bin .mul 17 49,
    .bin .add 0 50,
    .una .abs 1,
    .bin .mul 10 52,
    .bin .mul 2 53,
    .bin .sub 14 54,
    .bin .mul 17 53,
    .bin .add 14 56,
    .una .rcp 57,
    .bin .mul 55 58,
    .bin .mul 17 59,
    .lit 0x3fa999999999999a (1) 20,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4004000000000000 (5) 2,
    .lit 0xc004000000000000 (-5) 2,
    .bin .sub 64 0,
    .ite .gt 65 37 62 37,
    .bin .sub 62 66,
    .bin .sub 0 63,
    .ite .gt 68 37 37 67,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .bin .sub 71 1,
    .ite .gt 72 37 62 37,
    .bin .sub 62 73,
    .bin .sub 1 70,
    .ite .gt 75 37 37 74,
    .ite .gt 69 37 76 37,
    .una .neg 2,
    .ite .gt 78 37 62 37,
    .bin .sub 62 79,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 2 81,
    .ite .gt 82 37 37 80,
    .ite .gt 77 37 83 37,
    .una .neg 3,
    .ite .gt 85 37 62 37,
    .bin .sub 62 86,
    .bin .sub 3 62,
    .ite .gt 88 37 37 87,
    .ite .gt 84 37 89 37,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 91 8,
    .ite .gt 92 37 62 37,
    .bin .sub 62 93,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 8 95,
    .ite .gt 96 37 37 94,
    .ite .gt 90 37 97 37,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 99 9,
    .ite .gt 100 37 62 37,
    .bin .sub 62 101,
    .lit 0x40af400000000000 (4000) 1,
    .bin .sub 9 103,
    .ite .gt 104 37 37 102,
    .ite .gt 98 37 105 37,
    .lit 0x3f689374bc6a7efa (3) 1000,
    .bin .sub 107 10,
    .ite .gt 108 37 62 37,
    .bin .sub 62 109,
    .bin .sub 10 61,
    .ite .gt 111 37 37 110,
    .ite .gt 106 37 112 37,
    .lit 0x3fc3333333333333 (3) 20,
    .bin .sub 114 11,
    .ite .gt 115 37 62 37,
    .bin .sub 62 116,
    .lit 0x3feccccccccccccd (9) 10,
    .bin .sub 11 118,
    .ite .gt 119 37 37 117,
    .ite .gt 113 37 120 37,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 122 12,
    .ite .gt 123 37 62 37,
    .bin .sub 62 124,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 12 126,
    .ite .gt 127 37 37 125,
    .ite .gt 121 37 128 37,
    .bin .sub 61 13,
    .ite .gt 130 37 62 37,
    .bin .sub 62 131,
    .bin .sub 13 95,
    .ite .gt 133 37 37 132,
    .ite .gt 129 37 134 37,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 136 14,
    .ite .gt 137 37 62 37,
    .bin .sub 62 138,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 14 140,
    .ite .gt 141 37 37 139,
    .ite .gt 135 37 142 37,
    .bin .sub 91 15,
    .ite .gt 144 37 62 37,
    .bin .sub 62 145,
    .lit 0x402e000000000000 (15) 1,
    .bin .sub 15 147,
    .ite .gt 148 37 37 146,
    .ite .gt 143 37 149 37,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 151 16,
    .ite .gt 152 37 62 37,
    .bin .sub 62 153,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 16 155,
    .ite .gt 156 37 37 154,
    .ite .gt 150 37 157 37,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 159 17,
    .ite .gt 160 37 62 37,
    .bin .sub 62 161,
    .bin .sub 17 61,
    .ite .gt 163 37 37 162,
    .ite .gt 158 37 164 37,
    .lit 0x404e000000000000 (60) 1,
    .lit 0xc04e000000000000 (-60) 1,
    .bin .sub 167 18,
    .ite .gt 168 37 62 37,
    .bin .sub 62 169,
    .bin .sub 18 166,
    .ite .gt 171 37 37 170,
    .ite .gt 165 37 172 37,
    .bin .mul 1 49,
    .una .neg 174,
    .ite .gt 175 37 62 37,
    .bin .sub 62 176,
    .ite .gt 173 37 177 37,
    .bin .mul 17 17,
    .bin .mul 9 179,
    .bin .mul 10 10,
    .bin .mul 180 181,
    .bin .mul 12 182,
    .bin .mul 8 14,
    .bin .sub 183 184,
    .ite .gt 185 37 37 178,
    .bin .sub 65 50,
    .ite .gt 187 37 62 37,
    .bin .sub 62 188,
    .ite .gt 186 37 189 37,
    .bin .sub 63 0,
    .bin .sub 50 191,
    .ite .gt 192 37 62 37,
    .bin .sub 62 193,
    .ite .gt 190 37 194 37,
    .bin .sub 72 48,
    .ite .gt 196 37 62 37,
    .bin .sub 62 197,
    .ite .gt 195 37 198 37,
    .bin .sub 70 1,
    .bin .sub 48 200,
    .ite .gt 201 37 62 37,
    .bin .sub 62 202,
    .ite .gt 199 37 203 37,
    .bin .sub 81 2,
    .bin .sub 60 205,
    .ite .gt 206 37 62 37,
    .bin .sub 62 207,
    .ite .gt 204 37 208 37,
    .una .abs 0,
    .bin .add 52 210,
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
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 240 239,
    .ite .gt 241 37 62 37,
    .una .neg 7,
    .ite .gt 243 37 37 242,
    .ite .gt 7 37 37 244,
    .ite .gt 245 37 209 37,
    .ite .gt 246 37 51 0,
    .ite .gt 246 37 49 1,
    .bin .add 2 60,
    .ite .gt 246 37 249 2,
    .una .abs 49,
    .bin .sub 61 251,
    .ite .gt 252 37 3 62,
    .ite .gt 246 37 253 3,
    .ite .gt 246 37 23 4,
    .ite .gt 246 37 40 5,
    .bin .mul 40 49,
    .bin .mul 49 49,
    .bin .mul 15 258,
    .bin .add 257 259,
    .ite .gt 246 37 260 6,
    .ite .gt 246 37 37 62,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968,
    .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [247, 248, 250, 254, 255, 256, 261, 262], [⟨.ge, 0, 64⟩, ⟨.le, 0, 63⟩, ⟨.ge, 1, 71⟩, ⟨.le, 1, 70⟩, ⟨.ge, 2, 37⟩, ⟨.le, 2, 81⟩, ⟨.ge, 3, 37⟩, ⟨.le, 3, 62⟩, ⟨.ge, 7, 37⟩, ⟨.le, 7, 37⟩, ⟨.ge, 8, 263⟩, ⟨.le, 8, 95⟩, ⟨.ge, 9, 99⟩, ⟨.le, 9, 103⟩, ⟨.ge, 10, 264⟩, ⟨.le, 10, 265⟩, ⟨.ge, 11, 266⟩, ⟨.le, 11, 267⟩, ⟨.ge, 12, 268⟩, ⟨.le, 12, 126⟩, ⟨.ge, 13, 265⟩, ⟨.le, 13, 95⟩, ⟨.ge, 14, 269⟩, ⟨.le, 14, 270⟩, ⟨.ge, 15, 263⟩, ⟨.le, 15, 147⟩, ⟨.ge, 16, 151⟩, ⟨.le, 16, 155⟩, ⟨.ge, 17, 271⟩, ⟨.le, 17, 265⟩, ⟨.ge, 18, 167⟩, ⟨.le, 18, 166⟩]⟩

def B0 : List Node := [.bin .mul 2 12, .bin .add 2 13, .una .rcp 20, .bin .mul 19 21, .bin .add 11 22, .bin .mul 9 23, .bin .mul 10 24, .una .neg 25, .bin .mul 1 8, .bin .mul 17 18, .bin .add 27 28, .bin .mul 16 29, .bin .add 15 16, .bin .mul 17 31, .bin .add 8 32, .una .rcp 33, .bin .mul 30 34, .bin .sub 26 35, .lit 0x0000000000000000 (0) 1, .ite .gt 36 37 26 35, .bin .sub 25 38, .ite .gt 39 37 38 25, .bin .sub 18 40, .bin .mul 1 15, .bin .sub 41 42]
def B1 : List Node := [.bin .mul 15 17, .bin .add 8 44, .una .rcp 45, .bin .mul 43 46, .bin .mul 17 47, .bin .add 1 48, .bin .mul 17 49, .bin .add 0 50, .una .abs 1, .bin .mul 10 52, .bin .mul 2 53, .bin .sub 14 54, .bin .mul 17 53, .bin .add 14 56, .una .rcp 57, .bin .mul 55 58, .bin .mul 17 59, .lit 0x3fa999999999999a (1) 20, .lit 0x3ff0000000000000 (1) 1, .lit 0x4004000000000000 (5) 2, .lit 0xc004000000000000 (-5) 2, .bin .sub 64 0, .ite .gt 65 37 62 37, .bin .sub 62 66, .bin .sub 0 63]
def B2 : List Node := [.ite .gt 68 37 37 67, .lit 0x4010000000000000 (4) 1, .lit 0xc010000000000000 (-4) 1, .bin .sub 71 1, .ite .gt 72 37 62 37, .bin .sub 62 73, .bin .sub 1 70, .ite .gt 75 37 37 74, .ite .gt 69 37 76 37, .una .neg 2, .ite .gt 78 37 62 37, .bin .sub 62 79, .lit 0x408f400000000000 (1000) 1, .bin .sub 2 81, .ite .gt 82 37 37 80, .ite .gt 77 37 83 37, .una .neg 3, .ite .gt 85 37 62 37, .bin .sub 62 86, .bin .sub 3 62, .ite .gt 88 37 37 87, .ite .gt 84 37 89 37, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 91 8, .ite .gt 92 37 62 37]
def B3 : List Node := [.bin .sub 62 93, .lit 0x4034000000000000 (20) 1, .bin .sub 8 95, .ite .gt 96 37 37 94, .ite .gt 90 37 97 37, .lit 0x4024000000000000 (10) 1, .bin .sub 99 9, .ite .gt 100 37 62 37, .bin .sub 62 101, .lit 0x40af400000000000 (4000) 1, .bin .sub 9 103, .ite .gt 104 37 37 102, .ite .gt 98 37 105 37, .lit 0x3f689374bc6a7efa (3) 1000, .bin .sub 107 10, .ite .gt 108 37 62 37, .bin .sub 62 109, .bin .sub 10 61, .ite .gt 111 37 37 110, .ite .gt 106 37 112 37, .lit 0x3fc3333333333333 (3) 20, .bin .sub 114 11, .ite .gt 115 37 62 37, .bin .sub 62 116, .lit 0x3feccccccccccccd (9) 10]
def B4 : List Node := [.bin .sub 11 118, .ite .gt 119 37 37 117, .ite .gt 113 37 120 37, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 122 12, .ite .gt 123 37 62 37, .bin .sub 62 124, .lit 0x3fe0000000000000 (1) 2, .bin .sub 12 126, .ite .gt 127 37 37 125, .ite .gt 121 37 128 37, .bin .sub 61 13, .ite .gt 130 37 62 37, .bin .sub 62 131, .bin .sub 13 95, .ite .gt 133 37 37 132, .ite .gt 129 37 134 37, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 136 14, .ite .gt 137 37 62 37, .bin .sub 62 138, .lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 14 140, .ite .gt 141 37 37 139, .ite .gt 135 37 142 37]
def B5 : List Node := [.bin .sub 91 15, .ite .gt 144 37 62 37, .bin .sub 62 145, .lit 0x402e000000000000 (15) 1, .bin .sub 15 147, .ite .gt 148 37 37 146, .ite .gt 143 37 149 37, .lit 0x4059000000000000 (100) 1, .bin .sub 151 16, .ite .gt 152 37 62 37, .bin .sub 62 153, .lit 0x40b3880000000000 (5000) 1, .bin .sub 16 155, .ite .gt 156 37 37 154, .ite .gt 150 37 157 37, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 159 17, .ite .gt 160 37 62 37, .bin .sub 62 161, .bin .sub 17 61, .ite .gt 163 37 37 162, .ite .gt 158 37 164 37, .lit 0x404e000000000000 (60) 1, .lit 0xc04e000000000000 (-60) 1, .bin .sub 167 18]
def B6 : List Node := [.ite .gt 168 37 62 37, .bin .sub 62 169, .bin .sub 18 166, .ite .gt 171 37 37 170, .ite .gt 165 37 172 37, .bin .mul 1 49, .una .neg 174, .ite .gt 175 37 62 37, .bin .sub 62 176, .ite .gt 173 37 177 37, .bin .mul 17 17, .bin .mul 9 179, .bin .mul 10 10, .bin .mul 180 181, .bin .mul 12 182, .bin .mul 8 14, .bin .sub 183 184, .ite .gt 185 37 37 178, .bin .sub 65 50, .ite .gt 187 37 62 37, .bin .sub 62 188, .ite .gt 186 37 189 37, .bin .sub 63 0, .bin .sub 50 191, .ite .gt 192 37 62 37]
def B7 : List Node := [.bin .sub 62 193, .ite .gt 190 37 194 37, .bin .sub 72 48, .ite .gt 196 37 62 37, .bin .sub 62 197, .ite .gt 195 37 198 37, .bin .sub 70 1, .bin .sub 48 200, .ite .gt 201 37 62 37, .bin .sub 62 202, .ite .gt 199 37 203 37, .bin .sub 81 2, .bin .sub 60 205, .ite .gt 206 37 62 37, .bin .sub 62 207, .ite .gt 204 37 208 37, .una .abs 0, .bin .add 52 210, .una .abs 2, .bin .add 211 212, .una .abs 3, .bin .add 213 214, .una .abs 7, .bin .add 215 216, .una .abs 8]
def B8 : List Node := [.bin .add 217 218, .una .abs 9, .bin .add 219 220, .una .abs 10, .bin .add 221 222, .una .abs 11, .bin .add 223 224, .una .abs 12, .bin .add 225 226, .una .abs 13, .bin .add 227 228, .una .abs 14, .bin .add 229 230, .una .abs 15, .bin .add 231 232, .una .abs 16, .bin .add 233 234, .una .abs 17, .bin .add 235 236, .una .abs 18, .bin .add 237 238, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 240 239, .ite .gt 241 37 62 37, .una .neg 7]
def B9 : List Node := [.ite .gt 243 37 37 242, .ite .gt 7 37 37 244, .ite .gt 245 37 209 37, .ite .gt 246 37 51 0, .ite .gt 246 37 49 1, .bin .add 2 60, .ite .gt 246 37 249 2, .una .abs 49, .bin .sub 61 251, .ite .gt 252 37 3 62, .ite .gt 246 37 253 3, .ite .gt 246 37 23 4, .ite .gt 246 37 40 5, .bin .mul 40 49, .bin .mul 49 49, .bin .mul 15 258, .bin .add 257 259, .ite .gt 246 37 260 6, .ite .gt 246 37 37 62, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968, .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744]
def B10 : List Node := [.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
  input : ∀ k < 11, f (8 + k) = u k
  rows : Rows f T0 19
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 19 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 19 ∧ Rows f T1 44 := rows_append B0 T1 19 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 44 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 44 ∧ Rows f T2 69 := rows_append B1 T2 44 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 69 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 69 ∧ Rows f T3 94 := rows_append B2 T3 69 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 94 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 94 ∧ Rows f T4 119 := rows_append B3 T4 94 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 119 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 119 ∧ Rows f T5 144 := rows_append B4 T5 119 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 144 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 144 ∧ Rows f T6 169 := rows_append B5 T6 144 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 169 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 169 ∧ Rows f T7 194 := rows_append B6 T7 169 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 194 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 194 ∧ Rows f T8 219 := rows_append B7 T8 194 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 219 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 219 ∧ Rows f T9 244 := rows_append B8 T9 219 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 244 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 244 ∧ Rows f T10 269 := rows_append B9 T10 244 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 269 := (k9 E).2
theorem S0 (E : Eqs s u f) : f 19 = f 2 * f 12 ∧ f 20 = f 2 + f 13 ∧ f 21 = (f 20)⁻¹ ∧ f 22 = f 19 * f 21 ∧ f 23 = f 11 + f 22 ∧ f 24 = f 9 * f 23 ∧ f 25 = f 10 * f 24 ∧ f 26 = -f 25 ∧ f 27 = f 1 * f 8 ∧ f 28 = f 17 * f 18 ∧ f 29 = f 27 + f 28 ∧ f 30 = f 16 * f 29 ∧ f 31 = f 15 + f 16 ∧ f 32 = f 17 * f 31 ∧ f 33 = f 8 + f 32 ∧ f 34 = (f 33)⁻¹ ∧ f 35 = f 30 * f 34 ∧ f 36 = f 26 - f 35 ∧ f 37 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = sel (f 37 < f 36) (f 26) (f 35) ∧ f 39 = f 25 - f 38 ∧ f 40 = sel (f 37 < f 39) (f 38) (f 25) ∧ f 41 = f 18 - f 40 ∧ f 42 = f 1 * f 15 ∧ f 43 = f 41 - f 42 ∧ True := (k0 E).1
theorem r19 (E : Eqs s u f) : f 19 = f 2 * f 12 := (S0 E).1
theorem r20 (E : Eqs s u f) : f 20 = f 2 + f 13 := (S0 E).2.1
theorem r21 (E : Eqs s u f) : f 21 = (f 20)⁻¹ := (S0 E).2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 19 * f 21 := (S0 E).2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 11 + f 22 := (S0 E).2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 9 * f 23 := (S0 E).2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 10 * f 24 := (S0 E).2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = -f 25 := (S0 E).2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 1 * f 8 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 17 * f 18 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 27 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 16 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 15 + f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 17 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 8 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 33)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 30 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 26 - f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 37 < f 36) (f 26) (f 35) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 25 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 37 < f 39) (f 38) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 18 - f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 1 * f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 41 - f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 44 = f 15 * f 17 ∧ f 45 = f 8 + f 44 ∧ f 46 = (f 45)⁻¹ ∧ f 47 = f 43 * f 46 ∧ f 48 = f 17 * f 47 ∧ f 49 = f 1 + f 48 ∧ f 50 = f 17 * f 49 ∧ f 51 = f 0 + f 50 ∧ f 52 = |f 1| ∧ f 53 = f 10 * f 52 ∧ f 54 = f 2 * f 53 ∧ f 55 = f 14 - f 54 ∧ f 56 = f 17 * f 53 ∧ f 57 = f 14 + f 56 ∧ f 58 = (f 57)⁻¹ ∧ f 59 = f 55 * f 58 ∧ f 60 = f 17 * f 59 ∧ f 61 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 62 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 64 = (((-5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 65 = f 64 - f 0 ∧ f 66 = sel (f 37 < f 65) (f 62) (f 37) ∧ f 67 = f 62 - f 66 ∧ f 68 = f 0 - f 63 ∧ True := (k1 E).1
theorem r44 (E : Eqs s u f) : f 44 = f 15 * f 17 := (S1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 8 + f 44 := (S1 E).2.1
theorem r46 (E : Eqs s u f) : f 46 = (f 45)⁻¹ := (S1 E).2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 43 * f 46 := (S1 E).2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 17 * f 47 := (S1 E).2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 1 + f 48 := (S1 E).2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 17 * f 49 := (S1 E).2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 0 + f 50 := (S1 E).2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = |f 1| := (S1 E).2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 10 * f 52 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 2 * f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 14 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 17 * f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 14 + f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (f 57)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 55 * f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 17 * f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = (((-5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 64 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 37 < f 65) (f 62) (f 37) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 62 - f 66 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 0 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 69 = sel (f 37 < f 68) (f 37) (f 67) ∧ f 70 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 71 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 72 = f 71 - f 1 ∧ f 73 = sel (f 37 < f 72) (f 62) (f 37) ∧ f 74 = f 62 - f 73 ∧ f 75 = f 1 - f 70 ∧ f 76 = sel (f 37 < f 75) (f 37) (f 74) ∧ f 77 = sel (f 37 < f 69) (f 76) (f 37) ∧ f 78 = -f 2 ∧ f 79 = sel (f 37 < f 78) (f 62) (f 37) ∧ f 80 = f 62 - f 79 ∧ f 81 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 82 = f 2 - f 81 ∧ f 83 = sel (f 37 < f 82) (f 37) (f 80) ∧ f 84 = sel (f 37 < f 77) (f 83) (f 37) ∧ f 85 = -f 3 ∧ f 86 = sel (f 37 < f 85) (f 62) (f 37) ∧ f 87 = f 62 - f 86 ∧ f 88 = f 3 - f 62 ∧ f 89 = sel (f 37 < f 88) (f 37) (f 87) ∧ f 90 = sel (f 37 < f 84) (f 89) (f 37) ∧ f 91 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 92 = f 91 - f 8 ∧ f 93 = sel (f 37 < f 92) (f 62) (f 37) ∧ True := (k2 E).1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 37 < f 68) (f 37) (f 67) := (S2 E).1
theorem r70 (E : Eqs s u f) : f 70 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.1
theorem r71 (E : Eqs s u f) : f 71 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 71 - f 1 := (S2 E).2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 37 < f 72) (f 62) (f 37) := (S2 E).2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 62 - f 73 := (S2 E).2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 1 - f 70 := (S2 E).2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 37 < f 75) (f 37) (f 74) := (S2 E).2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 37 < f 69) (f 76) (f 37) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = -f 2 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 37 < f 78) (f 62) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 62 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 2 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 37 < f 82) (f 37) (f 80) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 37 < f 77) (f 83) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 37 < f 85) (f 62) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 62 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 3 - f 62 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 37 < f 88) (f 37) (f 87) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 37 < f 84) (f 89) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 91 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 37 < f 92) (f 62) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 94 = f 62 - f 93 ∧ f 95 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 96 = f 8 - f 95 ∧ f 97 = sel (f 37 < f 96) (f 37) (f 94) ∧ f 98 = sel (f 37 < f 90) (f 97) (f 37) ∧ f 99 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 100 = f 99 - f 9 ∧ f 101 = sel (f 37 < f 100) (f 62) (f 37) ∧ f 102 = f 62 - f 101 ∧ f 103 = (((4000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 104 = f 9 - f 103 ∧ f 105 = sel (f 37 < f 104) (f 37) (f 102) ∧ f 106 = sel (f 37 < f 98) (f 105) (f 37) ∧ f 107 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 108 = f 107 - f 10 ∧ f 109 = sel (f 37 < f 108) (f 62) (f 37) ∧ f 110 = f 62 - f 109 ∧ f 111 = f 10 - f 61 ∧ f 112 = sel (f 37 < f 111) (f 37) (f 110) ∧ f 113 = sel (f 37 < f 106) (f 112) (f 37) ∧ f 114 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 115 = f 114 - f 11 ∧ f 116 = sel (f 37 < f 115) (f 62) (f 37) ∧ f 117 = f 62 - f 116 ∧ f 118 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ True := (k3 E).1
theorem r94 (E : Eqs s u f) : f 94 = f 62 - f 93 := (S3 E).1
theorem r95 (E : Eqs s u f) : f 95 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r96 (E : Eqs s u f) : f 96 = f 8 - f 95 := (S3 E).2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 37 < f 96) (f 37) (f 94) := (S3 E).2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 37 < f 90) (f 97) (f 37) := (S3 E).2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 99 - f 9 := (S3 E).2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 37 < f 100) (f 62) (f 37) := (S3 E).2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 62 - f 101 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((4000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 9 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 37 < f 104) (f 37) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 37 < f 98) (f 105) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 107 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 37 < f 108) (f 62) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 62 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 10 - f 61 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 37 < f 111) (f 37) (f 110) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 37 < f 106) (f 112) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 114 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 37 < f 115) (f 62) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 62 - f 116 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 119 = f 11 - f 118 ∧ f 120 = sel (f 37 < f 119) (f 37) (f 117) ∧ f 121 = sel (f 37 < f 113) (f 120) (f 37) ∧ f 122 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 123 = f 122 - f 12 ∧ f 124 = sel (f 37 < f 123) (f 62) (f 37) ∧ f 125 = f 62 - f 124 ∧ f 126 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 127 = f 12 - f 126 ∧ f 128 = sel (f 37 < f 127) (f 37) (f 125) ∧ f 129 = sel (f 37 < f 121) (f 128) (f 37) ∧ f 130 = f 61 - f 13 ∧ f 131 = sel (f 37 < f 130) (f 62) (f 37) ∧ f 132 = f 62 - f 131 ∧ f 133 = f 13 - f 95 ∧ f 134 = sel (f 37 < f 133) (f 37) (f 132) ∧ f 135 = sel (f 37 < f 129) (f 134) (f 37) ∧ f 136 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 137 = f 136 - f 14 ∧ f 138 = sel (f 37 < f 137) (f 62) (f 37) ∧ f 139 = f 62 - f 138 ∧ f 140 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 141 = f 14 - f 140 ∧ f 142 = sel (f 37 < f 141) (f 37) (f 139) ∧ f 143 = sel (f 37 < f 135) (f 142) (f 37) ∧ True := (k4 E).1
theorem r119 (E : Eqs s u f) : f 119 = f 11 - f 118 := (S4 E).1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 37 < f 119) (f 37) (f 117) := (S4 E).2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 37 < f 113) (f 120) (f 37) := (S4 E).2.2.1
theorem r122 (E : Eqs s u f) : f 122 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S4 E).2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 122 - f 12 := (S4 E).2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 37 < f 123) (f 62) (f 37) := (S4 E).2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 62 - f 124 := (S4 E).2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 12 - f 126 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 37 < f 127) (f 37) (f 125) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 37 < f 121) (f 128) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 61 - f 13 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 37 < f 130) (f 62) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 62 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 13 - f 95 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 37 < f 133) (f 37) (f 132) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 37 < f 129) (f 134) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 136 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 37 < f 137) (f 62) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 62 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 14 - f 140 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 37 < f 141) (f 37) (f 139) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 37 < f 135) (f 142) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 144 = f 91 - f 15 ∧ f 145 = sel (f 37 < f 144) (f 62) (f 37) ∧ f 146 = f 62 - f 145 ∧ f 147 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 148 = f 15 - f 147 ∧ f 149 = sel (f 37 < f 148) (f 37) (f 146) ∧ f 150 = sel (f 37 < f 143) (f 149) (f 37) ∧ f 151 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 152 = f 151 - f 16 ∧ f 153 = sel (f 37 < f 152) (f 62) (f 37) ∧ f 154 = f 62 - f 153 ∧ f 155 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 156 = f 16 - f 155 ∧ f 157 = sel (f 37 < f 156) (f 37) (f 154) ∧ f 158 = sel (f 37 < f 150) (f 157) (f 37) ∧ f 159 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 160 = f 159 - f 17 ∧ f 161 = sel (f 37 < f 160) (f 62) (f 37) ∧ f 162 = f 62 - f 161 ∧ f 163 = f 17 - f 61 ∧ f 164 = sel (f 37 < f 163) (f 37) (f 162) ∧ f 165 = sel (f 37 < f 158) (f 164) (f 37) ∧ f 166 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 167 = (((-60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 168 = f 167 - f 18 ∧ True := (k5 E).1
theorem r144 (E : Eqs s u f) : f 144 = f 91 - f 15 := (S5 E).1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 37 < f 144) (f 62) (f 37) := (S5 E).2.1
theorem r146 (E : Eqs s u f) : f 146 = f 62 - f 145 := (S5 E).2.2.1
theorem r147 (E : Eqs s u f) : f 147 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 15 - f 147 := (S5 E).2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 37 < f 148) (f 37) (f 146) := (S5 E).2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 37 < f 143) (f 149) (f 37) := (S5 E).2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 151 - f 16 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 37 < f 152) (f 62) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 62 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 16 - f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 37 < f 156) (f 37) (f 154) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 37 < f 150) (f 157) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 159 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 37 < f 160) (f 62) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 62 - f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 17 - f 61 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 37 < f 163) (f 37) (f 162) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 37 < f 158) (f 164) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = (((-60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 167 - f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 169 = sel (f 37 < f 168) (f 62) (f 37) ∧ f 170 = f 62 - f 169 ∧ f 171 = f 18 - f 166 ∧ f 172 = sel (f 37 < f 171) (f 37) (f 170) ∧ f 173 = sel (f 37 < f 165) (f 172) (f 37) ∧ f 174 = f 1 * f 49 ∧ f 175 = -f 174 ∧ f 176 = sel (f 37 < f 175) (f 62) (f 37) ∧ f 177 = f 62 - f 176 ∧ f 178 = sel (f 37 < f 173) (f 177) (f 37) ∧ f 179 = f 17 * f 17 ∧ f 180 = f 9 * f 179 ∧ f 181 = f 10 * f 10 ∧ f 182 = f 180 * f 181 ∧ f 183 = f 12 * f 182 ∧ f 184 = f 8 * f 14 ∧ f 185 = f 183 - f 184 ∧ f 186 = sel (f 37 < f 185) (f 37) (f 178) ∧ f 187 = f 65 - f 50 ∧ f 188 = sel (f 37 < f 187) (f 62) (f 37) ∧ f 189 = f 62 - f 188 ∧ f 190 = sel (f 37 < f 186) (f 189) (f 37) ∧ f 191 = f 63 - f 0 ∧ f 192 = f 50 - f 191 ∧ f 193 = sel (f 37 < f 192) (f 62) (f 37) ∧ True := (k6 E).1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 37 < f 168) (f 62) (f 37) := (S6 E).1
theorem r170 (E : Eqs s u f) : f 170 = f 62 - f 169 := (S6 E).2.1
theorem r171 (E : Eqs s u f) : f 171 = f 18 - f 166 := (S6 E).2.2.1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 37 < f 171) (f 37) (f 170) := (S6 E).2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 37 < f 165) (f 172) (f 37) := (S6 E).2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 1 * f 49 := (S6 E).2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = -f 174 := (S6 E).2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = sel (f 37 < f 175) (f 62) (f 37) := (S6 E).2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 62 - f 176 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 37 < f 173) (f 177) (f 37) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 17 * f 17 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 9 * f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 10 * f 10 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 * f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 12 * f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 8 * f 14 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 183 - f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 37 < f 185) (f 37) (f 178) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 65 - f 50 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 37 < f 187) (f 62) (f 37) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 62 - f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 37 < f 186) (f 189) (f 37) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 63 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 50 - f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 37 < f 192) (f 62) (f 37) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 194 = f 62 - f 193 ∧ f 195 = sel (f 37 < f 190) (f 194) (f 37) ∧ f 196 = f 72 - f 48 ∧ f 197 = sel (f 37 < f 196) (f 62) (f 37) ∧ f 198 = f 62 - f 197 ∧ f 199 = sel (f 37 < f 195) (f 198) (f 37) ∧ f 200 = f 70 - f 1 ∧ f 201 = f 48 - f 200 ∧ f 202 = sel (f 37 < f 201) (f 62) (f 37) ∧ f 203 = f 62 - f 202 ∧ f 204 = sel (f 37 < f 199) (f 203) (f 37) ∧ f 205 = f 81 - f 2 ∧ f 206 = f 60 - f 205 ∧ f 207 = sel (f 37 < f 206) (f 62) (f 37) ∧ f 208 = f 62 - f 207 ∧ f 209 = sel (f 37 < f 204) (f 208) (f 37) ∧ f 210 = |f 0| ∧ f 211 = f 52 + f 210 ∧ f 212 = |f 2| ∧ f 213 = f 211 + f 212 ∧ f 214 = |f 3| ∧ f 215 = f 213 + f 214 ∧ f 216 = |f 7| ∧ f 217 = f 215 + f 216 ∧ f 218 = |f 8| ∧ True := (k7 E).1
theorem r194 (E : Eqs s u f) : f 194 = f 62 - f 193 := (S7 E).1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 37 < f 190) (f 194) (f 37) := (S7 E).2.1
theorem r196 (E : Eqs s u f) : f 196 = f 72 - f 48 := (S7 E).2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 37 < f 196) (f 62) (f 37) := (S7 E).2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 62 - f 197 := (S7 E).2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 37 < f 195) (f 198) (f 37) := (S7 E).2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 70 - f 1 := (S7 E).2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 48 - f 200 := (S7 E).2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 37 < f 201) (f 62) (f 37) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 62 - f 202 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 37 < f 199) (f 203) (f 37) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 81 - f 2 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 60 - f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 37 < f 206) (f 62) (f 37) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 62 - f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 37 < f 204) (f 208) (f 37) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 52 + f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 211 + f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 213 + f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 215 + f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 219 = f 217 + f 218 ∧ f 220 = |f 9| ∧ f 221 = f 219 + f 220 ∧ f 222 = |f 10| ∧ f 223 = f 221 + f 222 ∧ f 224 = |f 11| ∧ f 225 = f 223 + f 224 ∧ f 226 = |f 12| ∧ f 227 = f 225 + f 226 ∧ f 228 = |f 13| ∧ f 229 = f 227 + f 228 ∧ f 230 = |f 14| ∧ f 231 = f 229 + f 230 ∧ f 232 = |f 15| ∧ f 233 = f 231 + f 232 ∧ f 234 = |f 16| ∧ f 235 = f 233 + f 234 ∧ f 236 = |f 17| ∧ f 237 = f 235 + f 236 ∧ f 238 = |f 18| ∧ f 239 = f 237 + f 238 ∧ f 240 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 241 = f 240 - f 239 ∧ f 242 = sel (f 37 < f 241) (f 62) (f 37) ∧ f 243 = -f 7 ∧ True := (k8 E).1
theorem r219 (E : Eqs s u f) : f 219 = f 217 + f 218 := (S8 E).1
theorem r220 (E : Eqs s u f) : f 220 = |f 9| := (S8 E).2.1
theorem r221 (E : Eqs s u f) : f 221 = f 219 + f 220 := (S8 E).2.2.1
theorem r222 (E : Eqs s u f) : f 222 = |f 10| := (S8 E).2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = f 221 + f 222 := (S8 E).2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = |f 11| := (S8 E).2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 223 + f 224 := (S8 E).2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 12| := (S8 E).2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 225 + f 226 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = |f 13| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 227 + f 228 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = |f 14| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 229 + f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 231 + f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 233 + f 234 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 235 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 237 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 240 - f 239 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = sel (f 37 < f 241) (f 62) (f 37) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = -f 7 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 244 = sel (f 37 < f 243) (f 37) (f 242) ∧ f 245 = sel (f 37 < f 7) (f 37) (f 244) ∧ f 246 = sel (f 37 < f 245) (f 209) (f 37) ∧ f 247 = sel (f 37 < f 246) (f 51) (f 0) ∧ f 248 = sel (f 37 < f 246) (f 49) (f 1) ∧ f 249 = f 2 + f 60 ∧ f 250 = sel (f 37 < f 246) (f 249) (f 2) ∧ f 251 = |f 49| ∧ f 252 = f 61 - f 251 ∧ f 253 = sel (f 37 < f 252) (f 3) (f 62) ∧ f 254 = sel (f 37 < f 246) (f 253) (f 3) ∧ f 255 = sel (f 37 < f 246) (f 23) (f 4) ∧ f 256 = sel (f 37 < f 246) (f 40) (f 5) ∧ f 257 = f 40 * f 49 ∧ f 258 = f 49 * f 49 ∧ f 259 = f 15 * f 258 ∧ f 260 = f 257 + f 259 ∧ f 261 = sel (f 37 < f 246) (f 260) (f 6) ∧ f 262 = sel (f 37 < f 246) (f 37) (f 62) ∧ f 263 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 264 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 265 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 266 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 267 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 268 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := (k9 E).1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 37 < f 243) (f 37) (f 242) := (S9 E).1
theorem r245 (E : Eqs s u f) : f 245 = sel (f 37 < f 7) (f 37) (f 244) := (S9 E).2.1
theorem r246 (E : Eqs s u f) : f 246 = sel (f 37 < f 245) (f 209) (f 37) := (S9 E).2.2.1
theorem r247 (E : Eqs s u f) : f 247 = sel (f 37 < f 246) (f 51) (f 0) := (S9 E).2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = sel (f 37 < f 246) (f 49) (f 1) := (S9 E).2.2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = f 2 + f 60 := (S9 E).2.2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = sel (f 37 < f 246) (f 249) (f 2) := (S9 E).2.2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = |f 49| := (S9 E).2.2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = f 61 - f 251 := (S9 E).2.2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = sel (f 37 < f 252) (f 3) (f 62) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = sel (f 37 < f 246) (f 253) (f 3) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = sel (f 37 < f 246) (f 23) (f 4) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = sel (f 37 < f 246) (f 40) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = f 40 * f 49 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = f 49 * f 49 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = f 15 * f 258 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = f 257 + f 259 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = sel (f 37 < f 246) (f 260) (f 6) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = sel (f 37 < f 246) (f 37) (f 62) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 269 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 270 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 271 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a10 E
theorem r269 (E : Eqs s u f) : f 269 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S10 E).1
theorem r270 (E : Eqs s u f) : f 270 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).2.1
theorem r271 (E : Eqs s u f) : f 271 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S10 E).2.2.1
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
theorem n37 (E : Eqs s u f) : f 37 = (0:ℝ) := lit_of (r37 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1/20:ℝ) := lit_of (r61 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (1:ℝ) := lit_of (r62 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (5/2:ℝ) := lit_of (r63 E) (by norm_num)
theorem n64 (E : Eqs s u f) : f 64 = (-5/2:ℝ) := lit_of (r64 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (4:ℝ) := lit_of (r70 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (-4:ℝ) := lit_of (r71 E) (by norm_num)
theorem n81 (E : Eqs s u f) : f 81 = (1000:ℝ) := lit_of (r81 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (1/100:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (20:ℝ) := lit_of (r95 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (10:ℝ) := lit_of (r99 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (4000:ℝ) := lit_of (r103 E) (by norm_num)
theorem n107 (E : Eqs s u f) : f 107 = (3/1000:ℝ) := lit_of (r107 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (3/20:ℝ) := lit_of (r114 E) (by norm_num)
theorem n118 (E : Eqs s u f) : f 118 = (9/10:ℝ) := lit_of (r118 E) (by norm_num)
theorem n122 (E : Eqs s u f) : f 122 = (1/50:ℝ) := lit_of (r122 E) (by norm_num)
theorem n126 (E : Eqs s u f) : f 126 = (1/2:ℝ) := lit_of (r126 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (1/1000000:ℝ) := lit_of (r136 E) (by norm_num)
theorem n140 (E : Eqs s u f) : f 140 = (1/500:ℝ) := lit_of (r140 E) (by norm_num)
theorem n147 (E : Eqs s u f) : f 147 = (15:ℝ) := lit_of (r147 E) (by norm_num)
theorem n151 (E : Eqs s u f) : f 151 = (100:ℝ) := lit_of (r151 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (5000:ℝ) := lit_of (r155 E) (by norm_num)
theorem n159 (E : Eqs s u f) : f 159 = (1/100000:ℝ) := lit_of (r159 E) (by norm_num)
theorem n166 (E : Eqs s u f) : f 166 = (60:ℝ) := lit_of (r166 E) (by norm_num)
theorem n167 (E : Eqs s u f) : f 167 = (-60:ℝ) := lit_of (r167 E) (by norm_num)
theorem n240 (E : Eqs s u f) : f 240 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r240 E) (by norm_num)
theorem n263 (E : Eqs s u f) : f 263 = (5764607523034235/576460752303423488:ℝ) := lit_of (r263 E) (by norm_num)
theorem n264 (E : Eqs s u f) : f 264 = (3458764513820541/1152921504606846976:ℝ) := lit_of (r264 E) (by norm_num)
theorem n265 (E : Eqs s u f) : f 265 = (3602879701896397/72057594037927936:ℝ) := lit_of (r265 E) (by norm_num)
theorem n266 (E : Eqs s u f) : f 266 = (5404319552844595/36028797018963968:ℝ) := lit_of (r266 E) (by norm_num)
theorem n267 (E : Eqs s u f) : f 267 = (8106479329266893/9007199254740992:ℝ) := lit_of (r267 E) (by norm_num)
theorem n268 (E : Eqs s u f) : f 268 = (5764607523034235/288230376151711744:ℝ) := lit_of (r268 E) (by norm_num)
theorem n269 (E : Eqs s u f) : f 269 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r269 E) (by norm_num)
theorem n270 (E : Eqs s u f) : f 270 = (1152921504606847/576460752303423488:ℝ) := lit_of (r270 E) (by norm_num)
theorem n271 (E : Eqs s u f) : f 271 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r271 E) (by norm_num)
def P66 (f : ℕ → ℝ) : Prop := (f 37 < f 65)
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_if (r66 E) (n62 E) (n37 E) Iff.rfl
def P67 (f : ℕ → ℝ) : Prop := ¬P66 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_not (r67 E) (n62 E) (b66 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 68) ∧ P67 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n37 E) (b67 E)
def P73 (f : ℕ → ℝ) : Prop := (f 37 < f 72)
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_if (r73 E) (n62 E) (n37 E) Iff.rfl
def P74 (f : ℕ → ℝ) : Prop := ¬P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_not (r74 E) (n62 E) (b73 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 75) ∧ P74 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n37 E) (b74 E)
def P77 (f : ℕ → ℝ) : Prop := P69 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n37 E) rfl).trans (says_pos (b69 E))) (b76 E) (n37 E)
def P79 (f : ℕ → ℝ) : Prop := (f 37 < f 78)
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_if (r79 E) (n62 E) (n37 E) Iff.rfl
def P80 (f : ℕ → ℝ) : Prop := ¬P79 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_not (r80 E) (n62 E) (b79 E)
def P83 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 82) ∧ P80 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_and_not (r83 E) Iff.rfl (n37 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := P77 f ∧ P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and (r84 E) ((gt_zero (n37 E) rfl).trans (says_pos (b77 E))) (b83 E) (n37 E)
def P86 (f : ℕ → ℝ) : Prop := (f 37 < f 85)
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_if (r86 E) (n62 E) (n37 E) Iff.rfl
def P87 (f : ℕ → ℝ) : Prop := ¬P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_not (r87 E) (n62 E) (b86 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 88) ∧ P87 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n37 E) (b87 E)
def P90 (f : ℕ → ℝ) : Prop := P84 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n37 E) rfl).trans (says_pos (b84 E))) (b89 E) (n37 E)
def P93 (f : ℕ → ℝ) : Prop := (f 37 < f 92)
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_if (r93 E) (n62 E) (n37 E) Iff.rfl
def P94 (f : ℕ → ℝ) : Prop := ¬P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_not (r94 E) (n62 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 96) ∧ P94 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n37 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := P90 f ∧ P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and (r98 E) ((gt_zero (n37 E) rfl).trans (says_pos (b90 E))) (b97 E) (n37 E)
def P101 (f : ℕ → ℝ) : Prop := (f 37 < f 100)
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_if (r101 E) (n62 E) (n37 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_not (r102 E) (n62 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 104) ∧ P102 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n37 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := P98 f ∧ P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and (r106 E) ((gt_zero (n37 E) rfl).trans (says_pos (b98 E))) (b105 E) (n37 E)
def P109 (f : ℕ → ℝ) : Prop := (f 37 < f 108)
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_if (r109 E) (n62 E) (n37 E) Iff.rfl
def P110 (f : ℕ → ℝ) : Prop := ¬P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_not (r110 E) (n62 E) (b109 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 111) ∧ P110 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n37 E) (b110 E)
def P113 (f : ℕ → ℝ) : Prop := P106 f ∧ P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and (r113 E) ((gt_zero (n37 E) rfl).trans (says_pos (b106 E))) (b112 E) (n37 E)
def P116 (f : ℕ → ℝ) : Prop := (f 37 < f 115)
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_if (r116 E) (n62 E) (n37 E) Iff.rfl
def P117 (f : ℕ → ℝ) : Prop := ¬P116 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_not (r117 E) (n62 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 119) ∧ P117 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and_not (r120 E) Iff.rfl (n37 E) (b117 E)
def P121 (f : ℕ → ℝ) : Prop := P113 f ∧ P120 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and (r121 E) ((gt_zero (n37 E) rfl).trans (says_pos (b113 E))) (b120 E) (n37 E)
def P124 (f : ℕ → ℝ) : Prop := (f 37 < f 123)
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_if (r124 E) (n62 E) (n37 E) Iff.rfl
def P125 (f : ℕ → ℝ) : Prop := ¬P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_not (r125 E) (n62 E) (b124 E)
def P128 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 127) ∧ P125 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and_not (r128 E) Iff.rfl (n37 E) (b125 E)
def P129 (f : ℕ → ℝ) : Prop := P121 f ∧ P128 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_and (r129 E) ((gt_zero (n37 E) rfl).trans (says_pos (b121 E))) (b128 E) (n37 E)
def P131 (f : ℕ → ℝ) : Prop := (f 37 < f 130)
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_if (r131 E) (n62 E) (n37 E) Iff.rfl
def P132 (f : ℕ → ℝ) : Prop := ¬P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_not (r132 E) (n62 E) (b131 E)
def P134 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 133) ∧ P132 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and_not (r134 E) Iff.rfl (n37 E) (b132 E)
def P135 (f : ℕ → ℝ) : Prop := P129 f ∧ P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and (r135 E) ((gt_zero (n37 E) rfl).trans (says_pos (b129 E))) (b134 E) (n37 E)
def P138 (f : ℕ → ℝ) : Prop := (f 37 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n62 E) (n37 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n62 E) (b138 E)
def P142 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 141) ∧ P139 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and_not (r142 E) Iff.rfl (n37 E) (b139 E)
def P143 (f : ℕ → ℝ) : Prop := P135 f ∧ P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and (r143 E) ((gt_zero (n37 E) rfl).trans (says_pos (b135 E))) (b142 E) (n37 E)
def P145 (f : ℕ → ℝ) : Prop := (f 37 < f 144)
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_if (r145 E) (n62 E) (n37 E) Iff.rfl
def P146 (f : ℕ → ℝ) : Prop := ¬P145 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_not (r146 E) (n62 E) (b145 E)
def P149 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 148) ∧ P146 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and_not (r149 E) Iff.rfl (n37 E) (b146 E)
def P150 (f : ℕ → ℝ) : Prop := P143 f ∧ P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n37 E) rfl).trans (says_pos (b143 E))) (b149 E) (n37 E)
def P153 (f : ℕ → ℝ) : Prop := (f 37 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n62 E) (n37 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n62 E) (b153 E)
def P157 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 156) ∧ P154 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and_not (r157 E) Iff.rfl (n37 E) (b154 E)
def P158 (f : ℕ → ℝ) : Prop := P150 f ∧ P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and (r158 E) ((gt_zero (n37 E) rfl).trans (says_pos (b150 E))) (b157 E) (n37 E)
def P161 (f : ℕ → ℝ) : Prop := (f 37 < f 160)
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_if (r161 E) (n62 E) (n37 E) Iff.rfl
def P162 (f : ℕ → ℝ) : Prop := ¬P161 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_not (r162 E) (n62 E) (b161 E)
def P164 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 163) ∧ P162 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and_not (r164 E) Iff.rfl (n37 E) (b162 E)
def P165 (f : ℕ → ℝ) : Prop := P158 f ∧ P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_and (r165 E) ((gt_zero (n37 E) rfl).trans (says_pos (b158 E))) (b164 E) (n37 E)
def P169 (f : ℕ → ℝ) : Prop := (f 37 < f 168)
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_if (r169 E) (n62 E) (n37 E) Iff.rfl
def P170 (f : ℕ → ℝ) : Prop := ¬P169 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_not (r170 E) (n62 E) (b169 E)
def P172 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 171) ∧ P170 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_and_not (r172 E) Iff.rfl (n37 E) (b170 E)
def P173 (f : ℕ → ℝ) : Prop := P165 f ∧ P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_and (r173 E) ((gt_zero (n37 E) rfl).trans (says_pos (b165 E))) (b172 E) (n37 E)
def P176 (f : ℕ → ℝ) : Prop := (f 37 < f 175)
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_if (r176 E) (n62 E) (n37 E) Iff.rfl
def P177 (f : ℕ → ℝ) : Prop := ¬P176 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_not (r177 E) (n62 E) (b176 E)
def P178 (f : ℕ → ℝ) : Prop := P173 f ∧ P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_and (r178 E) ((gt_zero (n37 E) rfl).trans (says_pos (b173 E))) (b177 E) (n37 E)
def P186 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 185) ∧ P178 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_and_not (r186 E) Iff.rfl (n37 E) (b178 E)
def P188 (f : ℕ → ℝ) : Prop := (f 37 < f 187)
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_if (r188 E) (n62 E) (n37 E) Iff.rfl
def P189 (f : ℕ → ℝ) : Prop := ¬P188 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_not (r189 E) (n62 E) (b188 E)
def P190 (f : ℕ → ℝ) : Prop := P186 f ∧ P189 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_and (r190 E) ((gt_zero (n37 E) rfl).trans (says_pos (b186 E))) (b189 E) (n37 E)
def P193 (f : ℕ → ℝ) : Prop := (f 37 < f 192)
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_if (r193 E) (n62 E) (n37 E) Iff.rfl
def P194 (f : ℕ → ℝ) : Prop := ¬P193 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_not (r194 E) (n62 E) (b193 E)
def P195 (f : ℕ → ℝ) : Prop := P190 f ∧ P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and (r195 E) ((gt_zero (n37 E) rfl).trans (says_pos (b190 E))) (b194 E) (n37 E)
def P197 (f : ℕ → ℝ) : Prop := (f 37 < f 196)
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_if (r197 E) (n62 E) (n37 E) Iff.rfl
def P198 (f : ℕ → ℝ) : Prop := ¬P197 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_not (r198 E) (n62 E) (b197 E)
def P199 (f : ℕ → ℝ) : Prop := P195 f ∧ P198 f
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_and (r199 E) ((gt_zero (n37 E) rfl).trans (says_pos (b195 E))) (b198 E) (n37 E)
def P202 (f : ℕ → ℝ) : Prop := (f 37 < f 201)
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_if (r202 E) (n62 E) (n37 E) Iff.rfl
def P203 (f : ℕ → ℝ) : Prop := ¬P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_not (r203 E) (n62 E) (b202 E)
def P204 (f : ℕ → ℝ) : Prop := P199 f ∧ P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and (r204 E) ((gt_zero (n37 E) rfl).trans (says_pos (b199 E))) (b203 E) (n37 E)
def P207 (f : ℕ → ℝ) : Prop := (f 37 < f 206)
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_if (r207 E) (n62 E) (n37 E) Iff.rfl
def P208 (f : ℕ → ℝ) : Prop := ¬P207 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_not (r208 E) (n62 E) (b207 E)
def P209 (f : ℕ → ℝ) : Prop := P204 f ∧ P208 f
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_and (r209 E) ((gt_zero (n37 E) rfl).trans (says_pos (b204 E))) (b208 E) (n37 E)
def P242 (f : ℕ → ℝ) : Prop := (f 37 < f 241)
theorem b242 (E : Eqs s u f) : Says (f 242) (P242 f) := says_if (r242 E) (n62 E) (n37 E) Iff.rfl
def P244 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 243) ∧ P242 f
theorem b244 (E : Eqs s u f) : Says (f 244) (P244 f) := says_and_not (r244 E) Iff.rfl (n37 E) (b242 E)
def P245 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 7) ∧ P244 f
theorem b245 (E : Eqs s u f) : Says (f 245) (P245 f) := says_and_not (r245 E) Iff.rfl (n37 E) (b244 E)
def P246 (f : ℕ → ℝ) : Prop := P245 f ∧ P209 f
theorem b246 (E : Eqs s u f) : Says (f 246) (P246 f) := says_and (r246 E) ((gt_zero (n37 E) rfl).trans (says_pos (b245 E))) (b209 E) (n37 E)
def P262 (f : ℕ → ℝ) : Prop := ¬P246 f
theorem b262 (E : Eqs s u f) : Says (f 262) (P262 f) := says_unless (r262 E) (n37 E) (n62 E) ((gt_zero (n37 E) rfl).trans (says_pos (b246 E)))
noncomputable def p65 (s u : ℕ → ℝ) : ℝ := ((-5/2:ℝ) - (s 0))
theorem t65 (E : Eqs s u f) : f 65 = (p65 s u) := (sub_of (r65 E) (n64 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 37 < f 65) ↔ ((-5/2:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (t65 E)))
theorem g1 (E : Eqs s u f) : ¬(f 37 < f 68) ↔ ((s 0) ≤ (5/2:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r68 E) (l0 E) (n63 E))))
noncomputable def p72 (s u : ℕ → ℝ) : ℝ := ((-4:ℝ) - (s 1))
theorem t72 (E : Eqs s u f) : f 72 = (p72 s u) := (sub_of (r72 E) (n71 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 37 < f 72) ↔ ((-4:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (t72 E)))
theorem g3 (E : Eqs s u f) : ¬(f 37 < f 75) ↔ ((s 1) ≤ (4:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r75 E) (l1 E) (n70 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 37 < f 78) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((neg_of (r78 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 37 < f 82) ↔ ((s 2) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r82 E) (l2 E) (n81 E))))
theorem g6 (E : Eqs s u f) : ¬(f 37 < f 85) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((neg_of (r85 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 37 < f 88) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r88 E) (l3 E) (n62 E))))
theorem g8 (E : Eqs s u f) : ¬(f 37 < f 92) ↔ ((1/100:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r92 E) (n91 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 37 < f 96) ↔ ((u 0) ≤ (20:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r96 E) (l8 E) (n95 E))))
theorem g10 (E : Eqs s u f) : ¬(f 37 < f 100) ↔ ((10:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r100 E) (n99 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 37 < f 104) ↔ ((u 1) ≤ (4000:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r104 E) (l9 E) (n103 E))))
theorem g12 (E : Eqs s u f) : ¬(f 37 < f 108) ↔ ((3/1000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r108 E) (n107 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 37 < f 111) ↔ ((u 2) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r111 E) (l10 E) (n61 E))))
theorem g14 (E : Eqs s u f) : ¬(f 37 < f 115) ↔ ((3/20:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r115 E) (n114 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 37 < f 119) ↔ ((u 3) ≤ (9/10:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r119 E) (l11 E) (n118 E))))
theorem g16 (E : Eqs s u f) : ¬(f 37 < f 123) ↔ ((1/50:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r123 E) (n122 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 37 < f 127) ↔ ((u 4) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r127 E) (l12 E) (n126 E))))
theorem g18 (E : Eqs s u f) : ¬(f 37 < f 130) ↔ ((1/20:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r130 E) (n61 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 37 < f 133) ↔ ((u 5) ≤ (20:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r133 E) (l13 E) (n95 E))))
theorem g20 (E : Eqs s u f) : ¬(f 37 < f 137) ↔ ((1/1000000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r137 E) (n136 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 37 < f 141) ↔ ((u 6) ≤ (1/500:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r141 E) (l14 E) (n140 E))))
theorem g22 (E : Eqs s u f) : ¬(f 37 < f 144) ↔ ((1/100:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r144 E) (n91 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 37 < f 148) ↔ ((u 7) ≤ (15:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r148 E) (l15 E) (n147 E))))
theorem g24 (E : Eqs s u f) : ¬(f 37 < f 152) ↔ ((100:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r152 E) (n151 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 37 < f 156) ↔ ((u 8) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r156 E) (l16 E) (n155 E))))
theorem g26 (E : Eqs s u f) : ¬(f 37 < f 160) ↔ ((1/100000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r160 E) (n159 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 37 < f 163) ↔ ((u 9) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r163 E) (l17 E) (n61 E))))
theorem g28 (E : Eqs s u f) : ¬(f 37 < f 168) ↔ ((-60:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r168 E) (n167 E) (l18 E))))
theorem g29 (E : Eqs s u f) : ¬(f 37 < f 171) ↔ ((u 10) ≤ (60:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r171 E) (l18 E) (n166 E))))
theorem g30 (E : Eqs s u f) : ¬(f 37 < f 243) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((neg_of (r243 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 37 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem e2 (x0 x1 x2 x3 : ℝ) : (x0 + ((x1 * x2) * ((x1 + x3)⁻¹))) = (x0 + ((x2 * x1) / (x3 + x1))) := by field_identity
theorem t23 (E : Eqs s u f) : f 23 = (c0 s u) := ((add_of (r23 E) (l11 E) (mul_of (r22 E) (mul_of (r19 E) (l2 E) (l12 E)) (rcp_of (r21 E) (add_of (r20 E) (l2 E) (l13 E))))).trans (e2 (u 3) (s 2) (u 4) (u 5)))
theorem e3 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x2 * x1) * x0) := by field_identity
theorem t25 (E : Eqs s u f) : f 25 = (c1 s u) := ((mul_of (r25 E) (l10 E) (mul_of (r24 E) (l9 E) (t23 E))).trans (e3 (u 2) (u 1) (c0 s u)))
noncomputable def p26 (s u : ℕ → ℝ) : ℝ := (-(c1 s u))
theorem t26 (E : Eqs s u f) : f 26 = (p26 s u) := (neg_of (r26 E) (t25 E))
theorem e4 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x2 * x3)) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c2 s u) := ((add_of (r29 E) (mul_of (r27 E) (l1 E) (l8 E)) (mul_of (r28 E) (l17 E) (l18 E))).trans (e4 (s 1) (u 0) (u 9) (u 10)))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) * ((x2 + (x3 * (x4 + x0)))⁻¹)) = ((x0 * x1) / (x2 + (x3 * (x4 + x0)))) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c3 s u) := ((mul_of (r35 E) (mul_of (r30 E) (l16 E) (t29 E)) (rcp_of (r34 E) (add_of (r33 E) (l8 E) (mul_of (r32 E) (l17 E) (add_of (r31 E) (l15 E) (l16 E)))))).trans (e5 (u 8) (c2 s u) (u 0) (u 9) (u 7)))
theorem t38 (E : Eqs s u f) : f 38 = (max (-(c1 s u)) (c3 s u)) := ((max_sel (r38 E) (n37 E) (sub_of (r36 E) (t26 E) (t35 E)) (t26 E) (t35 E)))
theorem t40 (E : Eqs s u f) : f 40 = (c4 s u) := ((min_sel (r40 E) (n37 E) (sub_of (r39 E) (t25 E) (t38 E)) (t38 E) (t25 E)))
theorem e6 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 - x1) - (x2 * x3)) * ((x4 + (x3 * x5))⁻¹)) = (((x0 - x1) - (x3 * x2)) / (x4 + (x5 * x3))) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c5 s u) := ((mul_of (r47 E) (sub_of (r43 E) (sub_of (r41 E) (l18 E) (t40 E)) (mul_of (r42 E) (l1 E) (l15 E))) (rcp_of (r46 E) (add_of (r45 E) (l8 E) (mul_of (r44 E) (l15 E) (l17 E))))).trans (e6 (u 10) (c4 s u) (s 1) (u 7) (u 0) (u 9)))
noncomputable def p48 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c5 s u))
theorem t48 (E : Eqs s u f) : f 48 = (p48 s u) := (mul_of (r48 E) (l17 E) (t47 E))
theorem t49 (E : Eqs s u f) : f 49 = (c6 s u) := (add_of (r49 E) (l1 E) (t48 E))
theorem e7 (x0 x1 : ℝ) : (-(x0 * x1)) = ((0:ℝ) - (x0 * x1)) := by field_identity
theorem g32 (E : Eqs s u f) : ¬(f 37 < f 175) ↔ ((0:ℝ) ≤ ((s 1) * (c6 s u))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((neg_of (r175 E) (mul_of (r174 E) (l1 E) (t49 E))).trans (e7 (s 1) (c6 s u)))))
theorem e8 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 * ((x1 * (x2 * x2)) * (x3 * x3))) - (x4 * x5)) = (((((x2 ^ 2) * x1) * (x3 ^ 2)) * x0) - (x4 * x5)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 37 < f 185) ↔ ((((((u 9) ^ 2) * (u 1)) * ((u 2) ^ 2)) * (u 4)) ≤ ((u 0) * (u 6))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((sub_of (r185 E) (mul_of (r183 E) (l12 E) (mul_of (r182 E) (mul_of (r180 E) (l9 E) (mul_of (r179 E) (l17 E) (l17 E))) (mul_of (r181 E) (l10 E) (l10 E)))) (mul_of (r184 E) (l8 E) (l14 E))).trans (e8 (u 4) (u 1) (u 9) (u 2) (u 0) (u 6)))))
noncomputable def p50 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c6 s u))
theorem t50 (E : Eqs s u f) : f 50 = (p50 s u) := (mul_of (r50 E) (l17 E) (t49 E))
theorem g34 (E : Eqs s u f) : ¬(f 37 < f 187) ↔ (((-5/2:ℝ) - (s 0)) ≤ ((u 9) * (c7 s u))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r187 E) (t65 E) (t50 E))))
theorem g35 (E : Eqs s u f) : ¬(f 37 < f 192) ↔ (((u 9) * (c7 s u)) ≤ ((5/2:ℝ) - (s 0))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r192 E) (t50 E) (sub_of (r191 E) (n63 E) (l0 E)))))
theorem g36 (E : Eqs s u f) : ¬(f 37 < f 196) ↔ (((-4:ℝ) - (s 1)) ≤ ((u 9) * (c5 s u))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r196 E) (t72 E) (t48 E))))
theorem g37 (E : Eqs s u f) : ¬(f 37 < f 201) ↔ (((u 9) * (c5 s u)) ≤ ((4:ℝ) - (s 1))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r201 E) (t48 E) (sub_of (r200 E) (n70 E) (l1 E)))))
theorem t52 (E : Eqs s u f) : f 52 = (abs (s 1)) := (abs_of (r52 E) (l1 E))
theorem e9 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t53 (E : Eqs s u f) : f 53 = (c8 s u) := ((mul_of (r53 E) (l10 E) (t52 E)).trans (e9 (u 2) (abs (s 1))))
theorem e10 (x0 x1 x2 x3 : ℝ) : ((x0 - (x1 * x2)) * ((x0 + (x3 * x2))⁻¹)) = ((x0 - (x2 * x1)) / (x0 + (x3 * x2))) := by field_identity
theorem t59 (E : Eqs s u f) : f 59 = (c9 s u) := ((mul_of (r59 E) (sub_of (r55 E) (l14 E) (mul_of (r54 E) (l2 E) (t53 E))) (rcp_of (r58 E) (add_of (r57 E) (l14 E) (mul_of (r56 E) (l17 E) (t53 E))))).trans (e10 (u 6) (s 2) (c8 s u) (u 9)))
noncomputable def p60 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c9 s u))
theorem t60 (E : Eqs s u f) : f 60 = (p60 s u) := (mul_of (r60 E) (l17 E) (t59 E))
theorem g38 (E : Eqs s u f) : ¬(f 37 < f 206) ↔ (((u 9) * (c9 s u)) ≤ ((1000:ℝ) - (s 2))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r206 E) (t60 E) (sub_of (r205 E) (n81 E) (l2 E)))))
theorem m52 (E : Eqs s u f) (h : Valid s u) : f 52 ≤ (4:ℝ) := abs_le_of (r52 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (5/2:ℝ) := abs_le_of (r210 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (13/2:ℝ) := add_bound (r211 E) (m52 E h) (m210 E h) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (1000:ℝ) := abs_le_of (r212 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (2013/2:ℝ) := add_bound (r213 E) (m211 E h) (m212 E h) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (1:ℝ) := abs_le_of (r214 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (2015/2:ℝ) := add_bound (r215 E) (m213 E h) (m214 E h) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (0:ℝ) := abs_le_of (r216 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (2015/2:ℝ) := add_bound (r217 E) (m215 E h) (m216 E h) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (20:ℝ) := abs_le_of (r218 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (2055/2:ℝ) := add_bound (r219 E) (m217 E h) (m218 E h) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (4000:ℝ) := abs_le_of (r220 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (10055/2:ℝ) := add_bound (r221 E) (m219 E h) (m220 E h) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (1/20:ℝ) := abs_le_of (r222 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (100551/20:ℝ) := add_bound (r223 E) (m221 E h) (m222 E h) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (9/10:ℝ) := abs_le_of (r224 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (100569/20:ℝ) := add_bound (r225 E) (m223 E h) (m224 E h) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (1/2:ℝ) := abs_le_of (r226 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (100579/20:ℝ) := add_bound (r227 E) (m225 E h) (m226 E h) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (20:ℝ) := abs_le_of (r228 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (100979/20:ℝ) := add_bound (r229 E) (m227 E h) (m228 E h) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (1/500:ℝ) := abs_le_of (r230 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (631119/125:ℝ) := add_bound (r231 E) (m229 E h) (m230 E h) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (15:ℝ) := abs_le_of (r232 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (632994/125:ℝ) := add_bound (r233 E) (m231 E h) (m232 E h) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (5000:ℝ) := abs_le_of (r234 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (1257994/125:ℝ) := add_bound (r235 E) (m233 E h) (m234 E h) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (1/20:ℝ) := abs_le_of (r236 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (5032001/500:ℝ) := add_bound (r237 E) (m235 E h) (m236 E h) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (60:ℝ) := abs_le_of (r238 E) (l18 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (5062001/500:ℝ) := add_bound (r239 E) (m237 E h) (m238 E h) (by norm_num)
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
  have q14 := q12.1
  have q15 := q12.2
  have q16 := q14.1
  have q17 := q14.2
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
  have q48 := q46.1
  have q49 := q46.2
  have q50 := q47.1
  have q51 := q47.2
  have q52 := q45.1
  have q53 := q45.2
  have q54 := q43.1
  have q55 := q43.2
  have q56 := q41.1
  have q57 := q41.2
  have q58 := q39.1
  have q59 := q39.2
  have q60 := q37.1
  have q61 := q37.2
  have q62 := q35.1
  have q63 := q35.2
  have q64 := q33.1
  have q65 := q33.2
  have q66 := q31.1
  have q67 := q31.2
  have q68 := q29.1
  have q69 := q29.2
  have q70 := q27.1
  have q71 := q27.2
  have q72 := q25.1
  have q73 := q25.2
  have q74 := q23.1
  have q75 := q23.2
  have q76 := q21.1
  have q77 := q21.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q49) (And.intro ((g1 E).1 q48) (And.intro ((g2 E).1 q51) (And.intro ((g3 E).1 q50) (And.intro ((g4 E).1 q53) (And.intro ((g5 E).1 q52) (And.intro ((g6 E).1 q55) ((g7 E).1 q54)))))))) (And.intro (And.intro ((g8 E).1 q57) (And.intro ((g9 E).1 q56) (And.intro ((g10 E).1 q59) (And.intro ((g11 E).1 q58) (And.intro ((g12 E).1 q61) (And.intro ((g13 E).1 q60) (And.intro ((g14 E).1 q63) ((g15 E).1 q62)))))))) (And.intro (And.intro ((g16 E).1 q65) (And.intro ((g17 E).1 q64) (And.intro ((g18 E).1 q67) (And.intro ((g19 E).1 q66) (And.intro ((g20 E).1 q69) (And.intro ((g21 E).1 q68) (And.intro ((g22 E).1 q71) ((g23 E).1 q70)))))))) (And.intro ((g24 E).1 q73) (And.intro ((g25 E).1 q72) (And.intro ((g26 E).1 q75) (And.intro ((g27 E).1 q74) (And.intro ((g28 E).1 q77) ((g29 E).1 q76))))))))) (And.intro (And.intro ((g30 E).1 q4) (And.intro ((g31 E).1 q2) (And.intro ((g32 E).1 q19) (And.intro ((g33 E).1 q16) (And.intro ((g34 E).1 q15) (And.intro ((g35 E).1 q13) (And.intro ((g36 E).1 q11) ((g37 E).1 q9)))))))) ((g38 E).1 q7)))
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
  have v105 : P105 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v106 : P106 f := And.intro v98 v105
  have v112 : P112 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v113 : P113 f := And.intro v106 v112
  have v120 : P120 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v121 : P121 f := And.intro v113 v120
  have v128 : P128 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v129 : P129 f := And.intro v121 v128
  have v134 : P134 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v135 : P135 f := And.intro v129 v134
  have v142 : P142 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v143 : P143 f := And.intro v135 v142
  have v149 : P149 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v150 : P150 f := And.intro v143 v149
  have v157 : P157 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v158 : P158 f := And.intro v150 v157
  have v164 : P164 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v165 : P165 f := And.intro v158 v164
  have v172 : P172 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v173 : P173 f := And.intro v165 v172
  have v178 : P178 f := And.intro v173 ((g32 E).2 h.2.1.2.2.1)
  have v186 : P186 f := And.intro ((g33 E).2 h.2.1.2.2.2.1) v178
  have v190 : P190 f := And.intro v186 ((g34 E).2 h.2.1.2.2.2.2.1)
  have v195 : P195 f := And.intro v190 ((g35 E).2 h.2.1.2.2.2.2.2.1)
  have v199 : P199 f := And.intro v195 ((g36 E).2 h.2.1.2.2.2.2.2.2.1)
  have v204 : P204 f := And.intro v199 ((g37 E).2 h.2.1.2.2.2.2.2.2.2)
  have v209 : P209 f := And.intro v204 ((g38 E).2 h.2.2)
  have v244 : P244 f := And.intro ((g30 E).2 h.2.1.1) ((gt_zero (n37 E) rfl).2 (fits (r241 E) (n240 E) (m239 E h) (by norm_num)))
  have v245 : P245 f := And.intro ((g31 E).2 h.2.1.2.1) v244
  have v246 : P246 f := And.intro v245 v209
  exact v246
theorem valid (E : Eqs s u f) : f 37 < f 246 ↔ Valid s u :=
  ((gt_zero (n37 E) rfl).trans (says_pos (b246 E))).trans ⟨back E, forth E⟩
theorem t51 (E : Eqs s u f) : f 51 = (c10 s u) := (add_of (r51 E) (l0 E) (t50 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 247 = (c10 s u) := (pick_yes (r247 E) (valid E) h).trans (t51 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 247 = (s 0) := (pick_no (r247 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 248 = (c11 s u) := (pick_yes (r248 E) (valid E) h).trans (t49 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 248 = (s 1) := (pick_no (r248 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t249 (E : Eqs s u f) : f 249 = (c12 s u) := (add_of (r249 E) (l2 E) (t60 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 250 = (c12 s u) := (pick_yes (r250 E) (valid E) h).trans (t249 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 250 = (s 2) := (pick_no (r250 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t251 (E : Eqs s u f) : f 251 = (abs (c11 s u)) := (abs_of (r251 E) (t49 E))
theorem t253 (E : Eqs s u f) : f 253 = (c16 s u) := (unless_of (r253 E) ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r252 E) (n61 E) (t251 E)))) (l3 E) (n62 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 254 = (c16 s u) := (pick_yes (r254 E) (valid E) h).trans (t253 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 254 = (s 3) := (pick_no (r254 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 255 = (c13 s u) := (pick_yes (r255 E) (valid E) h).trans (t23 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 255 = (s 4) := (pick_no (r255 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 256 = (c14 s u) := (pick_yes (r256 E) (valid E) h).trans (t40 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 256 = (s 5) := (pick_no (r256 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e11 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t260 (E : Eqs s u f) : f 260 = (c15 s u) := ((add_of (r260 E) (mul_of (r257 E) (t40 E) (t49 E)) (mul_of (r259 E) (l15 E) (mul_of (r258 E) (t49 E) (t49 E)))).trans (e11 (c4 s u) (c6 s u) (u 7)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 261 = (c15 s u) := (pick_yes (r261 E) (valid E) h).trans (t260 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 261 = (s 6) := (pick_no (r261 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 262 = (0:ℝ) := (pick_yes (r262 E) (valid E) h).trans (n37 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 262 = (1:ℝ) := (pick_no (r262 E) (valid E) h).trans (n62 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 7573729085912589854489055714806919142501737673520692273810016597673271552294518784 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 3499996822337315313232782351551668089721106020870026111473926352486223561883648 k = true → prog.defR s u k := closed_sound (C := 3499996822337315313232782351551668089721106020870026111473926352486223561883648) (K := []) (N := [20, 33, 45, 57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r20 (eqs s u)) (l2 (eqs s u)) (l13 (eqs s u))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) h.1.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.2.2.1)))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l8 (eqs s u)) (mul_of (r32 (eqs s u)) (l17 (eqs s u)) (add_of (r31 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) h.1.2.2.2.1)))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l8 (eqs s u)) (mul_of (r44 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1))))) (And.intro (ne_of (add_of (r57 (eqs s u)) (l14 (eqs s u)) (mul_of (r56 (eqs s u)) (l17 (eqs s u)) (t53 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.2.2.1.2.2.2.2.1) (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1)) (show (0:ℝ) ≤ (c8 s u) from (mul_nonneg (abs_nonneg (s 1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/1000:ℝ)) h.1.2.1.2.2.2.2.1)))))))) trivial)))) trivial
theorem d178 (s u : ℕ → ℝ) : prog.defR s u 178 := (defR_ite (k := 159) (c := .gt) (a := 173) (b := 37) (x := 177) (y := 37) wf (by decide +kernel) (by decide +kernel) (dU s u 173 (by decide +kernel) (by decide +kernel)) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 359178642390442701177737584488353719523453900095488000) (K := []) (N := [20, 33, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r20 (eqs s u)) (l2 (eqs s u)) (l13 (eqs s u))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l8 (eqs s u)) (mul_of (r32 (eqs s u)) (l17 (eqs s u)) (add_of (r31 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l8 (eqs s u)) (mul_of (r44 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.2.2)))))) trivial))) trivial 177 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d186 (s u : ℕ → ℝ) : prog.defR s u 186 := (defR_ite (k := 167) (c := .gt) (a := 185) (b := 37) (x := 37) (y := 178) wf (by decide +kernel) (by decide +kernel) (dU s u 185 (by decide +kernel) (by decide +kernel)) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))) (fun t0 => (d178 s u)))
theorem d190 (s u : ℕ → ℝ) : prog.defR s u 190 := (defR_ite (k := 171) (c := .gt) (a := 186) (b := 37) (x := 189) (y := 37) wf (by decide +kernel) (by decide +kernel) (d186 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1373116004615836417089078936326677028582344423515876753408) (K := []) (N := [20, 33, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r20 (eqs s u)) (l2 (eqs s u)) (l13 (eqs s u))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.1.1.1.1.2.2))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l8 (eqs s u)) (mul_of (r32 (eqs s u)) (l17 (eqs s u)) (add_of (r31 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l8 (eqs s u)) (mul_of (r44 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.1.2.2)))))) trivial))) trivial 189 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d195 (s u : ℕ → ℝ) : prog.defR s u 195 := (defR_ite (k := 176) (c := .gt) (a := 190) (b := 37) (x := 194) (y := 37) wf (by decide +kernel) (by decide +kernel) (d190 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 47078263015400105728768420674057498120781503143335354171392) (K := []) (N := [20, 33, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r20 (eqs s u)) (l2 (eqs s u)) (l13 (eqs s u))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l8 (eqs s u)) (mul_of (r32 (eqs s u)) (l17 (eqs s u)) (add_of (r31 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l8 (eqs s u)) (mul_of (r44 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.1.2.2)))))) trivial))) trivial 194 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d199 (s u : ℕ → ℝ) : prog.defR s u 199 := (defR_ite (k := 180) (c := .gt) (a := 195) (b := 37) (x := 198) (y := 37) wf (by decide +kernel) (by decide +kernel) (d195 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 703035394363308245549608415399258638610551971753244713549824) (K := []) (N := [20, 33, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r20 (eqs s u)) (l2 (eqs s u)) (l13 (eqs s u))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l8 (eqs s u)) (mul_of (r32 (eqs s u)) (l17 (eqs s u)) (add_of (r31 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l8 (eqs s u)) (mul_of (r44 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.1.2.2)))))) trivial))) trivial 198 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d204 (s u : ℕ → ℝ) : prog.defR s u 204 := (defR_ite (k := 185) (c := .gt) (a := 199) (b := 37) (x := 203) (y := 37) wf (by decide +kernel) (by decide +kernel) (d199 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 24104070663884854133129431385117439037834230110611578321108992) (K := []) (N := [20, 33, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r20 (eqs s u)) (l2 (eqs s u)) (l13 (eqs s u))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g4 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.2.2))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l8 (eqs s u)) (mul_of (r32 (eqs s u)) (l17 (eqs s u)) (add_of (r31 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l8 (eqs s u)) (mul_of (r44 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)))))) trivial))) trivial 203 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d209 (s u : ℕ → ℝ) : prog.defR s u 209 := (defR_ite (k := 190) (c := .gt) (a := 204) (b := 37) (x := 208) (y := 37) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 771330261244315332260141804323758049213075295567995384746737664) (K := []) (N := [57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r57 (eqs s u)) (l14 (eqs s u)) (mul_of (r56 (eqs s u)) (l17 (eqs s u)) (t53 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.1.2.2)) (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.2.1.1.2.2))) (show (0:ℝ) ≤ (c8 s u) from (mul_nonneg (abs_nonneg (s 1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b204 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.1.1.1.1.1.2.2))))))))) trivial) trivial 208 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d246 (s u : ℕ → ℝ) : prog.defR s u 246 := (defR_ite (k := 227) (c := .gt) (a := 245) (b := 37) (x := 209) (y := 37) wf (by decide +kernel) (by decide +kernel) (dU s u 245 (by decide +kernel) (by decide +kernel)) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (d209 s u)) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 51 := dV h 51 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 228) (c := .gt) (a := 246) (b := 37) (x := 51) (y := 0) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 49 := dV h 49 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 229) (c := .gt) (a := 246) (b := 37) (x := 49) (y := 1) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 249 := dV h 249 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 231) (c := .gt) (a := 246) (b := 37) (x := 249) (y := 2) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 253 := dV h 253 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 235) (c := .gt) (a := 246) (b := 37) (x := 253) (y := 3) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 23 := dV h 23 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 236) (c := .gt) (a := 246) (b := 37) (x := 23) (y := 4) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 40 := dV h 40 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 237) (c := .gt) (a := 246) (b := 37) (x := 40) (y := 5) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 260 := dV h 260 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 242) (c := .gt) (a := 246) (b := 37) (x := 260) (y := 6) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 37 := dV h 37 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 243) (c := .gt) (a := 246) (b := 37) (x := 37) (y := 62) wf (by decide +kernel) (by decide +kernel) (d246 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 62 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 11 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 11 7 Valid next := judged

#print axioms verdict
