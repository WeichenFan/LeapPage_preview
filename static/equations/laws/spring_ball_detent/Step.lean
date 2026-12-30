import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract spring_ball_detent, SHA-256 93e7ad851ed1a1c79a21fdcfc35c427f13eb859f310432ea0a071cf6c2069793. `s j` are the states, `u k` the inputs:
(s 0) x_det
(s 1) v_det
(s 2) escaped_pocket
(s 3) F_spring
(s 4) F_detent
(s 5) P_diss
(s 6) invalid
(u 0) m_det
(u 1) F_pre
(u 2) k_sp
(u 3) h_d
(u 4) w_d
(u 5) c_det
(u 6) dt
(u 7) F_act
-/

/-- x_mid -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((s 0) + (((1/2:ℝ) * (u 6)) * (s 1)))
/-- D_pkt -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 4) ^ 2) + ((c0 s u) ^ 2))
/-- y_lift -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 3) * ((c0 s u) ^ 2)) / (c1 s u))
/-- dy_dx -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((((2:ℝ) * (u 3)) * ((u 4) ^ 2)) * (c0 s u)) / ((c1 s u) ^ 2))
/-- F_sp -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 1) + ((u 2) * (c2 s u)))
/-- F_wdg -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((c4 s u) * (c3 s u))
/-- r_v -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((u 0) + (((1/2:ℝ) * (u 6)) * (u 5))) * (((u 7) - (c5 s u)) - ((u 5) * (s 1)))) / ((((u 0) ^ 2) + (((u 0) * (u 5)) * (u 6))) + (((1/2:ℝ) * ((u 5) ^ 2)) * ((u 6) ^ 2))))
/-- v_next -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 6) * (c6 s u)))
/-- r_x -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((1/2:ℝ) * ((s 1) + (c7 s u)))
/-- next.x_det -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 6) * (c8 s u)))
/-- next.v_det -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 6) * (c6 s u)))
/-- next.F_spring -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.F_detent -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.P_diss -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((u 5) * ((c8 s u) ^ 2))
/-- next.escaped_pocket -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (sel ((u 4) ≤ (abs (c9 s u))) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1/50:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/50:ℝ)) ∧ ((-3/2:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (3/2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/50:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (5:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (100:ℝ)) ∧ ((100:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (30000:ℝ)) ∧ ((1/5000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/200:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (9/500:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (200:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/200:ℝ)) ∧ ((-150:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (150:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((1/20:ℝ) * (u 4)) ≤ (u 3)) ∧ (((((8:ℝ) * ((u 6) ^ 2)) * ((u 1) + ((u 2) * (u 3)))) * (u 3)) ≤ ((u 0) * ((u 4) ^ 2))) ∧ ((-1/50:ℝ) ≤ (c0 s u)) ∧ ((c0 s u) ≤ (1/50:ℝ)) ∧ ((-1/50:ℝ) ≤ (((4:ℝ) * (u 6)) * (c8 s u))) ∧ ((((4:ℝ) * (u 6)) * (c8 s u)) ≤ (1/50:ℝ))
def Requires1 (s u : ℕ → ℝ) : Prop := (((-(u 6)) * (c8 s u)) ≤ ((s 0) - (-1/50:ℝ))) ∧ (((u 6) * (c8 s u)) ≤ ((1/50:ℝ) - (s 0))) ∧ ((-3/2:ℝ) ≤ (((4:ℝ) * (u 6)) * (c6 s u))) ∧ ((((4:ℝ) * (u 6)) * (c6 s u)) ≤ (3/2:ℝ)) ∧ (((-(u 6)) * (c6 s u)) ≤ ((s 1) - (-3/2:ℝ))) ∧ (((u 6) * (c6 s u)) ≤ ((3/2:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c9 s u), (c10 s u), (c14 s u), (c11 s u), (c12 s u), (c13 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 8, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 13 15,
    .bin .mul 12 16,
    .bin .add 7 17,
    .bin .mul 1 16,
    .bin .add 0 19,
    .bin .mul 20 20,
    .bin .mul 10 21,
    .bin .mul 11 11,
    .bin .add 21 23,
    .una .rcp 24,
    .bin .mul 22 25,
    .bin .mul 9 26,
    .bin .add 8 27,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 10 29,
    .bin .mul 23 30,
    .bin .mul 20 31,
    .bin .mul 24 24,
    .una .rcp 33,
    .bin .mul 32 34,
    .bin .mul 28 35,
    .bin .sub 14 36,
    .bin .mul 1 12,
    .bin .sub 37 38,
    .bin .mul 18 39,
    .bin .mul 7 7,
    .bin .mul 7 12,
    .bin .mul 13 42,
    .bin .add 41 43,
    .bin .mul 12 12,
    .bin .mul 15 45,
    .bin .mul 13 13,
    .bin .mul 46 47,
    .bin .add 44 48,
    .una .rcp 49,
    .bin .mul 40 50,
    .bin .mul 13 51,
    .bin .add 1 52,
    .bin .add 1 53,
    .bin .mul 15 54,
    .bin .mul 13 55,
    .bin .add 0 56,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3f947ae147ae147b (1) 50,
    .lit 0xbf947ae147ae147b (-1) 50,
    .bin .sub 60 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 61 62 58 62,
    .bin .sub 58 63,
    .bin .sub 0 59,
    .ite .gt 65 62 62 64,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0xbff8000000000000 (-3) 2,
    .bin .sub 68 1,
    .ite .gt 69 62 58 62,
    .bin .sub 58 70,
    .bin .sub 1 67,
    .ite .gt 72 62 62 71,
    .ite .gt 66 62 73 62,
    .una .neg 2,
    .ite .gt 75 62 58 62,
    .bin .sub 58 76,
    .bin .sub 2 58,
    .ite .gt 78 62 62 77,
    .ite .gt 74 62 79 62,
    .bin .sub 59 7,
    .ite .gt 81 62 58 62,
    .bin .sub 58 82,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 7 84,
    .ite .gt 85 62 62 83,
    .ite .gt 80 62 86 62,
    .bin .sub 58 8,
    .ite .gt 88 62 58 62,
    .bin .sub 58 89,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 8 91,
    .ite .gt 92 62 62 90,
    .ite .gt 87 62 93 62,
    .bin .sub 91 9,
    .ite .gt 95 62 58 62,
    .bin .sub 58 96,
    .lit 0x40dd4c0000000000 (30000) 1,
    .bin .sub 9 98,
    .ite .gt 99 62 62 97,
    .ite .gt 94 62 100 62,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 102 10,
    .ite .gt 103 62 58 62,
    .bin .sub 58 104,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 10 106,
    .ite .gt 107 62 62 105,
    .ite .gt 101 62 108 62,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 110 11,
    .ite .gt 111 62 58 62,
    .bin .sub 58 112,
    .lit 0x3f926e978d4fdf3b (9) 500,
    .bin .sub 11 114,
    .ite .gt 115 62 62 113,
    .ite .gt 109 62 116 62,
    .bin .sub 15 12,
    .ite .gt 118 62 58 62,
    .bin .sub 58 119,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 12 121,
    .ite .gt 122 62 62 120,
    .ite .gt 117 62 123 62,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 125 13,
    .ite .gt 126 62 58 62,
    .bin .sub 58 127,
    .bin .sub 13 106,
    .ite .gt 129 62 62 128,
    .ite .gt 124 62 130 62,
    .lit 0x4062c00000000000 (150) 1,
    .lit 0xc062c00000000000 (-150) 1,
    .bin .sub 133 14,
    .ite .gt 134 62 58 62,
    .bin .sub 58 135,
    .bin .sub 14 132,
    .ite .gt 137 62 62 136,
    .ite .gt 131 62 138 62,
    .lit 0x3fa999999999999a (1) 20,
    .bin .mul 11 140,
    .bin .sub 141 10,
    .ite .gt 142 62 62 139,
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 47 144,
    .bin .mul 9 10,
    .bin .add 8 146,
    .bin .mul 145 147,
    .bin .mul 10 148,
    .bin .mul 7 23,
    .bin .sub 149 150,
    .ite .gt 151 62 62 143,
    .bin .sub 60 20,
    .ite .gt 153 62 58 62,
    .bin .sub 58 154,
    .bin .sub 20 59,
    .ite .gt 156 62 62 155,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 13 158,
    .bin .mul 55 159,
    .bin .sub 60 160,
    .ite .gt 161 62 58 62,
    .bin .sub 58 162,
    .ite .gt 157 62 163 62,
    .bin .sub 160 59,
    .ite .gt 165 62 58 62,
    .bin .sub 58 166,
    .ite .gt 164 62 167 62,
    .una .neg 13,
    .bin .mul 55 169,
    .bin .sub 0 60,
    .bin .sub 170 171,
    .ite .gt 172 62 58 62,
    .bin .sub 58 173,
    .ite .gt 168 62 174 62,
    .bin .sub 59 0,
    .bin .sub 56 176,
    .ite .gt 177 62 58 62,
    .bin .sub 58 178,
    .ite .gt 175 62 179 62,
    .ite .gt 152 62 180 62,
    .bin .mul 51 159,
    .bin .sub 68 182,
    .bin .sub 182 67,
    .ite .gt 184 62 58 62,
    .bin .sub 58 185,
    .ite .gt 183 62 62 186,
    .bin .mul 51 169,
    .bin .sub 1 68,
    .bin .sub 188 189,
    .ite .gt 190 62 58 62,
    .bin .sub 58 191,
    .ite .gt 187 62 192 62,
    .bin .sub 67 1,
    .bin .sub 52 194,
    .ite .gt 195 62 58 62,
    .bin .sub 58 196,
    .ite .gt 193 62 197 62,
    .ite .gt 181 62 198 62,
    .una .abs 0,
    .una .abs 1,
    .bin .add 200 201,
    .una .abs 2,
    .bin .add 202 203,
    .una .abs 6,
    .bin .add 204 205,
    .una .abs 7,
    .bin .add 206 207,
    .una .abs 8,
    .bin .add 208 209,
    .una .abs 9,
    .bin .add 210 211,
    .una .abs 10,
    .bin .add 212 213,
    .una .abs 11,
    .bin .add 214 215,
    .una .abs 12,
    .bin .add 216 217,
    .una .abs 13,
    .bin .add 218 219,
    .una .abs 14,
    .bin .add 220 221,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 223 222,
    .ite .gt 224 62 58 62,
    .una .neg 6,
    .ite .gt 226 62 62 225,
    .ite .gt 6 62 62 227,
    .ite .gt 228 62 199 62,
    .ite .gt 229 62 57 0,
    .ite .gt 229 62 53 1,
    .una .abs 57,
    .bin .sub 11 232,
    .ite .gt 233 62 2 58,
    .ite .gt 229 62 234 2,
    .ite .gt 229 62 28 3,
    .ite .gt 229 62 36 4,
    .bin .mul 55 55,
    .bin .mul 12 238,
    .ite .gt 229 62 239 5,
    .ite .gt 229 62 62 58,
    .lit 0xbf947ae147ae147b (-5764607523034235) 288230376151711744,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f926e978d4fdf3b (5188146770730811) 288230376151711744,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [230, 231, 235, 236, 237, 240, 241], [⟨.ge, 0, 242⟩, ⟨.le, 0, 243⟩, ⟨.ge, 1, 68⟩, ⟨.le, 1, 67⟩, ⟨.ge, 2, 62⟩, ⟨.le, 2, 58⟩, ⟨.ge, 6, 62⟩, ⟨.le, 6, 62⟩, ⟨.ge, 7, 243⟩, ⟨.le, 7, 84⟩, ⟨.ge, 8, 58⟩, ⟨.le, 8, 91⟩, ⟨.ge, 9, 91⟩, ⟨.le, 9, 98⟩, ⟨.ge, 10, 244⟩, ⟨.le, 10, 245⟩, ⟨.ge, 11, 246⟩, ⟨.le, 11, 247⟩, ⟨.ge, 12, 15⟩, ⟨.le, 12, 121⟩, ⟨.ge, 13, 248⟩, ⟨.le, 13, 245⟩, ⟨.ge, 14, 133⟩, ⟨.le, 14, 132⟩]⟩

def B0 : List Node := [.lit 0x3fe0000000000000 (1) 2, .bin .mul 13 15, .bin .mul 12 16, .bin .add 7 17, .bin .mul 1 16, .bin .add 0 19, .bin .mul 20 20, .bin .mul 10 21, .bin .mul 11 11, .bin .add 21 23, .una .rcp 24, .bin .mul 22 25, .bin .mul 9 26, .bin .add 8 27, .lit 0x4000000000000000 (2) 1, .bin .mul 10 29, .bin .mul 23 30, .bin .mul 20 31, .bin .mul 24 24, .una .rcp 33, .bin .mul 32 34, .bin .mul 28 35, .bin .sub 14 36, .bin .mul 1 12, .bin .sub 37 38]
def B1 : List Node := [.bin .mul 18 39, .bin .mul 7 7, .bin .mul 7 12, .bin .mul 13 42, .bin .add 41 43, .bin .mul 12 12, .bin .mul 15 45, .bin .mul 13 13, .bin .mul 46 47, .bin .add 44 48, .una .rcp 49, .bin .mul 40 50, .bin .mul 13 51, .bin .add 1 52, .bin .add 1 53, .bin .mul 15 54, .bin .mul 13 55, .bin .add 0 56, .lit 0x3ff0000000000000 (1) 1, .lit 0x3f947ae147ae147b (1) 50, .lit 0xbf947ae147ae147b (-1) 50, .bin .sub 60 0, .lit 0x0000000000000000 (0) 1, .ite .gt 61 62 58 62, .bin .sub 58 63]
def B2 : List Node := [.bin .sub 0 59, .ite .gt 65 62 62 64, .lit 0x3ff8000000000000 (3) 2, .lit 0xbff8000000000000 (-3) 2, .bin .sub 68 1, .ite .gt 69 62 58 62, .bin .sub 58 70, .bin .sub 1 67, .ite .gt 72 62 62 71, .ite .gt 66 62 73 62, .una .neg 2, .ite .gt 75 62 58 62, .bin .sub 58 76, .bin .sub 2 58, .ite .gt 78 62 62 77, .ite .gt 74 62 79 62, .bin .sub 59 7, .ite .gt 81 62 58 62, .bin .sub 58 82, .lit 0x4014000000000000 (5) 1, .bin .sub 7 84, .ite .gt 85 62 62 83, .ite .gt 80 62 86 62, .bin .sub 58 8, .ite .gt 88 62 58 62]
def B3 : List Node := [.bin .sub 58 89, .lit 0x4059000000000000 (100) 1, .bin .sub 8 91, .ite .gt 92 62 62 90, .ite .gt 87 62 93 62, .bin .sub 91 9, .ite .gt 95 62 58 62, .bin .sub 58 96, .lit 0x40dd4c0000000000 (30000) 1, .bin .sub 9 98, .ite .gt 99 62 62 97, .ite .gt 94 62 100 62, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 102 10, .ite .gt 103 62 58 62, .bin .sub 58 104, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 10 106, .ite .gt 107 62 62 105, .ite .gt 101 62 108 62, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 110 11, .ite .gt 111 62 58 62, .bin .sub 58 112, .lit 0x3f926e978d4fdf3b (9) 500]
def B4 : List Node := [.bin .sub 11 114, .ite .gt 115 62 62 113, .ite .gt 109 62 116 62, .bin .sub 15 12, .ite .gt 118 62 58 62, .bin .sub 58 119, .lit 0x4069000000000000 (200) 1, .bin .sub 12 121, .ite .gt 122 62 62 120, .ite .gt 117 62 123 62, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 125 13, .ite .gt 126 62 58 62, .bin .sub 58 127, .bin .sub 13 106, .ite .gt 129 62 62 128, .ite .gt 124 62 130 62, .lit 0x4062c00000000000 (150) 1, .lit 0xc062c00000000000 (-150) 1, .bin .sub 133 14, .ite .gt 134 62 58 62, .bin .sub 58 135, .bin .sub 14 132, .ite .gt 137 62 62 136, .ite .gt 131 62 138 62]
def B5 : List Node := [.lit 0x3fa999999999999a (1) 20, .bin .mul 11 140, .bin .sub 141 10, .ite .gt 142 62 62 139, .lit 0x4020000000000000 (8) 1, .bin .mul 47 144, .bin .mul 9 10, .bin .add 8 146, .bin .mul 145 147, .bin .mul 10 148, .bin .mul 7 23, .bin .sub 149 150, .ite .gt 151 62 62 143, .bin .sub 60 20, .ite .gt 153 62 58 62, .bin .sub 58 154, .bin .sub 20 59, .ite .gt 156 62 62 155, .lit 0x4010000000000000 (4) 1, .bin .mul 13 158, .bin .mul 55 159, .bin .sub 60 160, .ite .gt 161 62 58 62, .bin .sub 58 162, .ite .gt 157 62 163 62]
def B6 : List Node := [.bin .sub 160 59, .ite .gt 165 62 58 62, .bin .sub 58 166, .ite .gt 164 62 167 62, .una .neg 13, .bin .mul 55 169, .bin .sub 0 60, .bin .sub 170 171, .ite .gt 172 62 58 62, .bin .sub 58 173, .ite .gt 168 62 174 62, .bin .sub 59 0, .bin .sub 56 176, .ite .gt 177 62 58 62, .bin .sub 58 178, .ite .gt 175 62 179 62, .ite .gt 152 62 180 62, .bin .mul 51 159, .bin .sub 68 182, .bin .sub 182 67, .ite .gt 184 62 58 62, .bin .sub 58 185, .ite .gt 183 62 62 186, .bin .mul 51 169, .bin .sub 1 68]
def B7 : List Node := [.bin .sub 188 189, .ite .gt 190 62 58 62, .bin .sub 58 191, .ite .gt 187 62 192 62, .bin .sub 67 1, .bin .sub 52 194, .ite .gt 195 62 58 62, .bin .sub 58 196, .ite .gt 193 62 197 62, .ite .gt 181 62 198 62, .una .abs 0, .una .abs 1, .bin .add 200 201, .una .abs 2, .bin .add 202 203, .una .abs 6, .bin .add 204 205, .una .abs 7, .bin .add 206 207, .una .abs 8, .bin .add 208 209, .una .abs 9, .bin .add 210 211, .una .abs 10, .bin .add 212 213]
def B8 : List Node := [.una .abs 11, .bin .add 214 215, .una .abs 12, .bin .add 216 217, .una .abs 13, .bin .add 218 219, .una .abs 14, .bin .add 220 221, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 223 222, .ite .gt 224 62 58 62, .una .neg 6, .ite .gt 226 62 62 225, .ite .gt 6 62 62 227, .ite .gt 228 62 199 62, .ite .gt 229 62 57 0, .ite .gt 229 62 53 1, .una .abs 57, .bin .sub 11 232, .ite .gt 233 62 2 58, .ite .gt 229 62 234 2, .ite .gt 229 62 28 3, .ite .gt 229 62 36 4, .bin .mul 55 55, .bin .mul 12 238]
def B9 : List Node := [.ite .gt 229 62 239 5, .ite .gt 229 62 62 58, .lit 0xbf947ae147ae147b (-5764607523034235) 288230376151711744, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f926e978d4fdf3b (5188146770730811) 288230376151711744, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
  state : ∀ k < 7, f k = s k
  input : ∀ k < 8, f (7 + k) = u k
  rows : Rows f T0 15
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 15 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 15 ∧ Rows f T1 40 := rows_append B0 T1 15 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 40 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 40 ∧ Rows f T2 65 := rows_append B1 T2 40 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 65 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 65 ∧ Rows f T3 90 := rows_append B2 T3 65 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 90 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 90 ∧ Rows f T4 115 := rows_append B3 T4 90 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 115 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 115 ∧ Rows f T5 140 := rows_append B4 T5 115 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 140 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 140 ∧ Rows f T6 165 := rows_append B5 T6 140 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 165 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 165 ∧ Rows f T7 190 := rows_append B6 T7 165 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 190 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 190 ∧ Rows f T8 215 := rows_append B7 T8 190 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 215 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 215 ∧ Rows f T9 240 := rows_append B8 T9 215 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 240 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 16 = f 13 * f 15 ∧ f 17 = f 12 * f 16 ∧ f 18 = f 7 + f 17 ∧ f 19 = f 1 * f 16 ∧ f 20 = f 0 + f 19 ∧ f 21 = f 20 * f 20 ∧ f 22 = f 10 * f 21 ∧ f 23 = f 11 * f 11 ∧ f 24 = f 21 + f 23 ∧ f 25 = (f 24)⁻¹ ∧ f 26 = f 22 * f 25 ∧ f 27 = f 9 * f 26 ∧ f 28 = f 8 + f 27 ∧ f 29 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 30 = f 10 * f 29 ∧ f 31 = f 23 * f 30 ∧ f 32 = f 20 * f 31 ∧ f 33 = f 24 * f 24 ∧ f 34 = (f 33)⁻¹ ∧ f 35 = f 32 * f 34 ∧ f 36 = f 28 * f 35 ∧ f 37 = f 14 - f 36 ∧ f 38 = f 1 * f 12 ∧ f 39 = f 37 - f 38 ∧ True := (k0 E).1
theorem r15 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 13 * f 15 := (S0 E).2.1
theorem r17 (E : Eqs s u f) : f 17 = f 12 * f 16 := (S0 E).2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 7 + f 17 := (S0 E).2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 1 * f 16 := (S0 E).2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 0 + f 19 := (S0 E).2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 20 * f 20 := (S0 E).2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 10 * f 21 := (S0 E).2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 11 * f 11 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 21 + f 23 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (f 24)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 22 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 9 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 8 + f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 10 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 23 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 20 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 24 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 33)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 32 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 28 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 14 - f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 1 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 37 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 40 = f 18 * f 39 ∧ f 41 = f 7 * f 7 ∧ f 42 = f 7 * f 12 ∧ f 43 = f 13 * f 42 ∧ f 44 = f 41 + f 43 ∧ f 45 = f 12 * f 12 ∧ f 46 = f 15 * f 45 ∧ f 47 = f 13 * f 13 ∧ f 48 = f 46 * f 47 ∧ f 49 = f 44 + f 48 ∧ f 50 = (f 49)⁻¹ ∧ f 51 = f 40 * f 50 ∧ f 52 = f 13 * f 51 ∧ f 53 = f 1 + f 52 ∧ f 54 = f 1 + f 53 ∧ f 55 = f 15 * f 54 ∧ f 56 = f 13 * f 55 ∧ f 57 = f 0 + f 56 ∧ f 58 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 59 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 60 = (((-1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 61 = f 60 - f 0 ∧ f 62 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = sel (f 62 < f 61) (f 58) (f 62) ∧ f 64 = f 58 - f 63 ∧ True := (k1 E).1
theorem r40 (E : Eqs s u f) : f 40 = f 18 * f 39 := (S1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 7 * f 7 := (S1 E).2.1
theorem r42 (E : Eqs s u f) : f 42 = f 7 * f 12 := (S1 E).2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 13 * f 42 := (S1 E).2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 41 + f 43 := (S1 E).2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 12 * f 12 := (S1 E).2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 15 * f 45 := (S1 E).2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 13 * f 13 := (S1 E).2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 46 * f 47 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 44 + f 48 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (f 49)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 40 * f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 13 * f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 1 + f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 + f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 15 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 13 * f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 0 + f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((-1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 60 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 62 < f 61) (f 58) (f 62) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 58 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 65 = f 0 - f 59 ∧ f 66 = sel (f 62 < f 65) (f 62) (f 64) ∧ f 67 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 68 = (((-3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 69 = f 68 - f 1 ∧ f 70 = sel (f 62 < f 69) (f 58) (f 62) ∧ f 71 = f 58 - f 70 ∧ f 72 = f 1 - f 67 ∧ f 73 = sel (f 62 < f 72) (f 62) (f 71) ∧ f 74 = sel (f 62 < f 66) (f 73) (f 62) ∧ f 75 = -f 2 ∧ f 76 = sel (f 62 < f 75) (f 58) (f 62) ∧ f 77 = f 58 - f 76 ∧ f 78 = f 2 - f 58 ∧ f 79 = sel (f 62 < f 78) (f 62) (f 77) ∧ f 80 = sel (f 62 < f 74) (f 79) (f 62) ∧ f 81 = f 59 - f 7 ∧ f 82 = sel (f 62 < f 81) (f 58) (f 62) ∧ f 83 = f 58 - f 82 ∧ f 84 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 85 = f 7 - f 84 ∧ f 86 = sel (f 62 < f 85) (f 62) (f 83) ∧ f 87 = sel (f 62 < f 80) (f 86) (f 62) ∧ f 88 = f 58 - f 8 ∧ f 89 = sel (f 62 < f 88) (f 58) (f 62) ∧ True := (k2 E).1
theorem r65 (E : Eqs s u f) : f 65 = f 0 - f 59 := (S2 E).1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 62 < f 65) (f 62) (f 64) := (S2 E).2.1
theorem r67 (E : Eqs s u f) : f 67 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r68 (E : Eqs s u f) : f 68 = (((-3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 68 - f 1 := (S2 E).2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 62 < f 69) (f 58) (f 62) := (S2 E).2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 58 - f 70 := (S2 E).2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 1 - f 67 := (S2 E).2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 62 < f 72) (f 62) (f 71) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 62 < f 66) (f 73) (f 62) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = -f 2 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 62 < f 75) (f 58) (f 62) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 58 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 2 - f 58 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 62 < f 78) (f 62) (f 77) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 62 < f 74) (f 79) (f 62) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 59 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 62 < f 81) (f 58) (f 62) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 58 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 7 - f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 62 < f 85) (f 62) (f 83) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 62 < f 80) (f 86) (f 62) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 58 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 62 < f 88) (f 58) (f 62) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 90 = f 58 - f 89 ∧ f 91 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 8 - f 91 ∧ f 93 = sel (f 62 < f 92) (f 62) (f 90) ∧ f 94 = sel (f 62 < f 87) (f 93) (f 62) ∧ f 95 = f 91 - f 9 ∧ f 96 = sel (f 62 < f 95) (f 58) (f 62) ∧ f 97 = f 58 - f 96 ∧ f 98 = (((30000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 99 = f 9 - f 98 ∧ f 100 = sel (f 62 < f 99) (f 62) (f 97) ∧ f 101 = sel (f 62 < f 94) (f 100) (f 62) ∧ f 102 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 103 = f 102 - f 10 ∧ f 104 = sel (f 62 < f 103) (f 58) (f 62) ∧ f 105 = f 58 - f 104 ∧ f 106 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 107 = f 10 - f 106 ∧ f 108 = sel (f 62 < f 107) (f 62) (f 105) ∧ f 109 = sel (f 62 < f 101) (f 108) (f 62) ∧ f 110 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 111 = f 110 - f 11 ∧ f 112 = sel (f 62 < f 111) (f 58) (f 62) ∧ f 113 = f 58 - f 112 ∧ f 114 = (((9) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ True := (k3 E).1
theorem r90 (E : Eqs s u f) : f 90 = f 58 - f 89 := (S3 E).1
theorem r91 (E : Eqs s u f) : f 91 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r92 (E : Eqs s u f) : f 92 = f 8 - f 91 := (S3 E).2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 62 < f 92) (f 62) (f 90) := (S3 E).2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 62 < f 87) (f 93) (f 62) := (S3 E).2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 91 - f 9 := (S3 E).2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 62 < f 95) (f 58) (f 62) := (S3 E).2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 58 - f 96 := (S3 E).2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((30000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 9 - f 98 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 62 < f 99) (f 62) (f 97) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 62 < f 94) (f 100) (f 62) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 102 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 62 < f 103) (f 58) (f 62) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 58 - f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 10 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 62 < f 107) (f 62) (f 105) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 62 < f 101) (f 108) (f 62) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 110 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 62 < f 111) (f 58) (f 62) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 58 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = (((9) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 115 = f 11 - f 114 ∧ f 116 = sel (f 62 < f 115) (f 62) (f 113) ∧ f 117 = sel (f 62 < f 109) (f 116) (f 62) ∧ f 118 = f 15 - f 12 ∧ f 119 = sel (f 62 < f 118) (f 58) (f 62) ∧ f 120 = f 58 - f 119 ∧ f 121 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 122 = f 12 - f 121 ∧ f 123 = sel (f 62 < f 122) (f 62) (f 120) ∧ f 124 = sel (f 62 < f 117) (f 123) (f 62) ∧ f 125 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 126 = f 125 - f 13 ∧ f 127 = sel (f 62 < f 126) (f 58) (f 62) ∧ f 128 = f 58 - f 127 ∧ f 129 = f 13 - f 106 ∧ f 130 = sel (f 62 < f 129) (f 62) (f 128) ∧ f 131 = sel (f 62 < f 124) (f 130) (f 62) ∧ f 132 = (((150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 133 = (((-150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 134 = f 133 - f 14 ∧ f 135 = sel (f 62 < f 134) (f 58) (f 62) ∧ f 136 = f 58 - f 135 ∧ f 137 = f 14 - f 132 ∧ f 138 = sel (f 62 < f 137) (f 62) (f 136) ∧ f 139 = sel (f 62 < f 131) (f 138) (f 62) ∧ True := (k4 E).1
theorem r115 (E : Eqs s u f) : f 115 = f 11 - f 114 := (S4 E).1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 62 < f 115) (f 62) (f 113) := (S4 E).2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 62 < f 109) (f 116) (f 62) := (S4 E).2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 15 - f 12 := (S4 E).2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 62 < f 118) (f 58) (f 62) := (S4 E).2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 58 - f 119 := (S4 E).2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 12 - f 121 := (S4 E).2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 62 < f 122) (f 62) (f 120) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 62 < f 117) (f 123) (f 62) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 125 - f 13 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 62 < f 126) (f 58) (f 62) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 58 - f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 13 - f 106 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 62 < f 129) (f 62) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 62 < f 124) (f 130) (f 62) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = (((150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((-150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 133 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 62 < f 134) (f 58) (f 62) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 58 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 14 - f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 62 < f 137) (f 62) (f 136) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 62 < f 131) (f 138) (f 62) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 140 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 141 = f 11 * f 140 ∧ f 142 = f 141 - f 10 ∧ f 143 = sel (f 62 < f 142) (f 62) (f 139) ∧ f 144 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 145 = f 47 * f 144 ∧ f 146 = f 9 * f 10 ∧ f 147 = f 8 + f 146 ∧ f 148 = f 145 * f 147 ∧ f 149 = f 10 * f 148 ∧ f 150 = f 7 * f 23 ∧ f 151 = f 149 - f 150 ∧ f 152 = sel (f 62 < f 151) (f 62) (f 143) ∧ f 153 = f 60 - f 20 ∧ f 154 = sel (f 62 < f 153) (f 58) (f 62) ∧ f 155 = f 58 - f 154 ∧ f 156 = f 20 - f 59 ∧ f 157 = sel (f 62 < f 156) (f 62) (f 155) ∧ f 158 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 159 = f 13 * f 158 ∧ f 160 = f 55 * f 159 ∧ f 161 = f 60 - f 160 ∧ f 162 = sel (f 62 < f 161) (f 58) (f 62) ∧ f 163 = f 58 - f 162 ∧ f 164 = sel (f 62 < f 157) (f 163) (f 62) ∧ True := (k5 E).1
theorem r140 (E : Eqs s u f) : f 140 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S5 E).1
theorem r141 (E : Eqs s u f) : f 141 = f 11 * f 140 := (S5 E).2.1
theorem r142 (E : Eqs s u f) : f 142 = f 141 - f 10 := (S5 E).2.2.1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 62 < f 142) (f 62) (f 139) := (S5 E).2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 47 * f 144 := (S5 E).2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 9 * f 10 := (S5 E).2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 8 + f 146 := (S5 E).2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 145 * f 147 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 10 * f 148 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 7 * f 23 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 149 - f 150 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 62 < f 151) (f 62) (f 143) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 60 - f 20 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 62 < f 153) (f 58) (f 62) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 58 - f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 20 - f 59 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 62 < f 156) (f 62) (f 155) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 13 * f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 55 * f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 60 - f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 62 < f 161) (f 58) (f 62) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 58 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 62 < f 157) (f 163) (f 62) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 165 = f 160 - f 59 ∧ f 166 = sel (f 62 < f 165) (f 58) (f 62) ∧ f 167 = f 58 - f 166 ∧ f 168 = sel (f 62 < f 164) (f 167) (f 62) ∧ f 169 = -f 13 ∧ f 170 = f 55 * f 169 ∧ f 171 = f 0 - f 60 ∧ f 172 = f 170 - f 171 ∧ f 173 = sel (f 62 < f 172) (f 58) (f 62) ∧ f 174 = f 58 - f 173 ∧ f 175 = sel (f 62 < f 168) (f 174) (f 62) ∧ f 176 = f 59 - f 0 ∧ f 177 = f 56 - f 176 ∧ f 178 = sel (f 62 < f 177) (f 58) (f 62) ∧ f 179 = f 58 - f 178 ∧ f 180 = sel (f 62 < f 175) (f 179) (f 62) ∧ f 181 = sel (f 62 < f 152) (f 180) (f 62) ∧ f 182 = f 51 * f 159 ∧ f 183 = f 68 - f 182 ∧ f 184 = f 182 - f 67 ∧ f 185 = sel (f 62 < f 184) (f 58) (f 62) ∧ f 186 = f 58 - f 185 ∧ f 187 = sel (f 62 < f 183) (f 62) (f 186) ∧ f 188 = f 51 * f 169 ∧ f 189 = f 1 - f 68 ∧ True := (k6 E).1
theorem r165 (E : Eqs s u f) : f 165 = f 160 - f 59 := (S6 E).1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 62 < f 165) (f 58) (f 62) := (S6 E).2.1
theorem r167 (E : Eqs s u f) : f 167 = f 58 - f 166 := (S6 E).2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 62 < f 164) (f 167) (f 62) := (S6 E).2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = -f 13 := (S6 E).2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 55 * f 169 := (S6 E).2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 0 - f 60 := (S6 E).2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 - f 171 := (S6 E).2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 62 < f 172) (f 58) (f 62) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 58 - f 173 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 62 < f 168) (f 174) (f 62) := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 59 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 56 - f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 62 < f 177) (f 58) (f 62) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 58 - f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = sel (f 62 < f 175) (f 179) (f 62) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = sel (f 62 < f 152) (f 180) (f 62) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 51 * f 159 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 68 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 182 - f 67 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 62 < f 184) (f 58) (f 62) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 58 - f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 62 < f 183) (f 62) (f 186) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 51 * f 169 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 1 - f 68 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 190 = f 188 - f 189 ∧ f 191 = sel (f 62 < f 190) (f 58) (f 62) ∧ f 192 = f 58 - f 191 ∧ f 193 = sel (f 62 < f 187) (f 192) (f 62) ∧ f 194 = f 67 - f 1 ∧ f 195 = f 52 - f 194 ∧ f 196 = sel (f 62 < f 195) (f 58) (f 62) ∧ f 197 = f 58 - f 196 ∧ f 198 = sel (f 62 < f 193) (f 197) (f 62) ∧ f 199 = sel (f 62 < f 181) (f 198) (f 62) ∧ f 200 = |f 0| ∧ f 201 = |f 1| ∧ f 202 = f 200 + f 201 ∧ f 203 = |f 2| ∧ f 204 = f 202 + f 203 ∧ f 205 = |f 6| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 7| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 8| ∧ f 210 = f 208 + f 209 ∧ f 211 = |f 9| ∧ f 212 = f 210 + f 211 ∧ f 213 = |f 10| ∧ f 214 = f 212 + f 213 ∧ True := (k7 E).1
theorem r190 (E : Eqs s u f) : f 190 = f 188 - f 189 := (S7 E).1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 62 < f 190) (f 58) (f 62) := (S7 E).2.1
theorem r192 (E : Eqs s u f) : f 192 = f 58 - f 191 := (S7 E).2.2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 62 < f 187) (f 192) (f 62) := (S7 E).2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 67 - f 1 := (S7 E).2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = f 52 - f 194 := (S7 E).2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 62 < f 195) (f 58) (f 62) := (S7 E).2.2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = f 58 - f 196 := (S7 E).2.2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 62 < f 193) (f 197) (f 62) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 62 < f 181) (f 198) (f 62) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 6| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 210 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 212 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 215 = |f 11| ∧ f 216 = f 214 + f 215 ∧ f 217 = |f 12| ∧ f 218 = f 216 + f 217 ∧ f 219 = |f 13| ∧ f 220 = f 218 + f 219 ∧ f 221 = |f 14| ∧ f 222 = f 220 + f 221 ∧ f 223 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 224 = f 223 - f 222 ∧ f 225 = sel (f 62 < f 224) (f 58) (f 62) ∧ f 226 = -f 6 ∧ f 227 = sel (f 62 < f 226) (f 62) (f 225) ∧ f 228 = sel (f 62 < f 6) (f 62) (f 227) ∧ f 229 = sel (f 62 < f 228) (f 199) (f 62) ∧ f 230 = sel (f 62 < f 229) (f 57) (f 0) ∧ f 231 = sel (f 62 < f 229) (f 53) (f 1) ∧ f 232 = |f 57| ∧ f 233 = f 11 - f 232 ∧ f 234 = sel (f 62 < f 233) (f 2) (f 58) ∧ f 235 = sel (f 62 < f 229) (f 234) (f 2) ∧ f 236 = sel (f 62 < f 229) (f 28) (f 3) ∧ f 237 = sel (f 62 < f 229) (f 36) (f 4) ∧ f 238 = f 55 * f 55 ∧ f 239 = f 12 * f 238 ∧ True := (k8 E).1
theorem r215 (E : Eqs s u f) : f 215 = |f 11| := (S8 E).1
theorem r216 (E : Eqs s u f) : f 216 = f 214 + f 215 := (S8 E).2.1
theorem r217 (E : Eqs s u f) : f 217 = |f 12| := (S8 E).2.2.1
theorem r218 (E : Eqs s u f) : f 218 = f 216 + f 217 := (S8 E).2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = |f 13| := (S8 E).2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = f 218 + f 219 := (S8 E).2.2.2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = |f 14| := (S8 E).2.2.2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = f 220 + f 221 := (S8 E).2.2.2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = f 223 - f 222 := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 62 < f 224) (f 58) (f 62) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = -f 6 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = sel (f 62 < f 226) (f 62) (f 225) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = sel (f 62 < f 6) (f 62) (f 227) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = sel (f 62 < f 228) (f 199) (f 62) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = sel (f 62 < f 229) (f 57) (f 0) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = sel (f 62 < f 229) (f 53) (f 1) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = |f 57| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 11 - f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = sel (f 62 < f 233) (f 2) (f 58) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = sel (f 62 < f 229) (f 234) (f 2) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = sel (f 62 < f 229) (f 28) (f 3) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = sel (f 62 < f 229) (f 36) (f 4) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = f 55 * f 55 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 12 * f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 240 = sel (f 62 < f 229) (f 239) (f 5) ∧ f 241 = sel (f 62 < f 229) (f 62) (f 58) ∧ f 242 = (((-5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 243 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 244 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ f 245 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 246 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 247 = (((5188146770730811) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 248 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a9 E
theorem r240 (E : Eqs s u f) : f 240 = sel (f 62 < f 229) (f 239) (f 5) := (S9 E).1
theorem r241 (E : Eqs s u f) : f 241 = sel (f 62 < f 229) (f 62) (f 58) := (S9 E).2.1
theorem r242 (E : Eqs s u f) : f 242 = (((-5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.1
theorem r243 (E : Eqs s u f) : f 243 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S9 E).2.2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.1
theorem r246 (E : Eqs s u f) : f 246 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = (((5188146770730811) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.1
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
theorem n15 (E : Eqs s u f) : f 15 = (1/2:ℝ) := lit_of (r15 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (2:ℝ) := lit_of (r29 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (1:ℝ) := lit_of (r58 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (1/50:ℝ) := lit_of (r59 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (-1/50:ℝ) := lit_of (r60 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (0:ℝ) := lit_of (r62 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (3/2:ℝ) := lit_of (r67 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (-3/2:ℝ) := lit_of (r68 E) (by norm_num)
theorem n84 (E : Eqs s u f) : f 84 = (5:ℝ) := lit_of (r84 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (100:ℝ) := lit_of (r91 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (30000:ℝ) := lit_of (r98 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (1/5000:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (1/200:ℝ) := lit_of (r106 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (1/1000:ℝ) := lit_of (r110 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (9/500:ℝ) := lit_of (r114 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (200:ℝ) := lit_of (r121 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (1/100000:ℝ) := lit_of (r125 E) (by norm_num)
theorem n132 (E : Eqs s u f) : f 132 = (150:ℝ) := lit_of (r132 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (-150:ℝ) := lit_of (r133 E) (by norm_num)
theorem n140 (E : Eqs s u f) : f 140 = (1/20:ℝ) := lit_of (r140 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (8:ℝ) := lit_of (r144 E) (by norm_num)
theorem n158 (E : Eqs s u f) : f 158 = (4:ℝ) := lit_of (r158 E) (by norm_num)
theorem n223 (E : Eqs s u f) : f 223 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r223 E) (by norm_num)
theorem n242 (E : Eqs s u f) : f 242 = (-5764607523034235/288230376151711744:ℝ) := lit_of (r242 E) (by norm_num)
theorem n243 (E : Eqs s u f) : f 243 = (5764607523034235/288230376151711744:ℝ) := lit_of (r243 E) (by norm_num)
theorem n244 (E : Eqs s u f) : f 244 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r244 E) (by norm_num)
theorem n245 (E : Eqs s u f) : f 245 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r245 E) (by norm_num)
theorem n246 (E : Eqs s u f) : f 246 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r246 E) (by norm_num)
theorem n247 (E : Eqs s u f) : f 247 = (5188146770730811/288230376151711744:ℝ) := lit_of (r247 E) (by norm_num)
theorem n248 (E : Eqs s u f) : f 248 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r248 E) (by norm_num)
def P63 (f : ℕ → ℝ) : Prop := (f 62 < f 61)
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_if (r63 E) (n58 E) (n62 E) Iff.rfl
def P64 (f : ℕ → ℝ) : Prop := ¬P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_not (r64 E) (n58 E) (b63 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 65) ∧ P64 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n62 E) (b64 E)
def P70 (f : ℕ → ℝ) : Prop := (f 62 < f 69)
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_if (r70 E) (n58 E) (n62 E) Iff.rfl
def P71 (f : ℕ → ℝ) : Prop := ¬P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_not (r71 E) (n58 E) (b70 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n62 E) (b71 E)
def P74 (f : ℕ → ℝ) : Prop := P66 f ∧ P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and (r74 E) ((gt_zero (n62 E) rfl).trans (says_pos (b66 E))) (b73 E) (n62 E)
def P76 (f : ℕ → ℝ) : Prop := (f 62 < f 75)
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_if (r76 E) (n58 E) (n62 E) Iff.rfl
def P77 (f : ℕ → ℝ) : Prop := ¬P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_not (r77 E) (n58 E) (b76 E)
def P79 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 78) ∧ P77 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and_not (r79 E) Iff.rfl (n62 E) (b77 E)
def P80 (f : ℕ → ℝ) : Prop := P74 f ∧ P79 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and (r80 E) ((gt_zero (n62 E) rfl).trans (says_pos (b74 E))) (b79 E) (n62 E)
def P82 (f : ℕ → ℝ) : Prop := (f 62 < f 81)
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_if (r82 E) (n58 E) (n62 E) Iff.rfl
def P83 (f : ℕ → ℝ) : Prop := ¬P82 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_not (r83 E) (n58 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 85) ∧ P83 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and_not (r86 E) Iff.rfl (n62 E) (b83 E)
def P87 (f : ℕ → ℝ) : Prop := P80 f ∧ P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and (r87 E) ((gt_zero (n62 E) rfl).trans (says_pos (b80 E))) (b86 E) (n62 E)
def P89 (f : ℕ → ℝ) : Prop := (f 62 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n58 E) (n62 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n58 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 92) ∧ P90 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n62 E) (b90 E)
def P94 (f : ℕ → ℝ) : Prop := P87 f ∧ P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and (r94 E) ((gt_zero (n62 E) rfl).trans (says_pos (b87 E))) (b93 E) (n62 E)
def P96 (f : ℕ → ℝ) : Prop := (f 62 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n58 E) (n62 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n58 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n62 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := P94 f ∧ P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and (r101 E) ((gt_zero (n62 E) rfl).trans (says_pos (b94 E))) (b100 E) (n62 E)
def P104 (f : ℕ → ℝ) : Prop := (f 62 < f 103)
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_if (r104 E) (n58 E) (n62 E) Iff.rfl
def P105 (f : ℕ → ℝ) : Prop := ¬P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_not (r105 E) (n58 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 107) ∧ P105 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n62 E) (b105 E)
def P109 (f : ℕ → ℝ) : Prop := P101 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n62 E) rfl).trans (says_pos (b101 E))) (b108 E) (n62 E)
def P112 (f : ℕ → ℝ) : Prop := (f 62 < f 111)
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_if (r112 E) (n58 E) (n62 E) Iff.rfl
def P113 (f : ℕ → ℝ) : Prop := ¬P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_not (r113 E) (n58 E) (b112 E)
def P116 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 115) ∧ P113 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and_not (r116 E) Iff.rfl (n62 E) (b113 E)
def P117 (f : ℕ → ℝ) : Prop := P109 f ∧ P116 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_and (r117 E) ((gt_zero (n62 E) rfl).trans (says_pos (b109 E))) (b116 E) (n62 E)
def P119 (f : ℕ → ℝ) : Prop := (f 62 < f 118)
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_if (r119 E) (n58 E) (n62 E) Iff.rfl
def P120 (f : ℕ → ℝ) : Prop := ¬P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_not (r120 E) (n58 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 122) ∧ P120 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and_not (r123 E) Iff.rfl (n62 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := P117 f ∧ P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and (r124 E) ((gt_zero (n62 E) rfl).trans (says_pos (b117 E))) (b123 E) (n62 E)
def P127 (f : ℕ → ℝ) : Prop := (f 62 < f 126)
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_if (r127 E) (n58 E) (n62 E) Iff.rfl
def P128 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_not (r128 E) (n58 E) (b127 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 129) ∧ P128 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n62 E) (b128 E)
def P131 (f : ℕ → ℝ) : Prop := P124 f ∧ P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and (r131 E) ((gt_zero (n62 E) rfl).trans (says_pos (b124 E))) (b130 E) (n62 E)
def P135 (f : ℕ → ℝ) : Prop := (f 62 < f 134)
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_if (r135 E) (n58 E) (n62 E) Iff.rfl
def P136 (f : ℕ → ℝ) : Prop := ¬P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_not (r136 E) (n58 E) (b135 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 137) ∧ P136 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n62 E) (b136 E)
def P139 (f : ℕ → ℝ) : Prop := P131 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n62 E) rfl).trans (says_pos (b131 E))) (b138 E) (n62 E)
def P143 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 142) ∧ P139 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and_not (r143 E) Iff.rfl (n62 E) (b139 E)
def P152 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 151) ∧ P143 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_and_not (r152 E) Iff.rfl (n62 E) (b143 E)
def P154 (f : ℕ → ℝ) : Prop := (f 62 < f 153)
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_if (r154 E) (n58 E) (n62 E) Iff.rfl
def P155 (f : ℕ → ℝ) : Prop := ¬P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_not (r155 E) (n58 E) (b154 E)
def P157 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 156) ∧ P155 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and_not (r157 E) Iff.rfl (n62 E) (b155 E)
def P162 (f : ℕ → ℝ) : Prop := (f 62 < f 161)
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_if (r162 E) (n58 E) (n62 E) Iff.rfl
def P163 (f : ℕ → ℝ) : Prop := ¬P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_not (r163 E) (n58 E) (b162 E)
def P164 (f : ℕ → ℝ) : Prop := P157 f ∧ P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and (r164 E) ((gt_zero (n62 E) rfl).trans (says_pos (b157 E))) (b163 E) (n62 E)
def P166 (f : ℕ → ℝ) : Prop := (f 62 < f 165)
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_if (r166 E) (n58 E) (n62 E) Iff.rfl
def P167 (f : ℕ → ℝ) : Prop := ¬P166 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_not (r167 E) (n58 E) (b166 E)
def P168 (f : ℕ → ℝ) : Prop := P164 f ∧ P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and (r168 E) ((gt_zero (n62 E) rfl).trans (says_pos (b164 E))) (b167 E) (n62 E)
def P173 (f : ℕ → ℝ) : Prop := (f 62 < f 172)
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_if (r173 E) (n58 E) (n62 E) Iff.rfl
def P174 (f : ℕ → ℝ) : Prop := ¬P173 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_not (r174 E) (n58 E) (b173 E)
def P175 (f : ℕ → ℝ) : Prop := P168 f ∧ P174 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and (r175 E) ((gt_zero (n62 E) rfl).trans (says_pos (b168 E))) (b174 E) (n62 E)
def P178 (f : ℕ → ℝ) : Prop := (f 62 < f 177)
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_if (r178 E) (n58 E) (n62 E) Iff.rfl
def P179 (f : ℕ → ℝ) : Prop := ¬P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_not (r179 E) (n58 E) (b178 E)
def P180 (f : ℕ → ℝ) : Prop := P175 f ∧ P179 f
theorem b180 (E : Eqs s u f) : Says (f 180) (P180 f) := says_and (r180 E) ((gt_zero (n62 E) rfl).trans (says_pos (b175 E))) (b179 E) (n62 E)
def P181 (f : ℕ → ℝ) : Prop := P152 f ∧ P180 f
theorem b181 (E : Eqs s u f) : Says (f 181) (P181 f) := says_and (r181 E) ((gt_zero (n62 E) rfl).trans (says_pos (b152 E))) (b180 E) (n62 E)
def P185 (f : ℕ → ℝ) : Prop := (f 62 < f 184)
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_if (r185 E) (n58 E) (n62 E) Iff.rfl
def P186 (f : ℕ → ℝ) : Prop := ¬P185 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_not (r186 E) (n58 E) (b185 E)
def P187 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 183) ∧ P186 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_and_not (r187 E) Iff.rfl (n62 E) (b186 E)
def P191 (f : ℕ → ℝ) : Prop := (f 62 < f 190)
theorem b191 (E : Eqs s u f) : Says (f 191) (P191 f) := says_if (r191 E) (n58 E) (n62 E) Iff.rfl
def P192 (f : ℕ → ℝ) : Prop := ¬P191 f
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_not (r192 E) (n58 E) (b191 E)
def P193 (f : ℕ → ℝ) : Prop := P187 f ∧ P192 f
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_and (r193 E) ((gt_zero (n62 E) rfl).trans (says_pos (b187 E))) (b192 E) (n62 E)
def P196 (f : ℕ → ℝ) : Prop := (f 62 < f 195)
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_if (r196 E) (n58 E) (n62 E) Iff.rfl
def P197 (f : ℕ → ℝ) : Prop := ¬P196 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_not (r197 E) (n58 E) (b196 E)
def P198 (f : ℕ → ℝ) : Prop := P193 f ∧ P197 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_and (r198 E) ((gt_zero (n62 E) rfl).trans (says_pos (b193 E))) (b197 E) (n62 E)
def P199 (f : ℕ → ℝ) : Prop := P181 f ∧ P198 f
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_and (r199 E) ((gt_zero (n62 E) rfl).trans (says_pos (b181 E))) (b198 E) (n62 E)
def P225 (f : ℕ → ℝ) : Prop := (f 62 < f 224)
theorem b225 (E : Eqs s u f) : Says (f 225) (P225 f) := says_if (r225 E) (n58 E) (n62 E) Iff.rfl
def P227 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 226) ∧ P225 f
theorem b227 (E : Eqs s u f) : Says (f 227) (P227 f) := says_and_not (r227 E) Iff.rfl (n62 E) (b225 E)
def P228 (f : ℕ → ℝ) : Prop := ¬(f 62 < f 6) ∧ P227 f
theorem b228 (E : Eqs s u f) : Says (f 228) (P228 f) := says_and_not (r228 E) Iff.rfl (n62 E) (b227 E)
def P229 (f : ℕ → ℝ) : Prop := P228 f ∧ P199 f
theorem b229 (E : Eqs s u f) : Says (f 229) (P229 f) := says_and (r229 E) ((gt_zero (n62 E) rfl).trans (says_pos (b228 E))) (b199 E) (n62 E)
def P241 (f : ℕ → ℝ) : Prop := ¬P229 f
theorem b241 (E : Eqs s u f) : Says (f 241) (P241 f) := says_unless (r241 E) (n62 E) (n58 E) ((gt_zero (n62 E) rfl).trans (says_pos (b229 E)))
theorem g0 (E : Eqs s u f) : ¬(f 62 < f 61) ↔ ((-1/50:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r61 E) (n60 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 62 < f 65) ↔ ((s 0) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r65 E) (l0 E) (n59 E))))
theorem g2 (E : Eqs s u f) : ¬(f 62 < f 69) ↔ ((-3/2:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r69 E) (n68 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 62 < f 72) ↔ ((s 1) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r72 E) (l1 E) (n67 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 62 < f 75) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((neg_of (r75 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 62 < f 78) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r78 E) (l2 E) (n58 E))))
theorem g6 (E : Eqs s u f) : ¬(f 62 < f 81) ↔ ((1/50:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r81 E) (n59 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 62 < f 85) ↔ ((u 0) ≤ (5:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r85 E) (l7 E) (n84 E))))
theorem g8 (E : Eqs s u f) : ¬(f 62 < f 88) ↔ ((1:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r88 E) (n58 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 62 < f 92) ↔ ((u 1) ≤ (100:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r92 E) (l8 E) (n91 E))))
theorem g10 (E : Eqs s u f) : ¬(f 62 < f 95) ↔ ((100:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r95 E) (n91 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 62 < f 99) ↔ ((u 2) ≤ (30000:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r99 E) (l9 E) (n98 E))))
theorem g12 (E : Eqs s u f) : ¬(f 62 < f 103) ↔ ((1/5000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r103 E) (n102 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 62 < f 107) ↔ ((u 3) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r107 E) (l10 E) (n106 E))))
theorem g14 (E : Eqs s u f) : ¬(f 62 < f 111) ↔ ((1/1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r111 E) (n110 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 62 < f 115) ↔ ((u 4) ≤ (9/500:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r115 E) (l11 E) (n114 E))))
theorem g16 (E : Eqs s u f) : ¬(f 62 < f 118) ↔ ((1/2:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r118 E) (n15 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 62 < f 122) ↔ ((u 5) ≤ (200:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r122 E) (l12 E) (n121 E))))
theorem g18 (E : Eqs s u f) : ¬(f 62 < f 126) ↔ ((1/100000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r126 E) (n125 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 62 < f 129) ↔ ((u 6) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r129 E) (l13 E) (n106 E))))
theorem g20 (E : Eqs s u f) : ¬(f 62 < f 134) ↔ ((-150:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r134 E) (n133 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 62 < f 137) ↔ ((u 7) ≤ (150:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r137 E) (l14 E) (n132 E))))
theorem g22 (E : Eqs s u f) : ¬(f 62 < f 226) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((neg_of (r226 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g23 (E : Eqs s u f) : ¬(f 62 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 : ℝ) : ((x0 * (1/20:ℝ)) - x1) = (((1/20:ℝ) * x0) - x1) := by field_identity
theorem g24 (E : Eqs s u f) : ¬(f 62 < f 142) ↔ (((1/20:ℝ) * (u 4)) ≤ (u 3)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r142 E) (mul_of (r141 E) (l11 E) (n140 E)) (l10 E)).trans (e2 (u 4) (u 3)))))
noncomputable def p47 (s u : ℕ → ℝ) : ℝ := ((u 6) * (u 6))
theorem t47 (E : Eqs s u f) : f 47 = (p47 s u) := (mul_of (r47 E) (l13 E) (l13 E))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((u 4) * (u 4))
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (mul_of (r23 E) (l11 E) (l11 E))
theorem e3 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 * (((x1 * x1) * (8:ℝ)) * (x2 + (x3 * x0)))) - (x4 * (x5 * x5))) = (((((8:ℝ) * (x1 ^ 2)) * (x2 + (x3 * x0))) * x0) - (x4 * (x5 ^ 2))) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 62 < f 151) ↔ (((((8:ℝ) * ((u 6) ^ 2)) * ((u 1) + ((u 2) * (u 3)))) * (u 3)) ≤ ((u 0) * ((u 4) ^ 2))) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r151 E) (mul_of (r149 E) (l10 E) (mul_of (r148 E) (mul_of (r145 E) (t47 E) (n144 E)) (add_of (r147 E) (l8 E) (mul_of (r146 E) (l9 E) (l10 E))))) (mul_of (r150 E) (l7 E) (t23 E))).trans (e3 (u 3) (u 6) (u 1) (u 2) (u 0) (u 4)))))
noncomputable def p16 (s u : ℕ → ℝ) : ℝ := ((u 6) * (1/2:ℝ))
theorem t16 (E : Eqs s u f) : f 16 = (p16 s u) := (mul_of (r16 E) (l13 E) (n15 E))
theorem e4 (x0 x1 x2 : ℝ) : (x0 + (x1 * (x2 * (1/2:ℝ)))) = (x0 + (((1/2:ℝ) * x2) * x1)) := by field_identity
theorem t20 (E : Eqs s u f) : f 20 = (c0 s u) := ((add_of (r20 E) (l0 E) (mul_of (r19 E) (l1 E) (t16 E))).trans (e4 (s 0) (s 1) (u 6)))
theorem g26 (E : Eqs s u f) : ¬(f 62 < f 153) ↔ ((-1/50:ℝ) ≤ (c0 s u)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r153 E) (n60 E) (t20 E))))
theorem g27 (E : Eqs s u f) : ¬(f 62 < f 156) ↔ ((c0 s u) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r156 E) (t20 E) (n59 E))))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((c0 s u) * (c0 s u))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (t20 E) (t20 E))
theorem e5 (x0 x1 : ℝ) : ((x0 * x0) + (x1 * x1)) = ((x1 ^ 2) + (x0 ^ 2)) := by field_identity
theorem t24 (E : Eqs s u f) : f 24 = (c1 s u) := ((add_of (r24 E) (t21 E) (t23 E)).trans (e5 (c0 s u) (u 4)))
theorem e6 (x0 x1 x2 : ℝ) : ((x0 * (x1 * x1)) * (x2⁻¹)) = ((x0 * (x1 ^ 2)) / x2) := by field_identity
theorem t26 (E : Eqs s u f) : f 26 = (c2 s u) := ((mul_of (r26 E) (mul_of (r22 E) (l10 E) (t21 E)) (rcp_of (r25 E) (t24 E))).trans (e6 (u 3) (c0 s u) (c1 s u)))
theorem t28 (E : Eqs s u f) : f 28 = (c4 s u) := (add_of (r28 E) (l8 E) (mul_of (r27 E) (l9 E) (t26 E)))
theorem e7 (x0 x1 x2 x3 : ℝ) : ((x0 * ((x1 * x1) * (x2 * (2:ℝ)))) * ((x3 * x3)⁻¹)) = (((((2:ℝ) * x2) * (x1 ^ 2)) * x0) / (x3 ^ 2)) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c3 s u) := ((mul_of (r35 E) (mul_of (r32 E) (t20 E) (mul_of (r31 E) (t23 E) (mul_of (r30 E) (l10 E) (n29 E)))) (rcp_of (r34 E) (mul_of (r33 E) (t24 E) (t24 E)))).trans (e7 (c0 s u) (u 4) (u 3) (c1 s u)))
theorem t36 (E : Eqs s u f) : f 36 = (c5 s u) := (mul_of (r36 E) (t28 E) (t35 E))
theorem e8 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 + (x1 * (x2 * (1/2:ℝ)))) * ((x3 - x4) - (x5 * x1))) * ((((x0 * x0) + (x2 * (x0 * x1))) + (((1/2:ℝ) * (x1 * x1)) * (x2 * x2)))⁻¹)) = (((x0 + (((1/2:ℝ) * x2) * x1)) * ((x3 - x4) - (x1 * x5))) / (((x0 ^ 2) + ((x0 * x1) * x2)) + (((1/2:ℝ) * (x1 ^ 2)) * (x2 ^ 2)))) := by field_identity
theorem t51 (E : Eqs s u f) : f 51 = (c6 s u) := ((mul_of (r51 E) (mul_of (r40 E) (add_of (r18 E) (l7 E) (mul_of (r17 E) (l12 E) (t16 E))) (sub_of (r39 E) (sub_of (r37 E) (l14 E) (t36 E)) (mul_of (r38 E) (l1 E) (l12 E)))) (rcp_of (r50 E) (add_of (r49 E) (add_of (r44 E) (mul_of (r41 E) (l7 E) (l7 E)) (mul_of (r43 E) (l13 E) (mul_of (r42 E) (l7 E) (l12 E)))) (mul_of (r48 E) (mul_of (r46 E) (n15 E) (mul_of (r45 E) (l12 E) (l12 E))) (t47 E))))).trans (e8 (u 0) (u 5) (u 6) (u 7) (c5 s u) (s 1)))
noncomputable def p52 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c6 s u))
theorem t52 (E : Eqs s u f) : f 52 = (p52 s u) := (mul_of (r52 E) (l13 E) (t51 E))
theorem t53 (E : Eqs s u f) : f 53 = (c7 s u) := (add_of (r53 E) (l1 E) (t52 E))
theorem t55 (E : Eqs s u f) : f 55 = (c8 s u) := (mul_of (r55 E) (n15 E) (add_of (r54 E) (l1 E) (t53 E)))
noncomputable def p159 (s u : ℕ → ℝ) : ℝ := ((u 6) * (4:ℝ))
theorem t159 (E : Eqs s u f) : f 159 = (p159 s u) := (mul_of (r159 E) (l13 E) (n158 E))
noncomputable def p160 (s u : ℕ → ℝ) : ℝ := ((c8 s u) * (p159 s u))
theorem t160 (E : Eqs s u f) : f 160 = (p160 s u) := (mul_of (r160 E) (t55 E) (t159 E))
theorem e9 (x0 x1 : ℝ) : ((-1/50:ℝ) - (x0 * (x1 * (4:ℝ)))) = ((-1/50:ℝ) - (((4:ℝ) * x1) * x0)) := by field_identity
theorem g28 (E : Eqs s u f) : ¬(f 62 < f 161) ↔ ((-1/50:ℝ) ≤ (((4:ℝ) * (u 6)) * (c8 s u))) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r161 E) (n60 E) (t160 E)).trans (e9 (c8 s u) (u 6)))))
theorem e10 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (1/50:ℝ)) = ((((4:ℝ) * x1) * x0) - (1/50:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 62 < f 165) ↔ ((((4:ℝ) * (u 6)) * (c8 s u)) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r165 E) (t160 E) (n59 E)).trans (e10 (c8 s u) (u 6)))))
noncomputable def p169 (s u : ℕ → ℝ) : ℝ := (-(u 6))
theorem t169 (E : Eqs s u f) : f 169 = (p169 s u) := (neg_of (r169 E) (l13 E))
theorem e11 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - (x2 - (-1/50:ℝ))) = (((-x1) * x0) - (x2 - (-1/50:ℝ))) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 62 < f 172) ↔ (((-(u 6)) * (c8 s u)) ≤ ((s 0) - (-1/50:ℝ))) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r172 E) (mul_of (r170 E) (t55 E) (t169 E)) (sub_of (r171 E) (l0 E) (n60 E))).trans (e11 (c8 s u) (u 6) (s 0)))))
noncomputable def p56 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c8 s u))
theorem t56 (E : Eqs s u f) : f 56 = (p56 s u) := (mul_of (r56 E) (l13 E) (t55 E))
theorem g31 (E : Eqs s u f) : ¬(f 62 < f 177) ↔ (((u 6) * (c8 s u)) ≤ ((1/50:ℝ) - (s 0))) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r177 E) (t56 E) (sub_of (r176 E) (n59 E) (l0 E)))))
noncomputable def p182 (s u : ℕ → ℝ) : ℝ := ((c6 s u) * (p159 s u))
theorem t182 (E : Eqs s u f) : f 182 = (p182 s u) := (mul_of (r182 E) (t51 E) (t159 E))
theorem e12 (x0 x1 : ℝ) : ((-3/2:ℝ) - (x0 * (x1 * (4:ℝ)))) = ((-3/2:ℝ) - (((4:ℝ) * x1) * x0)) := by field_identity
theorem g32 (E : Eqs s u f) : ¬(f 62 < f 183) ↔ ((-3/2:ℝ) ≤ (((4:ℝ) * (u 6)) * (c6 s u))) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r183 E) (n68 E) (t182 E)).trans (e12 (c6 s u) (u 6)))))
theorem e13 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (3/2:ℝ)) = ((((4:ℝ) * x1) * x0) - (3/2:ℝ)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 62 < f 184) ↔ ((((4:ℝ) * (u 6)) * (c6 s u)) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r184 E) (t182 E) (n67 E)).trans (e13 (c6 s u) (u 6)))))
theorem e14 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - (x2 - (-3/2:ℝ))) = (((-x1) * x0) - (x2 - (-3/2:ℝ))) := by field_identity
theorem g34 (E : Eqs s u f) : ¬(f 62 < f 190) ↔ (((-(u 6)) * (c6 s u)) ≤ ((s 1) - (-3/2:ℝ))) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff ((sub_of (r190 E) (mul_of (r188 E) (t51 E) (t169 E)) (sub_of (r189 E) (l1 E) (n68 E))).trans (e14 (c6 s u) (u 6) (s 1)))))
theorem g35 (E : Eqs s u f) : ¬(f 62 < f 195) ↔ (((u 6) * (c6 s u)) ≤ ((3/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r195 E) (t52 E) (sub_of (r194 E) (n67 E) (l1 E)))))
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (1/50:ℝ) := abs_le_of (r200 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (3/2:ℝ) := abs_le_of (r201 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (38/25:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (1:ℝ) := abs_le_of (r203 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (63/25:ℝ) := add_bound (r204 E) (m202 E h) (m203 E h) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (0:ℝ) := abs_le_of (r205 E) (l6 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (63/25:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (5:ℝ) := abs_le_of (r207 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (188/25:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (100:ℝ) := abs_le_of (r209 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (2688/25:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (30000:ℝ) := abs_le_of (r211 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (752688/25:ℝ) := add_bound (r212 E) (m210 E h) (m211 E h) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (1/200:ℝ) := abs_le_of (r213 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (1204301/40:ℝ) := add_bound (r214 E) (m212 E h) (m213 E h) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (9/500:ℝ) := abs_le_of (r215 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (30107543/1000:ℝ) := add_bound (r216 E) (m214 E h) (m215 E h) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (200:ℝ) := abs_le_of (r217 E) (l12 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (30307543/1000:ℝ) := add_bound (r218 E) (m216 E h) (m217 E h) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (1/200:ℝ) := abs_le_of (r219 E) (l13 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (7576887/250:ℝ) := add_bound (r220 E) (m218 E h) (m219 E h) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (150:ℝ) := abs_le_of (r221 E) (l14 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (7614387/250:ℝ) := add_bound (r222 E) (m220 E h) (m221 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P229 f) : Valid s u := by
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
  have q12 := q11.1
  have q13 := q11.2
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
  have q36 := q33.1
  have q37 := q33.2
  have q38 := q31.1
  have q39 := q31.2
  have q40 := q29.1
  have q41 := q29.2
  have q42 := q27.1
  have q43 := q27.2
  have q44 := q25.1
  have q45 := q25.2
  have q46 := q23.1
  have q47 := q23.2
  have q48 := q21.1
  have q49 := q21.2
  have q50 := q19.1
  have q51 := q19.2
  have q52 := q17.1
  have q53 := q17.2
  have q54 := q15.1
  have q55 := q15.2
  have q56 := q9.1
  have q57 := q9.2
  have q58 := q56.1
  have q59 := q56.2
  have q60 := q58.1
  have q61 := q58.2
  have q62 := q60.1
  have q63 := q60.2
  have q64 := q62.1
  have q65 := q62.2
  have q66 := q7.1
  have q67 := q7.2
  have q68 := q66.1
  have q69 := q66.2
  have q70 := q68.1
  have q71 := q68.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q35) (And.intro ((g1 E).1 q34) (And.intro ((g2 E).1 q37) (And.intro ((g3 E).1 q36) (And.intro ((g4 E).1 q39) (And.intro ((g5 E).1 q38) (And.intro ((g6 E).1 q41) ((g7 E).1 q40)))))))) (And.intro (And.intro ((g8 E).1 q43) (And.intro ((g9 E).1 q42) (And.intro ((g10 E).1 q45) (And.intro ((g11 E).1 q44) (And.intro ((g12 E).1 q47) (And.intro ((g13 E).1 q46) (And.intro ((g14 E).1 q49) ((g15 E).1 q48)))))))) (And.intro ((g16 E).1 q51) (And.intro ((g17 E).1 q50) (And.intro ((g18 E).1 q53) (And.intro ((g19 E).1 q52) (And.intro ((g20 E).1 q55) ((g21 E).1 q54)))))))) (And.intro (And.intro ((g22 E).1 q4) (And.intro ((g23 E).1 q2) (And.intro ((g24 E).1 q12) (And.intro ((g25 E).1 q10) (And.intro ((g26 E).1 q65) (And.intro ((g27 E).1 q64) (And.intro ((g28 E).1 q63) ((g29 E).1 q61)))))))) (And.intro ((g30 E).1 q59) (And.intro ((g31 E).1 q57) (And.intro ((g32 E).1 q70) (And.intro ((g33 E).1 q71) (And.intro ((g34 E).1 q69) ((g35 E).1 q67))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P229 f := by
  have v66 : P66 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v73 : P73 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v74 : P74 f := And.intro v66 v73
  have v79 : P79 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v80 : P80 f := And.intro v74 v79
  have v86 : P86 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v87 : P87 f := And.intro v80 v86
  have v93 : P93 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v94 : P94 f := And.intro v87 v93
  have v100 : P100 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v101 : P101 f := And.intro v94 v100
  have v108 : P108 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v109 : P109 f := And.intro v101 v108
  have v116 : P116 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v117 : P117 f := And.intro v109 v116
  have v123 : P123 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v124 : P124 f := And.intro v117 v123
  have v130 : P130 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v131 : P131 f := And.intro v124 v130
  have v138 : P138 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v139 : P139 f := And.intro v131 v138
  have v143 : P143 f := And.intro ((g24 E).2 h.2.1.2.2.1) v139
  have v152 : P152 f := And.intro ((g25 E).2 h.2.1.2.2.2.1) v143
  have v157 : P157 f := And.intro ((g27 E).2 h.2.1.2.2.2.2.2.1) ((g26 E).2 h.2.1.2.2.2.2.1)
  have v164 : P164 f := And.intro v157 ((g28 E).2 h.2.1.2.2.2.2.2.2.1)
  have v168 : P168 f := And.intro v164 ((g29 E).2 h.2.1.2.2.2.2.2.2.2)
  have v175 : P175 f := And.intro v168 ((g30 E).2 h.2.2.1)
  have v180 : P180 f := And.intro v175 ((g31 E).2 h.2.2.2.1)
  have v181 : P181 f := And.intro v152 v180
  have v187 : P187 f := And.intro ((g32 E).2 h.2.2.2.2.1) ((g33 E).2 h.2.2.2.2.2.1)
  have v193 : P193 f := And.intro v187 ((g34 E).2 h.2.2.2.2.2.2.1)
  have v198 : P198 f := And.intro v193 ((g35 E).2 h.2.2.2.2.2.2.2)
  have v199 : P199 f := And.intro v181 v198
  have v227 : P227 f := And.intro ((g22 E).2 h.2.1.1) ((gt_zero (n62 E) rfl).2 (fits (r224 E) (n223 E) (m222 E h) (by norm_num)))
  have v228 : P228 f := And.intro ((g23 E).2 h.2.1.2.1) v227
  have v229 : P229 f := And.intro v228 v199
  exact v229
theorem valid (E : Eqs s u f) : f 62 < f 229 ↔ Valid s u :=
  ((gt_zero (n62 E) rfl).trans (says_pos (b229 E))).trans ⟨back E, forth E⟩
theorem t57 (E : Eqs s u f) : f 57 = (c9 s u) := (add_of (r57 E) (l0 E) (t56 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 230 = (c9 s u) := (pick_yes (r230 E) (valid E) h).trans (t57 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 230 = (s 0) := (pick_no (r230 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 231 = (c10 s u) := (pick_yes (r231 E) (valid E) h).trans (t53 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 231 = (s 1) := (pick_no (r231 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t232 (E : Eqs s u f) : f 232 = (abs (c9 s u)) := (abs_of (r232 E) (t57 E))
theorem t234 (E : Eqs s u f) : f 234 = (c14 s u) := (unless_of (r234 E) ((not_congr (gt_zero (n62 E) rfl)).trans (le_iff (sub_of (r233 E) (l11 E) (t232 E)))) (l2 E) (n58 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 235 = (c14 s u) := (pick_yes (r235 E) (valid E) h).trans (t234 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 235 = (s 2) := (pick_no (r235 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 236 = (c11 s u) := (pick_yes (r236 E) (valid E) h).trans (t28 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 236 = (s 3) := (pick_no (r236 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 237 = (c12 s u) := (pick_yes (r237 E) (valid E) h).trans (t36 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 237 = (s 4) := (pick_no (r237 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e15 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t239 (E : Eqs s u f) : f 239 = (c13 s u) := ((mul_of (r239 E) (l12 E) (mul_of (r238 E) (t55 E) (t55 E))).trans (e15 (u 5) (c8 s u)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 240 = (c13 s u) := (pick_yes (r240 E) (valid E) h).trans (t239 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 240 = (s 5) := (pick_no (r240 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 241 = (0:ℝ) := (pick_yes (r241 E) (valid E) h).trans (n62 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 241 = (1:ℝ) := (pick_no (r241 E) (valid E) h).trans (n58 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 897559171625711007203888483078665322025103321896510876967820174848151224320 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1373447523011322193699516416593128065037770685461906929665489091266838528 k = true → prog.defR s u k := closed_sound (C := 1373447523011322193699516416593128065037770685461906929665489091266838528) (K := []) (N := [24, 33, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t24 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.1.2.2.2.2.2.2.1) 2) (Even.pow_nonneg (by decide) (c0 s u)))))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t24 (eqs s u)) (t24 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.1.2.2.2.2.2.2.1) 2) (Even.pow_nonneg (by decide) (c0 s u)))) (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.1.2.2.2.2.2.2.1) 2) (Even.pow_nonneg (by decide) (c0 s u))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (add_of (r44 (eqs s u)) (mul_of (r41 (eqs s u)) (l7 (eqs s u)) (l7 (eqs s u))) (mul_of (r43 (eqs s u)) (l13 (eqs s u)) (mul_of (r42 (eqs s u)) (l7 (eqs s u)) (l12 (eqs s u))))) (mul_of (r48 (eqs s u)) (mul_of (r46 (eqs s u)) (n15 (eqs s u)) (mul_of (r45 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t47 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.1.2.2.2.2.2.2.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1)))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1))) (show (0:ℝ) < (p47 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1))))))) trivial))) trivial
theorem d181 (s u : ℕ → ℝ) : prog.defR s u 181 := (defR_ite (k := 166) (c := .gt) (a := 152) (b := 62) (x := 180) (y := 62) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 3064991070313796175069015005834330618414930992870424576) (K := []) (N := [24, 33, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t24 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (c0 s u)))))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t24 (eqs s u)) (t24 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (c0 s u)))) (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (c0 s u))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (add_of (r44 (eqs s u)) (mul_of (r41 (eqs s u)) (l7 (eqs s u)) (l7 (eqs s u))) (mul_of (r43 (eqs s u)) (l13 (eqs s u)) (mul_of (r42 (eqs s u)) (l7 (eqs s u)) (l12 (eqs s u))))) (mul_of (r48 (eqs s u)) (mul_of (r46 (eqs s u)) (n15 (eqs s u)) (mul_of (r45 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t47 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.1.2.2)))) (show (0:ℝ) < (p47 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.2.1.2.2)))))))) trivial))) trivial 180 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 62 (by decide +kernel) (by decide +kernel))))
theorem d199 (s u : ℕ → ℝ) : prog.defR s u 199 := (defR_ite (k := 184) (c := .gt) (a := 181) (b := 62) (x := 198) (y := 62) wf (by decide +kernel) (by decide +kernel) (d181 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 803462892896716638756968084091412098000088771044849957699584) (K := []) (N := [24, 33, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t24 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (c0 s u)))))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t24 (eqs s u)) (t24 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (c0 s u)))) (show (0:ℝ) < (c1 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (c0 s u))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (add_of (r44 (eqs s u)) (mul_of (r41 (eqs s u)) (l7 (eqs s u)) (l7 (eqs s u))) (mul_of (r43 (eqs s u)) (l13 (eqs s u)) (mul_of (r42 (eqs s u)) (l7 (eqs s u)) (l12 (eqs s u))))) (mul_of (r48 (eqs s u)) (mul_of (r46 (eqs s u)) (n15 (eqs s u)) (mul_of (r45 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t47 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.1.2.2)))) (show (0:ℝ) < (p47 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n62 (eqs s u)) rfl).trans (says_pos (b181 (eqs s u)))).1 t0).1.2.2.1.2.2)))))))) trivial))) trivial 198 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 62 (by decide +kernel) (by decide +kernel))))
theorem d229 (s u : ℕ → ℝ) : prog.defR s u 229 := (defR_ite (k := 214) (c := .gt) (a := 228) (b := 62) (x := 199) (y := 62) wf (by decide +kernel) (by decide +kernel) (dU s u 228 (by decide +kernel) (by decide +kernel)) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t0 => (d199 s u)) (fun t0 => (dU s u 62 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 57 := dV h 57 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 215) (c := .gt) (a := 229) (b := 62) (x := 57) (y := 0) wf (by decide +kernel) (by decide +kernel) (d229 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 53 := dV h 53 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 216) (c := .gt) (a := 229) (b := 62) (x := 53) (y := 1) wf (by decide +kernel) (by decide +kernel) (d229 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 234 := dV h 234 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 220) (c := .gt) (a := 229) (b := 62) (x := 234) (y := 2) wf (by decide +kernel) (by decide +kernel) (d229 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 28 := dV h 28 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 221) (c := .gt) (a := 229) (b := 62) (x := 28) (y := 3) wf (by decide +kernel) (by decide +kernel) (d229 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 36 := dV h 36 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 222) (c := .gt) (a := 229) (b := 62) (x := 36) (y := 4) wf (by decide +kernel) (by decide +kernel) (d229 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 239 := dV h 239 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 225) (c := .gt) (a := 229) (b := 62) (x := 239) (y := 5) wf (by decide +kernel) (by decide +kernel) (d229 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 62 := dV h 62 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 226) (c := .gt) (a := 229) (b := 62) (x := 62) (y := 58) wf (by decide +kernel) (by decide +kernel) (d229 s u) (dU s u 62 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 58 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 8 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 8 6 Valid next := judged

#print axioms verdict
