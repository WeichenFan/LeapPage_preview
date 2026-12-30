import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract sticky_push_button, SHA-256 aadc09053b76b688ead72b47414d7c53239cee1d8627ee14be37ceaef9d209b6. `s j` are the states, `u k` the inputs:
(s 0) x_btn
(s 1) v_btn
(s 2) contact_closed
(s 3) F_dome
(s 4) F_finger
(s 5) P_diss
(s 6) invalid
(u 0) m_btn
(u 1) F_arch
(u 2) k_ret
(u 3) h_dome
(u 4) c_stick
(u 5) dt
(u 6) F_press
-/

/-- x_mid -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((s 0) + (((1/2:ℝ) * (u 5)) * (s 1)))
/-- X_n -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((c0 s u) / (u 3))
/-- F_dm -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((((u 1) * (c1 s u)) * ((1:ℝ) - (c1 s u))) * ((2:ℝ) - (c1 s u))) + ((u 2) * (c0 s u)))
/-- r_v -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((u 0) + (((1/2:ℝ) * (u 5)) * (u 4))) * (((u 6) - (c2 s u)) - ((u 4) * (s 1)))) / ((((u 0) ^ 2) + (((u 0) * (u 4)) * (u 5))) + (((1/2:ℝ) * ((u 4) ^ 2)) * ((u 5) ^ 2))))
/-- v_next -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c3 s u)))
/-- r_x -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((1/2:ℝ) * ((s 1) + (c4 s u)))
/-- next.x_btn -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (c5 s u)))
/-- next.v_btn -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c3 s u)))
/-- next.F_dome -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.F_finger -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((c2 s u) + ((u 4) * (c4 s u)))
/-- next.P_diss -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((u 4) * ((c5 s u) ^ 2))
/-- next.contact_closed -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (sel (((3/2:ℝ) * (u 3)) ≤ (c6 s u)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/500:ℝ)) ∧ ((-1:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/500:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/5:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (40:ℝ)) ∧ ((200:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (20000:ℝ)) ∧ ((1/2000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/400:ℝ)) ∧ ((1/10:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (200:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/500:ℝ)) ∧ ((0:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (60:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((27/25:ℝ) * (u 1)) ≤ (((4:ℝ) * (u 2)) * (u 3))) ∧ ((((4:ℝ) * ((u 5) ^ 2)) * (((2:ℝ) * (u 1)) + ((u 2) * (u 3)))) ≤ ((u 0) * (u 3))) ∧ ((s 0) ≤ ((2:ℝ) * (u 3))) ∧ ((0:ℝ) ≤ (c0 s u)) ∧ ((c0 s u) ≤ ((2:ℝ) * (u 3))) ∧ ((((-(3:ℝ)) * (u 5)) * (c5 s u)) ≤ ((2:ℝ) * (u 3)))
def Requires1 (s u : ℕ → ℝ) : Prop := ((((4:ℝ) * (u 5)) * (c5 s u)) ≤ ((2:ℝ) * (u 3))) ∧ (((-(u 5)) * (c5 s u)) ≤ (s 0)) ∧ (((u 5) * (c5 s u)) ≤ (((2:ℝ) * (u 3)) - (s 0))) ∧ ((-1:ℝ) ≤ (((4:ℝ) * (u 5)) * (c3 s u))) ∧ ((((4:ℝ) * (u 5)) * (c3 s u)) ≤ (1:ℝ)) ∧ (((-(u 5)) * (c3 s u)) ≤ ((s 1) - (-1:ℝ))) ∧ (((u 5) * (c3 s u)) ≤ ((1:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c6 s u), (c7 s u), (c11 s u), (c8 s u), (c9 s u), (c10 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 7, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 12 14,
    .bin .mul 11 15,
    .bin .add 7 16,
    .bin .mul 1 15,
    .bin .add 0 18,
    .una .rcp 10,
    .bin .mul 19 20,
    .bin .mul 8 21,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 23 21,
    .bin .mul 22 24,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 26 21,
    .bin .mul 25 27,
    .bin .mul 9 19,
    .bin .add 28 29,
    .bin .sub 13 30,
    .bin .mul 1 11,
    .bin .sub 31 32,
    .bin .mul 17 33,
    .bin .mul 7 7,
    .bin .mul 7 11,
    .bin .mul 12 36,
    .bin .add 35 37,
    .bin .mul 11 11,
    .bin .mul 14 39,
    .bin .mul 12 12,
    .bin .mul 40 41,
    .bin .add 38 42,
    .una .rcp 43,
    .bin .mul 34 44,
    .bin .mul 12 45,
    .bin .add 1 46,
    .bin .add 1 47,
    .bin .mul 14 48,
    .bin .mul 12 49,
    .bin .add 0 50,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 53 52 23 52,
    .bin .sub 23 54,
    .lit 0x3f789374bc6a7efa (3) 500,
    .bin .sub 0 56,
    .ite .gt 57 52 52 55,
    .lit 0xbff0000000000000 (-1) 1,
    .bin .sub 59 1,
    .ite .gt 60 52 23 52,
    .bin .sub 23 61,
    .bin .sub 1 23,
    .ite .gt 63 52 52 62,
    .ite .gt 58 52 64 52,
    .una .neg 2,
    .ite .gt 66 52 23 52,
    .bin .sub 23 67,
    .bin .sub 2 23,
    .ite .gt 69 52 52 68,
    .ite .gt 65 52 70 52,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 72 7,
    .ite .gt 73 52 23 52,
    .bin .sub 23 74,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 7 76,
    .ite .gt 77 52 52 75,
    .ite .gt 71 52 78 52,
    .bin .sub 23 8,
    .ite .gt 80 52 23 52,
    .bin .sub 23 81,
    .lit 0x4044000000000000 (40) 1,
    .bin .sub 8 83,
    .ite .gt 84 52 52 82,
    .ite .gt 79 52 85 52,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 87 9,
    .ite .gt 88 52 23 52,
    .bin .sub 23 89,
    .lit 0x40d3880000000000 (20000) 1,
    .bin .sub 9 91,
    .ite .gt 92 52 52 90,
    .ite .gt 86 52 93 52,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 95 10,
    .ite .gt 96 52 23 52,
    .bin .sub 23 97,
    .lit 0x3f647ae147ae147b (1) 400,
    .bin .sub 10 99,
    .ite .gt 100 52 52 98,
    .ite .gt 94 52 101 52,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 103 11,
    .ite .gt 104 52 23 52,
    .bin .sub 23 105,
    .bin .sub 11 87,
    .ite .gt 107 52 52 106,
    .ite .gt 102 52 108 52,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 110 12,
    .ite .gt 111 52 23 52,
    .bin .sub 23 112,
    .bin .sub 12 72,
    .ite .gt 114 52 52 113,
    .ite .gt 109 52 115 52,
    .una .neg 13,
    .ite .gt 117 52 23 52,
    .bin .sub 23 118,
    .lit 0x404e000000000000 (60) 1,
    .bin .sub 13 120,
    .ite .gt 121 52 52 119,
    .ite .gt 116 52 122 52,
    .lit 0x3ff147ae147ae148 (27) 25,
    .bin .mul 8 124,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 9 126,
    .bin .mul 10 127,
    .bin .sub 125 128,
    .ite .gt 129 52 52 123,
    .bin .mul 41 126,
    .bin .mul 8 26,
    .bin .mul 9 10,
    .bin .add 132 133,
    .bin .mul 131 134,
    .bin .mul 7 10,
    .bin .sub 135 136,
    .ite .gt 137 52 52 130,
    .bin .mul 10 26,
    .bin .sub 0 139,
    .ite .gt 140 52 23 52,
    .bin .sub 23 141,
    .una .neg 19,
    .ite .gt 143 52 52 142,
    .bin .sub 19 139,
    .ite .gt 145 52 52 144,
    .lit 0xc008000000000000 (-3) 1,
    .bin .mul 12 147,
    .bin .mul 49 148,
    .bin .sub 149 139,
    .ite .gt 150 52 23 52,
    .bin .sub 23 151,
    .ite .gt 146 52 152 52,
    .bin .mul 12 126,
    .bin .mul 49 154,
    .bin .sub 155 139,
    .ite .gt 156 52 23 52,
    .bin .sub 23 157,
    .ite .gt 153 52 158 52,
    .una .neg 12,
    .bin .mul 49 160,
    .bin .sub 161 0,
    .ite .gt 162 52 23 52,
    .bin .sub 23 163,
    .ite .gt 159 52 164 52,
    .bin .sub 139 0,
    .bin .sub 50 166,
    .ite .gt 167 52 23 52,
    .bin .sub 23 168,
    .ite .gt 165 52 169 52,
    .ite .gt 138 52 170 52,
    .bin .mul 45 154,
    .bin .sub 59 172,
    .bin .sub 172 23,
    .ite .gt 174 52 23 52,
    .bin .sub 23 175,
    .ite .gt 173 52 52 176,
    .bin .mul 45 160,
    .bin .sub 1 59,
    .bin .sub 178 179,
    .ite .gt 180 52 23 52,
    .bin .sub 23 181,
    .ite .gt 177 52 182 52,
    .bin .sub 23 1,
    .bin .sub 46 184,
    .ite .gt 185 52 23 52,
    .bin .sub 23 186,
    .ite .gt 183 52 187 52,
    .ite .gt 171 52 188 52,
    .una .abs 0,
    .una .abs 1,
    .bin .add 190 191,
    .una .abs 2,
    .bin .add 192 193,
    .una .abs 6,
    .bin .add 194 195,
    .una .abs 7,
    .bin .add 196 197,
    .una .abs 8,
    .bin .add 198 199,
    .una .abs 9,
    .bin .add 200 201,
    .una .abs 10,
    .bin .add 202 203,
    .una .abs 11,
    .bin .add 204 205,
    .una .abs 12,
    .bin .add 206 207,
    .una .abs 13,
    .bin .add 208 209,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 211 210,
    .ite .gt 212 52 23 52,
    .una .neg 6,
    .ite .gt 214 52 52 213,
    .ite .gt 6 52 52 215,
    .ite .gt 216 52 189 52,
    .ite .gt 217 52 51 0,
    .ite .gt 217 52 47 1,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .mul 10 220,
    .bin .sub 221 51,
    .ite .gt 222 52 2 23,
    .ite .gt 217 52 223 2,
    .ite .gt 217 52 30 3,
    .bin .mul 11 47,
    .bin .add 30 226,
    .ite .gt 217 52 227 4,
    .bin .mul 49 49,
    .bin .mul 11 229,
    .ite .gt 217 52 230 5,
    .ite .gt 217 52 52 23,
    .lit 0x3f789374bc6a7efa (3458764513820541) 576460752303423488,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3f647ae147ae147b (5764607523034235) 2305843009213693952,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [218, 219, 224, 225, 228, 231, 232], [⟨.ge, 0, 52⟩, ⟨.le, 0, 233⟩, ⟨.ge, 1, 59⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 52⟩, ⟨.le, 2, 23⟩, ⟨.ge, 6, 52⟩, ⟨.le, 6, 52⟩, ⟨.ge, 7, 234⟩, ⟨.le, 7, 235⟩, ⟨.ge, 8, 23⟩, ⟨.le, 8, 83⟩, ⟨.ge, 9, 87⟩, ⟨.le, 9, 91⟩, ⟨.ge, 10, 236⟩, ⟨.le, 10, 237⟩, ⟨.ge, 11, 238⟩, ⟨.le, 11, 87⟩, ⟨.ge, 12, 239⟩, ⟨.le, 12, 234⟩, ⟨.ge, 13, 52⟩, ⟨.le, 13, 120⟩]⟩

def B0 : List Node := [.lit 0x3fe0000000000000 (1) 2, .bin .mul 12 14, .bin .mul 11 15, .bin .add 7 16, .bin .mul 1 15, .bin .add 0 18, .una .rcp 10, .bin .mul 19 20, .bin .mul 8 21, .lit 0x3ff0000000000000 (1) 1, .bin .sub 23 21, .bin .mul 22 24, .lit 0x4000000000000000 (2) 1, .bin .sub 26 21, .bin .mul 25 27, .bin .mul 9 19, .bin .add 28 29, .bin .sub 13 30, .bin .mul 1 11, .bin .sub 31 32, .bin .mul 17 33, .bin .mul 7 7, .bin .mul 7 11, .bin .mul 12 36, .bin .add 35 37]
def B1 : List Node := [.bin .mul 11 11, .bin .mul 14 39, .bin .mul 12 12, .bin .mul 40 41, .bin .add 38 42, .una .rcp 43, .bin .mul 34 44, .bin .mul 12 45, .bin .add 1 46, .bin .add 1 47, .bin .mul 14 48, .bin .mul 12 49, .bin .add 0 50, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 53 52 23 52, .bin .sub 23 54, .lit 0x3f789374bc6a7efa (3) 500, .bin .sub 0 56, .ite .gt 57 52 52 55, .lit 0xbff0000000000000 (-1) 1, .bin .sub 59 1, .ite .gt 60 52 23 52, .bin .sub 23 61, .bin .sub 1 23]
def B2 : List Node := [.ite .gt 63 52 52 62, .ite .gt 58 52 64 52, .una .neg 2, .ite .gt 66 52 23 52, .bin .sub 23 67, .bin .sub 2 23, .ite .gt 69 52 52 68, .ite .gt 65 52 70 52, .lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 72 7, .ite .gt 73 52 23 52, .bin .sub 23 74, .lit 0x3fc999999999999a (1) 5, .bin .sub 7 76, .ite .gt 77 52 52 75, .ite .gt 71 52 78 52, .bin .sub 23 8, .ite .gt 80 52 23 52, .bin .sub 23 81, .lit 0x4044000000000000 (40) 1, .bin .sub 8 83, .ite .gt 84 52 52 82, .ite .gt 79 52 85 52, .lit 0x4069000000000000 (200) 1, .bin .sub 87 9]
def B3 : List Node := [.ite .gt 88 52 23 52, .bin .sub 23 89, .lit 0x40d3880000000000 (20000) 1, .bin .sub 9 91, .ite .gt 92 52 52 90, .ite .gt 86 52 93 52, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 95 10, .ite .gt 96 52 23 52, .bin .sub 23 97, .lit 0x3f647ae147ae147b (1) 400, .bin .sub 10 99, .ite .gt 100 52 52 98, .ite .gt 94 52 101 52, .lit 0x3fb999999999999a (1) 10, .bin .sub 103 11, .ite .gt 104 52 23 52, .bin .sub 23 105, .bin .sub 11 87, .ite .gt 107 52 52 106, .ite .gt 102 52 108 52, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 110 12, .ite .gt 111 52 23 52, .bin .sub 23 112]
def B4 : List Node := [.bin .sub 12 72, .ite .gt 114 52 52 113, .ite .gt 109 52 115 52, .una .neg 13, .ite .gt 117 52 23 52, .bin .sub 23 118, .lit 0x404e000000000000 (60) 1, .bin .sub 13 120, .ite .gt 121 52 52 119, .ite .gt 116 52 122 52, .lit 0x3ff147ae147ae148 (27) 25, .bin .mul 8 124, .lit 0x4010000000000000 (4) 1, .bin .mul 9 126, .bin .mul 10 127, .bin .sub 125 128, .ite .gt 129 52 52 123, .bin .mul 41 126, .bin .mul 8 26, .bin .mul 9 10, .bin .add 132 133, .bin .mul 131 134, .bin .mul 7 10, .bin .sub 135 136, .ite .gt 137 52 52 130]
def B5 : List Node := [.bin .mul 10 26, .bin .sub 0 139, .ite .gt 140 52 23 52, .bin .sub 23 141, .una .neg 19, .ite .gt 143 52 52 142, .bin .sub 19 139, .ite .gt 145 52 52 144, .lit 0xc008000000000000 (-3) 1, .bin .mul 12 147, .bin .mul 49 148, .bin .sub 149 139, .ite .gt 150 52 23 52, .bin .sub 23 151, .ite .gt 146 52 152 52, .bin .mul 12 126, .bin .mul 49 154, .bin .sub 155 139, .ite .gt 156 52 23 52, .bin .sub 23 157, .ite .gt 153 52 158 52, .una .neg 12, .bin .mul 49 160, .bin .sub 161 0, .ite .gt 162 52 23 52]
def B6 : List Node := [.bin .sub 23 163, .ite .gt 159 52 164 52, .bin .sub 139 0, .bin .sub 50 166, .ite .gt 167 52 23 52, .bin .sub 23 168, .ite .gt 165 52 169 52, .ite .gt 138 52 170 52, .bin .mul 45 154, .bin .sub 59 172, .bin .sub 172 23, .ite .gt 174 52 23 52, .bin .sub 23 175, .ite .gt 173 52 52 176, .bin .mul 45 160, .bin .sub 1 59, .bin .sub 178 179, .ite .gt 180 52 23 52, .bin .sub 23 181, .ite .gt 177 52 182 52, .bin .sub 23 1, .bin .sub 46 184, .ite .gt 185 52 23 52, .bin .sub 23 186, .ite .gt 183 52 187 52]
def B7 : List Node := [.ite .gt 171 52 188 52, .una .abs 0, .una .abs 1, .bin .add 190 191, .una .abs 2, .bin .add 192 193, .una .abs 6, .bin .add 194 195, .una .abs 7, .bin .add 196 197, .una .abs 8, .bin .add 198 199, .una .abs 9, .bin .add 200 201, .una .abs 10, .bin .add 202 203, .una .abs 11, .bin .add 204 205, .una .abs 12, .bin .add 206 207, .una .abs 13, .bin .add 208 209, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 211 210, .ite .gt 212 52 23 52]
def B8 : List Node := [.una .neg 6, .ite .gt 214 52 52 213, .ite .gt 6 52 52 215, .ite .gt 216 52 189 52, .ite .gt 217 52 51 0, .ite .gt 217 52 47 1, .lit 0x3ff8000000000000 (3) 2, .bin .mul 10 220, .bin .sub 221 51, .ite .gt 222 52 2 23, .ite .gt 217 52 223 2, .ite .gt 217 52 30 3, .bin .mul 11 47, .bin .add 30 226, .ite .gt 217 52 227 4, .bin .mul 49 49, .bin .mul 11 229, .ite .gt 217 52 230 5, .ite .gt 217 52 52 23, .lit 0x3f789374bc6a7efa (3458764513820541) 576460752303423488, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3f647ae147ae147b (5764607523034235) 2305843009213693952, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968]
def B9 : List Node := [.lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
  input : ∀ k < 7, f (7 + k) = u k
  rows : Rows f T0 14
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 14 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 14 ∧ Rows f T1 39 := rows_append B0 T1 14 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 39 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 39 ∧ Rows f T2 64 := rows_append B1 T2 39 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 64 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 64 ∧ Rows f T3 89 := rows_append B2 T3 64 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 89 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 89 ∧ Rows f T4 114 := rows_append B3 T4 89 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 114 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 114 ∧ Rows f T5 139 := rows_append B4 T5 114 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 139 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 139 ∧ Rows f T6 164 := rows_append B5 T6 139 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 164 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 164 ∧ Rows f T7 189 := rows_append B6 T7 164 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 189 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 189 ∧ Rows f T8 214 := rows_append B7 T8 189 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 214 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 214 ∧ Rows f T9 239 := rows_append B8 T9 214 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 239 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 14 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 15 = f 12 * f 14 ∧ f 16 = f 11 * f 15 ∧ f 17 = f 7 + f 16 ∧ f 18 = f 1 * f 15 ∧ f 19 = f 0 + f 18 ∧ f 20 = (f 10)⁻¹ ∧ f 21 = f 19 * f 20 ∧ f 22 = f 8 * f 21 ∧ f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 24 = f 23 - f 21 ∧ f 25 = f 22 * f 24 ∧ f 26 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 26 - f 21 ∧ f 28 = f 25 * f 27 ∧ f 29 = f 9 * f 19 ∧ f 30 = f 28 + f 29 ∧ f 31 = f 13 - f 30 ∧ f 32 = f 1 * f 11 ∧ f 33 = f 31 - f 32 ∧ f 34 = f 17 * f 33 ∧ f 35 = f 7 * f 7 ∧ f 36 = f 7 * f 11 ∧ f 37 = f 12 * f 36 ∧ f 38 = f 35 + f 37 ∧ True := (k0 E).1
theorem r14 (E : Eqs s u f) : f 14 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).1
theorem r15 (E : Eqs s u f) : f 15 = f 12 * f 14 := (S0 E).2.1
theorem r16 (E : Eqs s u f) : f 16 = f 11 * f 15 := (S0 E).2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 7 + f 16 := (S0 E).2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 1 * f 15 := (S0 E).2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 0 + f 18 := (S0 E).2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (f 10)⁻¹ := (S0 E).2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 19 * f 20 := (S0 E).2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 8 * f 21 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 23 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 22 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 25 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 9 * f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 28 + f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 13 - f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 1 * f 11 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 31 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 17 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 7 * f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 7 * f 11 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 12 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 35 + f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 39 = f 11 * f 11 ∧ f 40 = f 14 * f 39 ∧ f 41 = f 12 * f 12 ∧ f 42 = f 40 * f 41 ∧ f 43 = f 38 + f 42 ∧ f 44 = (f 43)⁻¹ ∧ f 45 = f 34 * f 44 ∧ f 46 = f 12 * f 45 ∧ f 47 = f 1 + f 46 ∧ f 48 = f 1 + f 47 ∧ f 49 = f 14 * f 48 ∧ f 50 = f 12 * f 49 ∧ f 51 = f 0 + f 50 ∧ f 52 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 53 = -f 0 ∧ f 54 = sel (f 52 < f 53) (f 23) (f 52) ∧ f 55 = f 23 - f 54 ∧ f 56 = (((3) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 57 = f 0 - f 56 ∧ f 58 = sel (f 52 < f 57) (f 52) (f 55) ∧ f 59 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 60 = f 59 - f 1 ∧ f 61 = sel (f 52 < f 60) (f 23) (f 52) ∧ f 62 = f 23 - f 61 ∧ f 63 = f 1 - f 23 ∧ True := (k1 E).1
theorem r39 (E : Eqs s u f) : f 39 = f 11 * f 11 := (S1 E).1
theorem r40 (E : Eqs s u f) : f 40 = f 14 * f 39 := (S1 E).2.1
theorem r41 (E : Eqs s u f) : f 41 = f 12 * f 12 := (S1 E).2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 40 * f 41 := (S1 E).2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 38 + f 42 := (S1 E).2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = (f 43)⁻¹ := (S1 E).2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 34 * f 44 := (S1 E).2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 12 * f 45 := (S1 E).2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 1 + f 46 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 1 + f 47 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 14 * f 48 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 12 * f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 0 + f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 52 < f 53) (f 23) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 23 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((3) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 0 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 52 < f 57) (f 52) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 59 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 52 < f 60) (f 23) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 23 - f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 1 - f 23 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 64 = sel (f 52 < f 63) (f 52) (f 62) ∧ f 65 = sel (f 52 < f 58) (f 64) (f 52) ∧ f 66 = -f 2 ∧ f 67 = sel (f 52 < f 66) (f 23) (f 52) ∧ f 68 = f 23 - f 67 ∧ f 69 = f 2 - f 23 ∧ f 70 = sel (f 52 < f 69) (f 52) (f 68) ∧ f 71 = sel (f 52 < f 65) (f 70) (f 52) ∧ f 72 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 73 = f 72 - f 7 ∧ f 74 = sel (f 52 < f 73) (f 23) (f 52) ∧ f 75 = f 23 - f 74 ∧ f 76 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 77 = f 7 - f 76 ∧ f 78 = sel (f 52 < f 77) (f 52) (f 75) ∧ f 79 = sel (f 52 < f 71) (f 78) (f 52) ∧ f 80 = f 23 - f 8 ∧ f 81 = sel (f 52 < f 80) (f 23) (f 52) ∧ f 82 = f 23 - f 81 ∧ f 83 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = f 8 - f 83 ∧ f 85 = sel (f 52 < f 84) (f 52) (f 82) ∧ f 86 = sel (f 52 < f 79) (f 85) (f 52) ∧ f 87 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 88 = f 87 - f 9 ∧ True := (k2 E).1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 52 < f 63) (f 52) (f 62) := (S2 E).1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 52 < f 58) (f 64) (f 52) := (S2 E).2.1
theorem r66 (E : Eqs s u f) : f 66 = -f 2 := (S2 E).2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 52 < f 66) (f 23) (f 52) := (S2 E).2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 23 - f 67 := (S2 E).2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 2 - f 23 := (S2 E).2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 52 < f 69) (f 52) (f 68) := (S2 E).2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 52 < f 65) (f 70) (f 52) := (S2 E).2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 72 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 52 < f 73) (f 23) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 23 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 7 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 52 < f 77) (f 52) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 52 < f 71) (f 78) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 23 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 52 < f 80) (f 23) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 23 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 8 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 52 < f 84) (f 52) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 52 < f 79) (f 85) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 89 = sel (f 52 < f 88) (f 23) (f 52) ∧ f 90 = f 23 - f 89 ∧ f 91 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 9 - f 91 ∧ f 93 = sel (f 52 < f 92) (f 52) (f 90) ∧ f 94 = sel (f 52 < f 86) (f 93) (f 52) ∧ f 95 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 96 = f 95 - f 10 ∧ f 97 = sel (f 52 < f 96) (f 23) (f 52) ∧ f 98 = f 23 - f 97 ∧ f 99 = (((1) : ℤ) : ℝ) / ((400 : ℕ) : ℝ) ∧ f 100 = f 10 - f 99 ∧ f 101 = sel (f 52 < f 100) (f 52) (f 98) ∧ f 102 = sel (f 52 < f 94) (f 101) (f 52) ∧ f 103 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 104 = f 103 - f 11 ∧ f 105 = sel (f 52 < f 104) (f 23) (f 52) ∧ f 106 = f 23 - f 105 ∧ f 107 = f 11 - f 87 ∧ f 108 = sel (f 52 < f 107) (f 52) (f 106) ∧ f 109 = sel (f 52 < f 102) (f 108) (f 52) ∧ f 110 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 111 = f 110 - f 12 ∧ f 112 = sel (f 52 < f 111) (f 23) (f 52) ∧ f 113 = f 23 - f 112 ∧ True := (k3 E).1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 52 < f 88) (f 23) (f 52) := (S3 E).1
theorem r90 (E : Eqs s u f) : f 90 = f 23 - f 89 := (S3 E).2.1
theorem r91 (E : Eqs s u f) : f 91 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 9 - f 91 := (S3 E).2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 52 < f 92) (f 52) (f 90) := (S3 E).2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 52 < f 86) (f 93) (f 52) := (S3 E).2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 95 - f 10 := (S3 E).2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 52 < f 96) (f 23) (f 52) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 23 - f 97 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((1) : ℤ) : ℝ) / ((400 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 10 - f 99 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 52 < f 100) (f 52) (f 98) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 52 < f 94) (f 101) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 103 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 52 < f 104) (f 23) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 23 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 11 - f 87 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 52 < f 107) (f 52) (f 106) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 52 < f 102) (f 108) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 110 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 52 < f 111) (f 23) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 23 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 114 = f 12 - f 72 ∧ f 115 = sel (f 52 < f 114) (f 52) (f 113) ∧ f 116 = sel (f 52 < f 109) (f 115) (f 52) ∧ f 117 = -f 13 ∧ f 118 = sel (f 52 < f 117) (f 23) (f 52) ∧ f 119 = f 23 - f 118 ∧ f 120 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 121 = f 13 - f 120 ∧ f 122 = sel (f 52 < f 121) (f 52) (f 119) ∧ f 123 = sel (f 52 < f 116) (f 122) (f 52) ∧ f 124 = (((27) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 125 = f 8 * f 124 ∧ f 126 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 127 = f 9 * f 126 ∧ f 128 = f 10 * f 127 ∧ f 129 = f 125 - f 128 ∧ f 130 = sel (f 52 < f 129) (f 52) (f 123) ∧ f 131 = f 41 * f 126 ∧ f 132 = f 8 * f 26 ∧ f 133 = f 9 * f 10 ∧ f 134 = f 132 + f 133 ∧ f 135 = f 131 * f 134 ∧ f 136 = f 7 * f 10 ∧ f 137 = f 135 - f 136 ∧ f 138 = sel (f 52 < f 137) (f 52) (f 130) ∧ True := (k4 E).1
theorem r114 (E : Eqs s u f) : f 114 = f 12 - f 72 := (S4 E).1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 52 < f 114) (f 52) (f 113) := (S4 E).2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 52 < f 109) (f 115) (f 52) := (S4 E).2.2.1
theorem r117 (E : Eqs s u f) : f 117 = -f 13 := (S4 E).2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 52 < f 117) (f 23) (f 52) := (S4 E).2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 23 - f 118 := (S4 E).2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 13 - f 120 := (S4 E).2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 52 < f 121) (f 52) (f 119) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 52 < f 116) (f 122) (f 52) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((27) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 8 * f 124 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 9 * f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 10 * f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 125 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 52 < f 129) (f 52) (f 123) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 41 * f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 8 * f 26 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 9 * f 10 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 132 + f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 131 * f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 7 * f 10 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 135 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 52 < f 137) (f 52) (f 130) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 139 = f 10 * f 26 ∧ f 140 = f 0 - f 139 ∧ f 141 = sel (f 52 < f 140) (f 23) (f 52) ∧ f 142 = f 23 - f 141 ∧ f 143 = -f 19 ∧ f 144 = sel (f 52 < f 143) (f 52) (f 142) ∧ f 145 = f 19 - f 139 ∧ f 146 = sel (f 52 < f 145) (f 52) (f 144) ∧ f 147 = (((-3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 148 = f 12 * f 147 ∧ f 149 = f 49 * f 148 ∧ f 150 = f 149 - f 139 ∧ f 151 = sel (f 52 < f 150) (f 23) (f 52) ∧ f 152 = f 23 - f 151 ∧ f 153 = sel (f 52 < f 146) (f 152) (f 52) ∧ f 154 = f 12 * f 126 ∧ f 155 = f 49 * f 154 ∧ f 156 = f 155 - f 139 ∧ f 157 = sel (f 52 < f 156) (f 23) (f 52) ∧ f 158 = f 23 - f 157 ∧ f 159 = sel (f 52 < f 153) (f 158) (f 52) ∧ f 160 = -f 12 ∧ f 161 = f 49 * f 160 ∧ f 162 = f 161 - f 0 ∧ f 163 = sel (f 52 < f 162) (f 23) (f 52) ∧ True := (k5 E).1
theorem r139 (E : Eqs s u f) : f 139 = f 10 * f 26 := (S5 E).1
theorem r140 (E : Eqs s u f) : f 140 = f 0 - f 139 := (S5 E).2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 52 < f 140) (f 23) (f 52) := (S5 E).2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 23 - f 141 := (S5 E).2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = -f 19 := (S5 E).2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 52 < f 143) (f 52) (f 142) := (S5 E).2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 19 - f 139 := (S5 E).2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 52 < f 145) (f 52) (f 144) := (S5 E).2.2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = (((-3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 12 * f 147 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 49 * f 148 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 149 - f 139 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 52 < f 150) (f 23) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 23 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 52 < f 146) (f 152) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 12 * f 126 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 49 * f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 155 - f 139 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 52 < f 156) (f 23) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 23 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 52 < f 153) (f 158) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = -f 12 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 49 * f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 161 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 52 < f 162) (f 23) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 164 = f 23 - f 163 ∧ f 165 = sel (f 52 < f 159) (f 164) (f 52) ∧ f 166 = f 139 - f 0 ∧ f 167 = f 50 - f 166 ∧ f 168 = sel (f 52 < f 167) (f 23) (f 52) ∧ f 169 = f 23 - f 168 ∧ f 170 = sel (f 52 < f 165) (f 169) (f 52) ∧ f 171 = sel (f 52 < f 138) (f 170) (f 52) ∧ f 172 = f 45 * f 154 ∧ f 173 = f 59 - f 172 ∧ f 174 = f 172 - f 23 ∧ f 175 = sel (f 52 < f 174) (f 23) (f 52) ∧ f 176 = f 23 - f 175 ∧ f 177 = sel (f 52 < f 173) (f 52) (f 176) ∧ f 178 = f 45 * f 160 ∧ f 179 = f 1 - f 59 ∧ f 180 = f 178 - f 179 ∧ f 181 = sel (f 52 < f 180) (f 23) (f 52) ∧ f 182 = f 23 - f 181 ∧ f 183 = sel (f 52 < f 177) (f 182) (f 52) ∧ f 184 = f 23 - f 1 ∧ f 185 = f 46 - f 184 ∧ f 186 = sel (f 52 < f 185) (f 23) (f 52) ∧ f 187 = f 23 - f 186 ∧ f 188 = sel (f 52 < f 183) (f 187) (f 52) ∧ True := (k6 E).1
theorem r164 (E : Eqs s u f) : f 164 = f 23 - f 163 := (S6 E).1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 52 < f 159) (f 164) (f 52) := (S6 E).2.1
theorem r166 (E : Eqs s u f) : f 166 = f 139 - f 0 := (S6 E).2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 50 - f 166 := (S6 E).2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 52 < f 167) (f 23) (f 52) := (S6 E).2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 23 - f 168 := (S6 E).2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 52 < f 165) (f 169) (f 52) := (S6 E).2.2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 52 < f 138) (f 170) (f 52) := (S6 E).2.2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 45 * f 154 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 59 - f 172 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 - f 23 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 52 < f 174) (f 23) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 23 - f 175 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 52 < f 173) (f 52) (f 176) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 45 * f 160 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 1 - f 59 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 - f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = sel (f 52 < f 180) (f 23) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 23 - f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 52 < f 177) (f 182) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 23 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 46 - f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 52 < f 185) (f 23) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 23 - f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 52 < f 183) (f 187) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 189 = sel (f 52 < f 171) (f 188) (f 52) ∧ f 190 = |f 0| ∧ f 191 = |f 1| ∧ f 192 = f 190 + f 191 ∧ f 193 = |f 2| ∧ f 194 = f 192 + f 193 ∧ f 195 = |f 6| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 7| ∧ f 198 = f 196 + f 197 ∧ f 199 = |f 8| ∧ f 200 = f 198 + f 199 ∧ f 201 = |f 9| ∧ f 202 = f 200 + f 201 ∧ f 203 = |f 10| ∧ f 204 = f 202 + f 203 ∧ f 205 = |f 11| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 12| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 13| ∧ f 210 = f 208 + f 209 ∧ f 211 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 212 = f 211 - f 210 ∧ f 213 = sel (f 52 < f 212) (f 23) (f 52) ∧ True := (k7 E).1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 52 < f 171) (f 188) (f 52) := (S7 E).1
theorem r190 (E : Eqs s u f) : f 190 = |f 0| := (S7 E).2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 1| := (S7 E).2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S7 E).2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = |f 2| := (S7 E).2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 6| := (S7 E).2.2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 11| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 12| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 13| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 211 - f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = sel (f 52 < f 212) (f 23) (f 52) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 214 = -f 6 ∧ f 215 = sel (f 52 < f 214) (f 52) (f 213) ∧ f 216 = sel (f 52 < f 6) (f 52) (f 215) ∧ f 217 = sel (f 52 < f 216) (f 189) (f 52) ∧ f 218 = sel (f 52 < f 217) (f 51) (f 0) ∧ f 219 = sel (f 52 < f 217) (f 47) (f 1) ∧ f 220 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 221 = f 10 * f 220 ∧ f 222 = f 221 - f 51 ∧ f 223 = sel (f 52 < f 222) (f 2) (f 23) ∧ f 224 = sel (f 52 < f 217) (f 223) (f 2) ∧ f 225 = sel (f 52 < f 217) (f 30) (f 3) ∧ f 226 = f 11 * f 47 ∧ f 227 = f 30 + f 226 ∧ f 228 = sel (f 52 < f 217) (f 227) (f 4) ∧ f 229 = f 49 * f 49 ∧ f 230 = f 11 * f 229 ∧ f 231 = sel (f 52 < f 217) (f 230) (f 5) ∧ f 232 = sel (f 52 < f 217) (f 52) (f 23) ∧ f 233 = (((3458764513820541) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 234 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 235 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 236 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 237 = (((5764607523034235) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 238 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ True := (k8 E).1
theorem r214 (E : Eqs s u f) : f 214 = -f 6 := (S8 E).1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 52 < f 214) (f 52) (f 213) := (S8 E).2.1
theorem r216 (E : Eqs s u f) : f 216 = sel (f 52 < f 6) (f 52) (f 215) := (S8 E).2.2.1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 52 < f 216) (f 189) (f 52) := (S8 E).2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = sel (f 52 < f 217) (f 51) (f 0) := (S8 E).2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = sel (f 52 < f 217) (f 47) (f 1) := (S8 E).2.2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = f 10 * f 220 := (S8 E).2.2.2.2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = f 221 - f 51 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 52 < f 222) (f 2) (f 23) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 52 < f 217) (f 223) (f 2) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 52 < f 217) (f 30) (f 3) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 11 * f 47 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 30 + f 226 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = sel (f 52 < f 217) (f 227) (f 4) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 49 * f 49 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 11 * f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = sel (f 52 < f 217) (f 230) (f 5) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = sel (f 52 < f 217) (f 52) (f 23) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = (((3458764513820541) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = (((5764607523034235) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 239 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a9 E
theorem r239 (E : Eqs s u f) : f 239 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).1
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
theorem n14 (E : Eqs s u f) : f 14 = (1/2:ℝ) := lit_of (r14 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (1:ℝ) := lit_of (r23 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (2:ℝ) := lit_of (r26 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (0:ℝ) := lit_of (r52 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (3/500:ℝ) := lit_of (r56 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (-1:ℝ) := lit_of (r59 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (1/500:ℝ) := lit_of (r72 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (1/5:ℝ) := lit_of (r76 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (40:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (200:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (20000:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (1/2000:ℝ) := lit_of (r95 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (1/400:ℝ) := lit_of (r99 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (1/10:ℝ) := lit_of (r103 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (1/100000:ℝ) := lit_of (r110 E) (by norm_num)
theorem n120 (E : Eqs s u f) : f 120 = (60:ℝ) := lit_of (r120 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (27/25:ℝ) := lit_of (r124 E) (by norm_num)
theorem n126 (E : Eqs s u f) : f 126 = (4:ℝ) := lit_of (r126 E) (by norm_num)
theorem n147 (E : Eqs s u f) : f 147 = (-3:ℝ) := lit_of (r147 E) (by norm_num)
theorem n211 (E : Eqs s u f) : f 211 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r211 E) (by norm_num)
theorem n220 (E : Eqs s u f) : f 220 = (3/2:ℝ) := lit_of (r220 E) (by norm_num)
theorem n233 (E : Eqs s u f) : f 233 = (3458764513820541/576460752303423488:ℝ) := lit_of (r233 E) (by norm_num)
theorem n234 (E : Eqs s u f) : f 234 = (1152921504606847/576460752303423488:ℝ) := lit_of (r234 E) (by norm_num)
theorem n235 (E : Eqs s u f) : f 235 = (3602879701896397/18014398509481984:ℝ) := lit_of (r235 E) (by norm_num)
theorem n236 (E : Eqs s u f) : f 236 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r236 E) (by norm_num)
theorem n237 (E : Eqs s u f) : f 237 = (5764607523034235/2305843009213693952:ℝ) := lit_of (r237 E) (by norm_num)
theorem n238 (E : Eqs s u f) : f 238 = (3602879701896397/36028797018963968:ℝ) := lit_of (r238 E) (by norm_num)
theorem n239 (E : Eqs s u f) : f 239 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r239 E) (by norm_num)
def P54 (f : ℕ → ℝ) : Prop := (f 52 < f 53)
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_if (r54 E) (n23 E) (n52 E) Iff.rfl
def P55 (f : ℕ → ℝ) : Prop := ¬P54 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_not (r55 E) (n23 E) (b54 E)
def P58 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 57) ∧ P55 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and_not (r58 E) Iff.rfl (n52 E) (b55 E)
def P61 (f : ℕ → ℝ) : Prop := (f 52 < f 60)
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_if (r61 E) (n23 E) (n52 E) Iff.rfl
def P62 (f : ℕ → ℝ) : Prop := ¬P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_not (r62 E) (n23 E) (b61 E)
def P64 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 63) ∧ P62 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n52 E) (b62 E)
def P65 (f : ℕ → ℝ) : Prop := P58 f ∧ P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and (r65 E) ((gt_zero (n52 E) rfl).trans (says_pos (b58 E))) (b64 E) (n52 E)
def P67 (f : ℕ → ℝ) : Prop := (f 52 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n23 E) (n52 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n23 E) (b67 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 69) ∧ P68 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n52 E) (b68 E)
def P71 (f : ℕ → ℝ) : Prop := P65 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n52 E) rfl).trans (says_pos (b65 E))) (b70 E) (n52 E)
def P74 (f : ℕ → ℝ) : Prop := (f 52 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n23 E) (n52 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n23 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n52 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := P71 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n52 E) rfl).trans (says_pos (b71 E))) (b78 E) (n52 E)
def P81 (f : ℕ → ℝ) : Prop := (f 52 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n23 E) (n52 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n23 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n52 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := P79 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n52 E) rfl).trans (says_pos (b79 E))) (b85 E) (n52 E)
def P89 (f : ℕ → ℝ) : Prop := (f 52 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n23 E) (n52 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n23 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 92) ∧ P90 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n52 E) (b90 E)
def P94 (f : ℕ → ℝ) : Prop := P86 f ∧ P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and (r94 E) ((gt_zero (n52 E) rfl).trans (says_pos (b86 E))) (b93 E) (n52 E)
def P97 (f : ℕ → ℝ) : Prop := (f 52 < f 96)
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_if (r97 E) (n23 E) (n52 E) Iff.rfl
def P98 (f : ℕ → ℝ) : Prop := ¬P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_not (r98 E) (n23 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 100) ∧ P98 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and_not (r101 E) Iff.rfl (n52 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := P94 f ∧ P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and (r102 E) ((gt_zero (n52 E) rfl).trans (says_pos (b94 E))) (b101 E) (n52 E)
def P105 (f : ℕ → ℝ) : Prop := (f 52 < f 104)
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_if (r105 E) (n23 E) (n52 E) Iff.rfl
def P106 (f : ℕ → ℝ) : Prop := ¬P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_not (r106 E) (n23 E) (b105 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 107) ∧ P106 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n52 E) (b106 E)
def P109 (f : ℕ → ℝ) : Prop := P102 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n52 E) rfl).trans (says_pos (b102 E))) (b108 E) (n52 E)
def P112 (f : ℕ → ℝ) : Prop := (f 52 < f 111)
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_if (r112 E) (n23 E) (n52 E) Iff.rfl
def P113 (f : ℕ → ℝ) : Prop := ¬P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_not (r113 E) (n23 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 114) ∧ P113 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and_not (r115 E) Iff.rfl (n52 E) (b113 E)
def P116 (f : ℕ → ℝ) : Prop := P109 f ∧ P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and (r116 E) ((gt_zero (n52 E) rfl).trans (says_pos (b109 E))) (b115 E) (n52 E)
def P118 (f : ℕ → ℝ) : Prop := (f 52 < f 117)
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_if (r118 E) (n23 E) (n52 E) Iff.rfl
def P119 (f : ℕ → ℝ) : Prop := ¬P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_not (r119 E) (n23 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 121) ∧ P119 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and_not (r122 E) Iff.rfl (n52 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := P116 f ∧ P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and (r123 E) ((gt_zero (n52 E) rfl).trans (says_pos (b116 E))) (b122 E) (n52 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 129) ∧ P123 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n52 E) (b123 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 137) ∧ P130 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n52 E) (b130 E)
def P141 (f : ℕ → ℝ) : Prop := (f 52 < f 140)
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_if (r141 E) (n23 E) (n52 E) Iff.rfl
def P142 (f : ℕ → ℝ) : Prop := ¬P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_not (r142 E) (n23 E) (b141 E)
def P144 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 143) ∧ P142 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and_not (r144 E) Iff.rfl (n52 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 145) ∧ P144 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n52 E) (b144 E)
def P151 (f : ℕ → ℝ) : Prop := (f 52 < f 150)
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_if (r151 E) (n23 E) (n52 E) Iff.rfl
def P152 (f : ℕ → ℝ) : Prop := ¬P151 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_not (r152 E) (n23 E) (b151 E)
def P153 (f : ℕ → ℝ) : Prop := P146 f ∧ P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and (r153 E) ((gt_zero (n52 E) rfl).trans (says_pos (b146 E))) (b152 E) (n52 E)
def P157 (f : ℕ → ℝ) : Prop := (f 52 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n23 E) (n52 E) Iff.rfl
def P158 (f : ℕ → ℝ) : Prop := ¬P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_not (r158 E) (n23 E) (b157 E)
def P159 (f : ℕ → ℝ) : Prop := P153 f ∧ P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_and (r159 E) ((gt_zero (n52 E) rfl).trans (says_pos (b153 E))) (b158 E) (n52 E)
def P163 (f : ℕ → ℝ) : Prop := (f 52 < f 162)
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_if (r163 E) (n23 E) (n52 E) Iff.rfl
def P164 (f : ℕ → ℝ) : Prop := ¬P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_not (r164 E) (n23 E) (b163 E)
def P165 (f : ℕ → ℝ) : Prop := P159 f ∧ P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_and (r165 E) ((gt_zero (n52 E) rfl).trans (says_pos (b159 E))) (b164 E) (n52 E)
def P168 (f : ℕ → ℝ) : Prop := (f 52 < f 167)
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_if (r168 E) (n23 E) (n52 E) Iff.rfl
def P169 (f : ℕ → ℝ) : Prop := ¬P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_not (r169 E) (n23 E) (b168 E)
def P170 (f : ℕ → ℝ) : Prop := P165 f ∧ P169 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_and (r170 E) ((gt_zero (n52 E) rfl).trans (says_pos (b165 E))) (b169 E) (n52 E)
def P171 (f : ℕ → ℝ) : Prop := P138 f ∧ P170 f
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_and (r171 E) ((gt_zero (n52 E) rfl).trans (says_pos (b138 E))) (b170 E) (n52 E)
def P175 (f : ℕ → ℝ) : Prop := (f 52 < f 174)
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_if (r175 E) (n23 E) (n52 E) Iff.rfl
def P176 (f : ℕ → ℝ) : Prop := ¬P175 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_not (r176 E) (n23 E) (b175 E)
def P177 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 173) ∧ P176 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_and_not (r177 E) Iff.rfl (n52 E) (b176 E)
def P181 (f : ℕ → ℝ) : Prop := (f 52 < f 180)
theorem b181 (E : Eqs s u f) : Says (f 181) (P181 f) := says_if (r181 E) (n23 E) (n52 E) Iff.rfl
def P182 (f : ℕ → ℝ) : Prop := ¬P181 f
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_not (r182 E) (n23 E) (b181 E)
def P183 (f : ℕ → ℝ) : Prop := P177 f ∧ P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_and (r183 E) ((gt_zero (n52 E) rfl).trans (says_pos (b177 E))) (b182 E) (n52 E)
def P186 (f : ℕ → ℝ) : Prop := (f 52 < f 185)
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_if (r186 E) (n23 E) (n52 E) Iff.rfl
def P187 (f : ℕ → ℝ) : Prop := ¬P186 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_not (r187 E) (n23 E) (b186 E)
def P188 (f : ℕ → ℝ) : Prop := P183 f ∧ P187 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and (r188 E) ((gt_zero (n52 E) rfl).trans (says_pos (b183 E))) (b187 E) (n52 E)
def P189 (f : ℕ → ℝ) : Prop := P171 f ∧ P188 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_and (r189 E) ((gt_zero (n52 E) rfl).trans (says_pos (b171 E))) (b188 E) (n52 E)
def P213 (f : ℕ → ℝ) : Prop := (f 52 < f 212)
theorem b213 (E : Eqs s u f) : Says (f 213) (P213 f) := says_if (r213 E) (n23 E) (n52 E) Iff.rfl
def P215 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 214) ∧ P213 f
theorem b215 (E : Eqs s u f) : Says (f 215) (P215 f) := says_and_not (r215 E) Iff.rfl (n52 E) (b213 E)
def P216 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 6) ∧ P215 f
theorem b216 (E : Eqs s u f) : Says (f 216) (P216 f) := says_and_not (r216 E) Iff.rfl (n52 E) (b215 E)
def P217 (f : ℕ → ℝ) : Prop := P216 f ∧ P189 f
theorem b217 (E : Eqs s u f) : Says (f 217) (P217 f) := says_and (r217 E) ((gt_zero (n52 E) rfl).trans (says_pos (b216 E))) (b189 E) (n52 E)
def P232 (f : ℕ → ℝ) : Prop := ¬P217 f
theorem b232 (E : Eqs s u f) : Says (f 232) (P232 f) := says_unless (r232 E) (n52 E) (n23 E) ((gt_zero (n52 E) rfl).trans (says_pos (b217 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 52 < f 53) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r53 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 52 < f 57) ↔ ((s 0) ≤ (3/500:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r57 E) (l0 E) (n56 E))))
theorem g2 (E : Eqs s u f) : ¬(f 52 < f 60) ↔ ((-1:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r60 E) (n59 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 52 < f 63) ↔ ((s 1) ≤ (1:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r63 E) (l1 E) (n23 E))))
theorem g4 (E : Eqs s u f) : ¬(f 52 < f 66) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r66 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 52 < f 69) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r69 E) (l2 E) (n23 E))))
theorem g6 (E : Eqs s u f) : ¬(f 52 < f 73) ↔ ((1/500:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r73 E) (n72 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 52 < f 77) ↔ ((u 0) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r77 E) (l7 E) (n76 E))))
theorem g8 (E : Eqs s u f) : ¬(f 52 < f 80) ↔ ((1:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r80 E) (n23 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 52 < f 84) ↔ ((u 1) ≤ (40:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r84 E) (l8 E) (n83 E))))
theorem g10 (E : Eqs s u f) : ¬(f 52 < f 88) ↔ ((200:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 52 < f 92) ↔ ((u 2) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r92 E) (l9 E) (n91 E))))
theorem g12 (E : Eqs s u f) : ¬(f 52 < f 96) ↔ ((1/2000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r96 E) (n95 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 52 < f 100) ↔ ((u 3) ≤ (1/400:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r100 E) (l10 E) (n99 E))))
theorem g14 (E : Eqs s u f) : ¬(f 52 < f 104) ↔ ((1/10:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r104 E) (n103 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 52 < f 107) ↔ ((u 4) ≤ (200:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r107 E) (l11 E) (n87 E))))
theorem g16 (E : Eqs s u f) : ¬(f 52 < f 111) ↔ ((1/100000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r111 E) (n110 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 52 < f 114) ↔ ((u 5) ≤ (1/500:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r114 E) (l12 E) (n72 E))))
theorem g18 (E : Eqs s u f) : ¬(f 52 < f 117) ↔ ((0:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r117 E) (l13 E)).trans (e0 (u 6)))))
theorem g19 (E : Eqs s u f) : ¬(f 52 < f 121) ↔ ((u 6) ≤ (60:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r121 E) (l13 E) (n120 E))))
theorem g20 (E : Eqs s u f) : ¬(f 52 < f 214) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r214 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g21 (E : Eqs s u f) : ¬(f 52 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * (27/25:ℝ)) - (x1 * (x2 * (4:ℝ)))) = (((27/25:ℝ) * x0) - (((4:ℝ) * x2) * x1)) := by field_identity
theorem g22 (E : Eqs s u f) : ¬(f 52 < f 129) ↔ (((27/25:ℝ) * (u 1)) ≤ (((4:ℝ) * (u 2)) * (u 3))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r129 E) (mul_of (r125 E) (l8 E) (n124 E)) (mul_of (r128 E) (l10 E) (mul_of (r127 E) (l9 E) (n126 E)))).trans (e2 (u 1) (u 3) (u 2)))))
noncomputable def p41 (s u : ℕ → ℝ) : ℝ := ((u 5) * (u 5))
theorem t41 (E : Eqs s u f) : f 41 = (p41 s u) := (mul_of (r41 E) (l12 E) (l12 E))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : ((((x0 * x0) * (4:ℝ)) * ((x1 * (2:ℝ)) + (x2 * x3))) - (x4 * x3)) = ((((4:ℝ) * (x0 ^ 2)) * (((2:ℝ) * x1) + (x2 * x3))) - (x4 * x3)) := by field_identity
theorem g23 (E : Eqs s u f) : ¬(f 52 < f 137) ↔ ((((4:ℝ) * ((u 5) ^ 2)) * (((2:ℝ) * (u 1)) + ((u 2) * (u 3)))) ≤ ((u 0) * (u 3))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r137 E) (mul_of (r135 E) (mul_of (r131 E) (t41 E) (n126 E)) (add_of (r134 E) (mul_of (r132 E) (l8 E) (n26 E)) (mul_of (r133 E) (l9 E) (l10 E)))) (mul_of (r136 E) (l7 E) (l10 E))).trans (e3 (u 5) (u 1) (u 2) (u 3) (u 0)))))
noncomputable def p139 (s u : ℕ → ℝ) : ℝ := ((u 3) * (2:ℝ))
theorem t139 (E : Eqs s u f) : f 139 = (p139 s u) := (mul_of (r139 E) (l10 E) (n26 E))
theorem e4 (x0 x1 : ℝ) : (x0 - (x1 * (2:ℝ))) = (x0 - ((2:ℝ) * x1)) := by field_identity
theorem g24 (E : Eqs s u f) : ¬(f 52 < f 140) ↔ ((s 0) ≤ ((2:ℝ) * (u 3))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r140 E) (l0 E) (t139 E)).trans (e4 (s 0) (u 3)))))
noncomputable def p15 (s u : ℕ → ℝ) : ℝ := ((u 5) * (1/2:ℝ))
theorem t15 (E : Eqs s u f) : f 15 = (p15 s u) := (mul_of (r15 E) (l12 E) (n14 E))
theorem e5 (x0 x1 x2 : ℝ) : (x0 + (x1 * (x2 * (1/2:ℝ)))) = (x0 + (((1/2:ℝ) * x2) * x1)) := by field_identity
theorem t19 (E : Eqs s u f) : f 19 = (c0 s u) := ((add_of (r19 E) (l0 E) (mul_of (r18 E) (l1 E) (t15 E))).trans (e5 (s 0) (s 1) (u 5)))
theorem g25 (E : Eqs s u f) : ¬(f 52 < f 143) ↔ ((0:ℝ) ≤ (c0 s u)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r143 E) (t19 E)).trans (e0 (c0 s u)))))
theorem g26 (E : Eqs s u f) : ¬(f 52 < f 145) ↔ ((c0 s u) ≤ ((2:ℝ) * (u 3))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r145 E) (t19 E) (t139 E)).trans (e4 (c0 s u) (u 3)))))
theorem e6 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c1 s u) := ((mul_of (r21 E) (t19 E) (rcp_of (r20 E) (l10 E))).trans (e6 (c0 s u) (u 3)))
theorem t30 (E : Eqs s u f) : f 30 = (c2 s u) := (add_of (r30 E) (mul_of (r28 E) (mul_of (r25 E) (mul_of (r22 E) (l8 E) (t21 E)) (sub_of (r24 E) (n23 E) (t21 E))) (sub_of (r27 E) (n26 E) (t21 E))) (mul_of (r29 E) (l9 E) (t19 E)))
theorem e7 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 + (x1 * (x2 * (1/2:ℝ)))) * ((x3 - x4) - (x5 * x1))) * ((((x0 * x0) + (x2 * (x0 * x1))) + (((1/2:ℝ) * (x1 * x1)) * (x2 * x2)))⁻¹)) = (((x0 + (((1/2:ℝ) * x2) * x1)) * ((x3 - x4) - (x1 * x5))) / (((x0 ^ 2) + ((x0 * x1) * x2)) + (((1/2:ℝ) * (x1 ^ 2)) * (x2 ^ 2)))) := by field_identity
theorem t45 (E : Eqs s u f) : f 45 = (c3 s u) := ((mul_of (r45 E) (mul_of (r34 E) (add_of (r17 E) (l7 E) (mul_of (r16 E) (l11 E) (t15 E))) (sub_of (r33 E) (sub_of (r31 E) (l13 E) (t30 E)) (mul_of (r32 E) (l1 E) (l11 E)))) (rcp_of (r44 E) (add_of (r43 E) (add_of (r38 E) (mul_of (r35 E) (l7 E) (l7 E)) (mul_of (r37 E) (l12 E) (mul_of (r36 E) (l7 E) (l11 E)))) (mul_of (r42 E) (mul_of (r40 E) (n14 E) (mul_of (r39 E) (l11 E) (l11 E))) (t41 E))))).trans (e7 (u 0) (u 4) (u 5) (u 6) (c2 s u) (s 1)))
noncomputable def p46 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c3 s u))
theorem t46 (E : Eqs s u f) : f 46 = (p46 s u) := (mul_of (r46 E) (l12 E) (t45 E))
theorem t47 (E : Eqs s u f) : f 47 = (c4 s u) := (add_of (r47 E) (l1 E) (t46 E))
theorem t49 (E : Eqs s u f) : f 49 = (c5 s u) := (mul_of (r49 E) (n14 E) (add_of (r48 E) (l1 E) (t47 E)))
theorem e8 (x0 x1 x2 : ℝ) : ((x0 * (x1 * (-3:ℝ))) - (x2 * (2:ℝ))) = ((((-(3:ℝ)) * x1) * x0) - ((2:ℝ) * x2)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 52 < f 150) ↔ ((((-(3:ℝ)) * (u 5)) * (c5 s u)) ≤ ((2:ℝ) * (u 3))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r150 E) (mul_of (r149 E) (t49 E) (mul_of (r148 E) (l12 E) (n147 E))) (t139 E)).trans (e8 (c5 s u) (u 5) (u 3)))))
noncomputable def p154 (s u : ℕ → ℝ) : ℝ := ((u 5) * (4:ℝ))
theorem t154 (E : Eqs s u f) : f 154 = (p154 s u) := (mul_of (r154 E) (l12 E) (n126 E))
theorem e9 (x0 x1 x2 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (x2 * (2:ℝ))) = ((((4:ℝ) * x1) * x0) - ((2:ℝ) * x2)) := by field_identity
theorem g28 (E : Eqs s u f) : ¬(f 52 < f 156) ↔ ((((4:ℝ) * (u 5)) * (c5 s u)) ≤ ((2:ℝ) * (u 3))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r156 E) (mul_of (r155 E) (t49 E) (t154 E)) (t139 E)).trans (e9 (c5 s u) (u 5) (u 3)))))
noncomputable def p160 (s u : ℕ → ℝ) : ℝ := (-(u 5))
theorem t160 (E : Eqs s u f) : f 160 = (p160 s u) := (neg_of (r160 E) (l12 E))
theorem e10 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - x2) = (((-x1) * x0) - x2) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 52 < f 162) ↔ (((-(u 5)) * (c5 s u)) ≤ (s 0)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r162 E) (mul_of (r161 E) (t49 E) (t160 E)) (l0 E)).trans (e10 (c5 s u) (u 5) (s 0)))))
noncomputable def p50 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c5 s u))
theorem t50 (E : Eqs s u f) : f 50 = (p50 s u) := (mul_of (r50 E) (l12 E) (t49 E))
theorem e11 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) - ((x2 * (2:ℝ)) - x3)) = ((x0 * x1) - (((2:ℝ) * x2) - x3)) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 52 < f 167) ↔ (((u 5) * (c5 s u)) ≤ (((2:ℝ) * (u 3)) - (s 0))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r167 E) (t50 E) (sub_of (r166 E) (t139 E) (l0 E))).trans (e11 (u 5) (c5 s u) (u 3) (s 0)))))
noncomputable def p172 (s u : ℕ → ℝ) : ℝ := ((c3 s u) * (p154 s u))
theorem t172 (E : Eqs s u f) : f 172 = (p172 s u) := (mul_of (r172 E) (t45 E) (t154 E))
theorem e12 (x0 x1 : ℝ) : ((-1:ℝ) - (x0 * (x1 * (4:ℝ)))) = ((-1:ℝ) - (((4:ℝ) * x1) * x0)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 52 < f 173) ↔ ((-1:ℝ) ≤ (((4:ℝ) * (u 5)) * (c3 s u))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r173 E) (n59 E) (t172 E)).trans (e12 (c3 s u) (u 5)))))
theorem e13 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (1:ℝ)) = ((((4:ℝ) * x1) * x0) - (1:ℝ)) := by field_identity
theorem g32 (E : Eqs s u f) : ¬(f 52 < f 174) ↔ ((((4:ℝ) * (u 5)) * (c3 s u)) ≤ (1:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r174 E) (t172 E) (n23 E)).trans (e13 (c3 s u) (u 5)))))
theorem e14 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - (x2 - (-1:ℝ))) = (((-x1) * x0) - (x2 - (-1:ℝ))) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 52 < f 180) ↔ (((-(u 5)) * (c3 s u)) ≤ ((s 1) - (-1:ℝ))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r180 E) (mul_of (r178 E) (t45 E) (t160 E)) (sub_of (r179 E) (l1 E) (n59 E))).trans (e14 (c3 s u) (u 5) (s 1)))))
theorem g34 (E : Eqs s u f) : ¬(f 52 < f 185) ↔ (((u 5) * (c3 s u)) ≤ ((1:ℝ) - (s 1))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r185 E) (t46 E) (sub_of (r184 E) (n23 E) (l1 E)))))
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (3/500:ℝ) := abs_le_of (r190 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (1:ℝ) := abs_le_of (r191 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (503/500:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (1:ℝ) := abs_le_of (r193 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (1003/500:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (0:ℝ) := abs_le_of (r195 E) (l6 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (1003/500:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (1/5:ℝ) := abs_le_of (r197 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (1103/500:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (40:ℝ) := abs_le_of (r199 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (21103/500:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (20000:ℝ) := abs_le_of (r201 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (10021103/500:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (1/400:ℝ) := abs_le_of (r203 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (40084417/2000:ℝ) := add_bound (r204 E) (m202 E h) (m203 E h) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (200:ℝ) := abs_le_of (r205 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (40484417/2000:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (1/500:ℝ) := abs_le_of (r207 E) (l12 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (40484421/2000:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (60:ℝ) := abs_le_of (r209 E) (l13 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (40604421/2000:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P217 f) : Valid s u := by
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
  have q34 := q31.1
  have q35 := q31.2
  have q36 := q29.1
  have q37 := q29.2
  have q38 := q27.1
  have q39 := q27.2
  have q40 := q25.1
  have q41 := q25.2
  have q42 := q23.1
  have q43 := q23.2
  have q44 := q21.1
  have q45 := q21.2
  have q46 := q19.1
  have q47 := q19.2
  have q48 := q17.1
  have q49 := q17.2
  have q50 := q15.1
  have q51 := q15.2
  have q52 := q9.1
  have q53 := q9.2
  have q54 := q52.1
  have q55 := q52.2
  have q56 := q54.1
  have q57 := q54.2
  have q58 := q56.1
  have q59 := q56.2
  have q60 := q58.1
  have q61 := q58.2
  have q62 := q61.1
  have q63 := q61.2
  have q64 := q7.1
  have q65 := q7.2
  have q66 := q64.1
  have q67 := q64.2
  have q68 := q66.1
  have q69 := q66.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q33) (And.intro ((g1 E).1 q32) (And.intro ((g2 E).1 q35) (And.intro ((g3 E).1 q34) (And.intro ((g4 E).1 q37) (And.intro ((g5 E).1 q36) (And.intro ((g6 E).1 q39) ((g7 E).1 q38)))))))) (And.intro (And.intro ((g8 E).1 q41) (And.intro ((g9 E).1 q40) (And.intro ((g10 E).1 q43) (And.intro ((g11 E).1 q42) (And.intro ((g12 E).1 q45) (And.intro ((g13 E).1 q44) (And.intro ((g14 E).1 q47) ((g15 E).1 q46)))))))) (And.intro ((g16 E).1 q49) (And.intro ((g17 E).1 q48) (And.intro ((g18 E).1 q51) ((g19 E).1 q50)))))) (And.intro (And.intro ((g20 E).1 q4) (And.intro ((g21 E).1 q2) (And.intro ((g22 E).1 q12) (And.intro ((g23 E).1 q10) (And.intro ((g24 E).1 q63) (And.intro ((g25 E).1 q62) (And.intro ((g26 E).1 q60) ((g27 E).1 q59)))))))) (And.intro ((g28 E).1 q57) (And.intro ((g29 E).1 q55) (And.intro ((g30 E).1 q53) (And.intro ((g31 E).1 q68) (And.intro ((g32 E).1 q69) (And.intro ((g33 E).1 q67) ((g34 E).1 q65)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P217 f := by
  have v58 : P58 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v64 : P64 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v65 : P65 f := And.intro v58 v64
  have v70 : P70 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v71 : P71 f := And.intro v65 v70
  have v78 : P78 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v79 : P79 f := And.intro v71 v78
  have v85 : P85 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v86 : P86 f := And.intro v79 v85
  have v93 : P93 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v94 : P94 f := And.intro v86 v93
  have v101 : P101 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v102 : P102 f := And.intro v94 v101
  have v108 : P108 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v109 : P109 f := And.intro v102 v108
  have v115 : P115 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v116 : P116 f := And.intro v109 v115
  have v122 : P122 f := And.intro ((g19 E).2 h.1.2.2.2.2.2) ((g18 E).2 h.1.2.2.2.2.1)
  have v123 : P123 f := And.intro v116 v122
  have v130 : P130 f := And.intro ((g22 E).2 h.2.1.2.2.1) v123
  have v138 : P138 f := And.intro ((g23 E).2 h.2.1.2.2.2.1) v130
  have v144 : P144 f := And.intro ((g25 E).2 h.2.1.2.2.2.2.2.1) ((g24 E).2 h.2.1.2.2.2.2.1)
  have v146 : P146 f := And.intro ((g26 E).2 h.2.1.2.2.2.2.2.2.1) v144
  have v153 : P153 f := And.intro v146 ((g27 E).2 h.2.1.2.2.2.2.2.2.2)
  have v159 : P159 f := And.intro v153 ((g28 E).2 h.2.2.1)
  have v165 : P165 f := And.intro v159 ((g29 E).2 h.2.2.2.1)
  have v170 : P170 f := And.intro v165 ((g30 E).2 h.2.2.2.2.1)
  have v171 : P171 f := And.intro v138 v170
  have v177 : P177 f := And.intro ((g31 E).2 h.2.2.2.2.2.1) ((g32 E).2 h.2.2.2.2.2.2.1)
  have v183 : P183 f := And.intro v177 ((g33 E).2 h.2.2.2.2.2.2.2.1)
  have v188 : P188 f := And.intro v183 ((g34 E).2 h.2.2.2.2.2.2.2.2)
  have v189 : P189 f := And.intro v171 v188
  have v215 : P215 f := And.intro ((g20 E).2 h.2.1.1) ((gt_zero (n52 E) rfl).2 (fits (r212 E) (n211 E) (m210 E h) (by norm_num)))
  have v216 : P216 f := And.intro ((g21 E).2 h.2.1.2.1) v215
  have v217 : P217 f := And.intro v216 v189
  exact v217
theorem valid (E : Eqs s u f) : f 52 < f 217 ↔ Valid s u :=
  ((gt_zero (n52 E) rfl).trans (says_pos (b217 E))).trans ⟨back E, forth E⟩
theorem t51 (E : Eqs s u f) : f 51 = (c6 s u) := (add_of (r51 E) (l0 E) (t50 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 218 = (c6 s u) := (pick_yes (r218 E) (valid E) h).trans (t51 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 218 = (s 0) := (pick_no (r218 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 219 = (c7 s u) := (pick_yes (r219 E) (valid E) h).trans (t47 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 219 = (s 1) := (pick_no (r219 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e15 (x0 x1 : ℝ) : ((x0 * (3/2:ℝ)) - x1) = (((3/2:ℝ) * x0) - x1) := by field_identity
theorem t223 (E : Eqs s u f) : f 223 = (c11 s u) := (unless_of (r223 E) ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((sub_of (r222 E) (mul_of (r221 E) (l10 E) (n220 E)) (t51 E)).trans (e15 (u 3) (c6 s u))))) (l2 E) (n23 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 224 = (c11 s u) := (pick_yes (r224 E) (valid E) h).trans (t223 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 224 = (s 2) := (pick_no (r224 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 225 = (c8 s u) := (pick_yes (r225 E) (valid E) h).trans (t30 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 225 = (s 3) := (pick_no (r225 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t227 (E : Eqs s u f) : f 227 = (c9 s u) := (add_of (r227 E) (t30 E) (mul_of (r226 E) (l11 E) (t47 E)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 228 = (c9 s u) := (pick_yes (r228 E) (valid E) h).trans (t227 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 228 = (s 4) := (pick_no (r228 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e16 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t230 (E : Eqs s u f) : f 230 = (c10 s u) := ((mul_of (r230 E) (l11 E) (mul_of (r229 E) (t49 E) (t49 E))).trans (e16 (u 4) (c5 s u)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 231 = (c10 s u) := (pick_yes (r231 E) (valid E) h).trans (t230 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 231 = (s 5) := (pick_no (r231 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 232 = (0:ℝ) := (pick_yes (r232 E) (valid E) h).trans (n52 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 232 = (1:ℝ) := (pick_no (r232 E) (valid E) h).trans (n23 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1753048837699385085878600483692737290747589046725390770895639617452621824 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 2936949190052722822631537956042201016509346420530513623667423796248576 k = true → prog.defR s u k := closed_sound (C := 2936949190052722822631537956042201016509346420530513623667423796248576) (K := []) (N := [10, 43]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.2.2.2.2.1))) (And.intro (ne_of (add_of (r43 (eqs s u)) (add_of (r38 (eqs s u)) (mul_of (r35 (eqs s u)) (l7 (eqs s u)) (l7 (eqs s u))) (mul_of (r37 (eqs s u)) (l12 (eqs s u)) (mul_of (r36 (eqs s u)) (l7 (eqs s u)) (l11 (eqs s u))))) (mul_of (r42 (eqs s u)) (mul_of (r40 (eqs s u)) (n14 (eqs s u)) (mul_of (r39 (eqs s u)) (l11 (eqs s u)) (l11 (eqs s u)))) (t41 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.1.2.2.2.2.2.2.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.2.2.2.2.2.2.1)))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.2.2.2.2.2.2.1))) (show (0:ℝ) < (p41 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1))))))) trivial)) trivial
theorem d171 (s u : ℕ → ℝ) : prog.defR s u 171 := (defR_ite (k := 157) (c := .gt) (a := 138) (b := 52) (x := 170) (y := 52) wf (by decide +kernel) (by decide +kernel) (dU s u 138 (by decide +kernel) (by decide +kernel)) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 2993155352556875959618794798845822278642345934045184) (K := []) (N := [10, 43]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.1.1.2.2)))) (And.intro (ne_of (add_of (r43 (eqs s u)) (add_of (r38 (eqs s u)) (mul_of (r35 (eqs s u)) (l7 (eqs s u)) (l7 (eqs s u))) (mul_of (r37 (eqs s u)) (l12 (eqs s u)) (mul_of (r36 (eqs s u)) (l7 (eqs s u)) (l11 (eqs s u))))) (mul_of (r42 (eqs s u)) (mul_of (r40 (eqs s u)) (n14 (eqs s u)) (mul_of (r39 (eqs s u)) (l11 (eqs s u)) (l11 (eqs s u)))) (t41 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.1.2.2)))) (show (0:ℝ) < (p41 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2.1.2.2)))))))) trivial)) trivial 170 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem d189 (s u : ℕ → ℝ) : prog.defR s u 189 := (defR_ite (k := 175) (c := .gt) (a := 171) (b := 52) (x := 188) (y := 52) wf (by decide +kernel) (by decide +kernel) (d171 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 784631732096966188600389583638735520211445618643725959168) (K := []) (N := [10, 43]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.1.1.2.2)))) (And.intro (ne_of (add_of (r43 (eqs s u)) (add_of (r38 (eqs s u)) (mul_of (r35 (eqs s u)) (l7 (eqs s u)) (l7 (eqs s u))) (mul_of (r37 (eqs s u)) (l12 (eqs s u)) (mul_of (r36 (eqs s u)) (l7 (eqs s u)) (l11 (eqs s u))))) (mul_of (r42 (eqs s u)) (mul_of (r40 (eqs s u)) (n14 (eqs s u)) (mul_of (r39 (eqs s u)) (l11 (eqs s u)) (l11 (eqs s u)))) (t41 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.1.2.2)))) (show (0:ℝ) < (p41 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b171 (eqs s u)))).1 t0).1.2.2.1.2.2)))))))) trivial)) trivial 188 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem d217 (s u : ℕ → ℝ) : prog.defR s u 217 := (defR_ite (k := 203) (c := .gt) (a := 216) (b := 52) (x := 189) (y := 52) wf (by decide +kernel) (by decide +kernel) (dU s u 216 (by decide +kernel) (by decide +kernel)) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (d189 s u)) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 51 := dV h 51 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 204) (c := .gt) (a := 217) (b := 52) (x := 51) (y := 0) wf (by decide +kernel) (by decide +kernel) (d217 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 47 := dV h 47 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 205) (c := .gt) (a := 217) (b := 52) (x := 47) (y := 1) wf (by decide +kernel) (by decide +kernel) (d217 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 223 := dV h 223 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 210) (c := .gt) (a := 217) (b := 52) (x := 223) (y := 2) wf (by decide +kernel) (by decide +kernel) (d217 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 30 := dV h 30 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 211) (c := .gt) (a := 217) (b := 52) (x := 30) (y := 3) wf (by decide +kernel) (by decide +kernel) (d217 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 227 := dV h 227 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 214) (c := .gt) (a := 217) (b := 52) (x := 227) (y := 4) wf (by decide +kernel) (by decide +kernel) (d217 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 230 := dV h 230 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 217) (c := .gt) (a := 217) (b := 52) (x := 230) (y := 5) wf (by decide +kernel) (by decide +kernel) (d217 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 218) (c := .gt) (a := 217) (b := 52) (x := 52) (y := 23) wf (by decide +kernel) (by decide +kernel) (d217 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 23 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 7 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 7 6 Valid next := judged

#print axioms verdict
