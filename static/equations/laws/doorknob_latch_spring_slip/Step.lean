import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract doorknob_latch_spring_slip, SHA-256 c66d9816effd446761bec1edd6b5c88b36a510e778a99d066ddfacd28d897bfc. `s j` are the states, `u k` the inputs:
(s 0) theta_knob
(s 1) w_knob
(s 2) latch_open
(s 3) tau_drive
(s 4) w_slip
(s 5) P_diss
(s 6) invalid
(u 0) I_knob
(u 1) k_knob
(u 2) c_latch
(u 3) c_skin
(u 4) r_knob
(u 5) mu_grip
(u 6) theta_rel
(u 7) dt
(u 8) w_finger
(u 9) F_grip
-/

/-- t_max -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 5) * (u 9)) * (u 4))
/-- A_sp -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 0) + ((u 7) * (u 2))) + (((u 7) ^ 2) * (u 1)))
/-- B_sp -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) - (((u 7) * (u 1)) * (s 0)))
/-- t_tr -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 3) * (((c1 s u) * (u 8)) - (c2 s u))) / ((c1 s u) + ((u 7) * (u 3))))
/-- td_val -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (min (c0 s u) (max (-(c0 s u)) (c3 s u)))
/-- w_next -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((c2 s u) + ((u 7) * (c4 s u))) / (c1 s u))
/-- r_w -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((c4 s u) - ((u 1) * (s 0))) - (((u 2) + ((u 7) * (u 1))) * (s 1))) / (c1 s u))
/-- r_th -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- ws_val -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((u 8) - (c5 s u))
/-- next.theta_knob -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * (c7 s u)))
/-- next.w_knob -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (c6 s u)))
/-- next.tau_drive -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.w_slip -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.P_diss -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (((c4 s u) * (c8 s u)) + ((u 2) * ((c5 s u) ^ 2)))
/-- next.latch_open -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (sel ((u 6) ≤ (abs (c9 s u))) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-6/5:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (6/5:ℝ)) ∧ ((-8:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (8:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/5000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/50:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (3:ℝ)) ∧ ((1/500:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/2:ℝ)) ∧ ((1/2:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (50:ℝ)) ∧ ((3/200:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (9/200:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/4:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (3/2:ℝ)) ∧ ((3/10:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (9/10:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/20:ℝ)) ∧ ((-8:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (8:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (40:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((-6/5:ℝ) - (s 0)) ≤ ((u 7) * (c7 s u))) ∧ (((u 7) * (c7 s u)) ≤ ((6/5:ℝ) - (s 0))) ∧ (((-8:ℝ) - (s 1)) ≤ ((u 7) * (c6 s u))) ∧ (((u 7) * (c6 s u)) ≤ ((8:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c9 s u), (c10 s u), (c14 s u), (c11 s u), (c12 s u), (c13 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 10, [
    .bin .mul 1 7,
    .bin .mul 8 14,
    .bin .mul 0 18,
    .bin .sub 17 19,
    .bin .mul 12 16,
    .bin .mul 11 21,
    .una .neg 22,
    .bin .mul 9 14,
    .bin .add 7 24,
    .bin .mul 14 14,
    .bin .mul 8 26,
    .bin .add 25 27,
    .bin .mul 15 28,
    .bin .sub 29 20,
    .bin .mul 10 30,
    .bin .mul 10 14,
    .bin .add 28 32,
    .una .rcp 33,
    .bin .mul 31 34,
    .bin .sub 23 35,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 36 37 23 35,
    .bin .sub 22 38,
    .ite .gt 39 37 38 22,
    .bin .mul 14 40,
    .bin .add 20 41,
    .una .rcp 28,
    .bin .mul 42 43,
    .bin .mul 14 44,
    .bin .add 0 45,
    .bin .mul 0 8,
    .bin .sub 40 47,
    .bin .add 9 18,
    .bin .mul 1 49,
    .bin .sub 48 50,
    .bin .mul 43 51,
    .bin .mul 14 52,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3ff3333333333333 (6) 5,
    .lit 0xbff3333333333333 (-6) 5,
    .bin .sub 56 0,
    .ite .gt 57 37 54 37,
    .bin .sub 54 58,
    .bin .sub 0 55,
    .ite .gt 60 37 37 59,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1,
    .bin .sub 63 1,
    .ite .gt 64 37 54 37,
    .bin .sub 54 65,
    .bin .sub 1 62,
    .ite .gt 67 37 37 66,
    .ite .gt 61 37 68 37,
    .una .neg 2,
    .ite .gt 70 37 54 37,
    .bin .sub 54 71,
    .bin .sub 2 54,
    .ite .gt 73 37 37 72,
    .ite .gt 69 37 74 37,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 76 7,
    .ite .gt 77 37 54 37,
    .bin .sub 54 78,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 7 80,
    .ite .gt 81 37 37 79,
    .ite .gt 75 37 82 37,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 84 8,
    .ite .gt 85 37 54 37,
    .bin .sub 54 86,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 8 88,
    .ite .gt 89 37 37 87,
    .ite .gt 83 37 90 37,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 92 9,
    .ite .gt 93 37 54 37,
    .bin .sub 54 94,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 9 96,
    .ite .gt 97 37 37 95,
    .ite .gt 91 37 98 37,
    .bin .sub 96 10,
    .ite .gt 100 37 54 37,
    .bin .sub 54 101,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 10 103,
    .ite .gt 104 37 37 102,
    .ite .gt 99 37 105 37,
    .lit 0x3f8eb851eb851eb8 (3) 200,
    .bin .sub 107 11,
    .ite .gt 108 37 54 37,
    .bin .sub 54 109,
    .lit 0x3fa70a3d70a3d70a (9) 200,
    .bin .sub 11 111,
    .ite .gt 112 37 37 110,
    .ite .gt 106 37 113 37,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 115 12,
    .ite .gt 116 37 54 37,
    .bin .sub 54 117,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .sub 12 119,
    .ite .gt 120 37 37 118,
    .ite .gt 114 37 121 37,
    .lit 0x3fd3333333333333 (3) 10,
    .bin .sub 123 13,
    .ite .gt 124 37 54 37,
    .bin .sub 54 125,
    .lit 0x3feccccccccccccd (9) 10,
    .bin .sub 13 127,
    .ite .gt 128 37 37 126,
    .ite .gt 122 37 129 37,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 131 14,
    .ite .gt 132 37 54 37,
    .bin .sub 54 133,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 14 135,
    .ite .gt 136 37 37 134,
    .ite .gt 130 37 137 37,
    .bin .sub 63 15,
    .ite .gt 139 37 54 37,
    .bin .sub 54 140,
    .bin .sub 15 62,
    .ite .gt 142 37 37 141,
    .ite .gt 138 37 143 37,
    .bin .sub 96 16,
    .ite .gt 145 37 54 37,
    .bin .sub 54 146,
    .lit 0x4044000000000000 (40) 1,
    .bin .sub 16 148,
    .ite .gt 149 37 37 147,
    .ite .gt 144 37 150 37,
    .bin .sub 57 45,
    .ite .gt 152 37 54 37,
    .bin .sub 54 153,
    .ite .gt 151 37 154 37,
    .bin .sub 55 0,
    .bin .sub 45 156,
    .ite .gt 157 37 54 37,
    .bin .sub 54 158,
    .ite .gt 155 37 159 37,
    .bin .sub 64 53,
    .ite .gt 161 37 54 37,
    .bin .sub 54 162,
    .ite .gt 160 37 163 37,
    .bin .sub 62 1,
    .bin .sub 53 165,
    .ite .gt 166 37 54 37,
    .bin .sub 54 167,
    .ite .gt 164 37 168 37,
    .una .abs 0,
    .una .abs 1,
    .bin .add 170 171,
    .una .abs 2,
    .bin .add 172 173,
    .una .abs 6,
    .bin .add 174 175,
    .una .abs 7,
    .bin .add 176 177,
    .una .abs 8,
    .bin .add 178 179,
    .una .abs 9,
    .bin .add 180 181,
    .una .abs 10,
    .bin .add 182 183,
    .una .abs 11,
    .bin .add 184 185,
    .una .abs 12,
    .bin .add 186 187,
    .una .abs 13,
    .bin .add 188 189,
    .una .abs 14,
    .bin .add 190 191,
    .una .abs 15,
    .bin .add 192 193,
    .una .abs 16,
    .bin .add 194 195,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 197 196,
    .ite .gt 198 37 54 37,
    .una .neg 6,
    .ite .gt 200 37 37 199,
    .ite .gt 6 37 37 201,
    .ite .gt 202 37 169 37,
    .ite .gt 203 37 46 0,
    .bin .add 1 53,
    .ite .gt 203 37 205 1,
    .una .abs 46,
    .bin .sub 13 207,
    .ite .gt 208 37 2 54,
    .ite .gt 203 37 209 2,
    .ite .gt 203 37 40 3,
    .bin .sub 15 44,
    .ite .gt 203 37 212 4,
    .bin .mul 40 212,
    .bin .mul 44 44,
    .bin .mul 9 215,
    .bin .add 214 216,
    .ite .gt 203 37 217 5,
    .ite .gt 203 37 37 54,
    .lit 0xbff3333333333333 (-5404319552844595) 4503599627370496,
    .lit 0x3ff3333333333333 (5404319552844595) 4503599627370496,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936,
    .lit 0x3fa70a3d70a3d70a (3242591731706757) 72057594037927936,
    .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984,
    .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936],
  [204, 206, 210, 211, 213, 218, 219], [⟨.ge, 0, 220⟩, ⟨.le, 0, 221⟩, ⟨.ge, 1, 63⟩, ⟨.le, 1, 62⟩, ⟨.ge, 2, 37⟩, ⟨.le, 2, 54⟩, ⟨.ge, 6, 37⟩, ⟨.le, 6, 37⟩, ⟨.ge, 7, 222⟩, ⟨.le, 7, 223⟩, ⟨.ge, 8, 224⟩, ⟨.le, 8, 88⟩, ⟨.ge, 9, 225⟩, ⟨.le, 9, 96⟩, ⟨.ge, 10, 96⟩, ⟨.le, 10, 103⟩, ⟨.ge, 11, 226⟩, ⟨.le, 11, 227⟩, ⟨.ge, 12, 115⟩, ⟨.le, 12, 119⟩, ⟨.ge, 13, 228⟩, ⟨.le, 13, 229⟩, ⟨.ge, 14, 230⟩, ⟨.le, 14, 231⟩, ⟨.ge, 15, 63⟩, ⟨.le, 15, 62⟩, ⟨.ge, 16, 96⟩, ⟨.le, 16, 148⟩]⟩

def B0 : List Node := [.bin .mul 1 7, .bin .mul 8 14, .bin .mul 0 18, .bin .sub 17 19, .bin .mul 12 16, .bin .mul 11 21, .una .neg 22, .bin .mul 9 14, .bin .add 7 24, .bin .mul 14 14, .bin .mul 8 26, .bin .add 25 27, .bin .mul 15 28, .bin .sub 29 20, .bin .mul 10 30, .bin .mul 10 14, .bin .add 28 32, .una .rcp 33, .bin .mul 31 34, .bin .sub 23 35, .lit 0x0000000000000000 (0) 1, .ite .gt 36 37 23 35, .bin .sub 22 38, .ite .gt 39 37 38 22, .bin .mul 14 40]
def B1 : List Node := [.bin .add 20 41, .una .rcp 28, .bin .mul 42 43, .bin .mul 14 44, .bin .add 0 45, .bin .mul 0 8, .bin .sub 40 47, .bin .add 9 18, .bin .mul 1 49, .bin .sub 48 50, .bin .mul 43 51, .bin .mul 14 52, .lit 0x3ff0000000000000 (1) 1, .lit 0x3ff3333333333333 (6) 5, .lit 0xbff3333333333333 (-6) 5, .bin .sub 56 0, .ite .gt 57 37 54 37, .bin .sub 54 58, .bin .sub 0 55, .ite .gt 60 37 37 59, .lit 0x4020000000000000 (8) 1, .lit 0xc020000000000000 (-8) 1, .bin .sub 63 1, .ite .gt 64 37 54 37, .bin .sub 54 65]
def B2 : List Node := [.bin .sub 1 62, .ite .gt 67 37 37 66, .ite .gt 61 37 68 37, .una .neg 2, .ite .gt 70 37 54 37, .bin .sub 54 71, .bin .sub 2 54, .ite .gt 73 37 37 72, .ite .gt 69 37 74 37, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 76 7, .ite .gt 77 37 54 37, .bin .sub 54 78, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 7 80, .ite .gt 81 37 37 79, .ite .gt 75 37 82 37, .lit 0x3fb999999999999a (1) 10, .bin .sub 84 8, .ite .gt 85 37 54 37, .bin .sub 54 86, .lit 0x4008000000000000 (3) 1, .bin .sub 8 88, .ite .gt 89 37 37 87, .ite .gt 83 37 90 37]
def B3 : List Node := [.lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 92 9, .ite .gt 93 37 54 37, .bin .sub 54 94, .lit 0x3fe0000000000000 (1) 2, .bin .sub 9 96, .ite .gt 97 37 37 95, .ite .gt 91 37 98 37, .bin .sub 96 10, .ite .gt 100 37 54 37, .bin .sub 54 101, .lit 0x4049000000000000 (50) 1, .bin .sub 10 103, .ite .gt 104 37 37 102, .ite .gt 99 37 105 37, .lit 0x3f8eb851eb851eb8 (3) 200, .bin .sub 107 11, .ite .gt 108 37 54 37, .bin .sub 54 109, .lit 0x3fa70a3d70a3d70a (9) 200, .bin .sub 11 111, .ite .gt 112 37 37 110, .ite .gt 106 37 113 37, .lit 0x3fd0000000000000 (1) 4, .bin .sub 115 12]
def B4 : List Node := [.ite .gt 116 37 54 37, .bin .sub 54 117, .lit 0x3ff8000000000000 (3) 2, .bin .sub 12 119, .ite .gt 120 37 37 118, .ite .gt 114 37 121 37, .lit 0x3fd3333333333333 (3) 10, .bin .sub 123 13, .ite .gt 124 37 54 37, .bin .sub 54 125, .lit 0x3feccccccccccccd (9) 10, .bin .sub 13 127, .ite .gt 128 37 37 126, .ite .gt 122 37 129 37, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 131 14, .ite .gt 132 37 54 37, .bin .sub 54 133, .lit 0x3fa999999999999a (1) 20, .bin .sub 14 135, .ite .gt 136 37 37 134, .ite .gt 130 37 137 37, .bin .sub 63 15, .ite .gt 139 37 54 37, .bin .sub 54 140]
def B5 : List Node := [.bin .sub 15 62, .ite .gt 142 37 37 141, .ite .gt 138 37 143 37, .bin .sub 96 16, .ite .gt 145 37 54 37, .bin .sub 54 146, .lit 0x4044000000000000 (40) 1, .bin .sub 16 148, .ite .gt 149 37 37 147, .ite .gt 144 37 150 37, .bin .sub 57 45, .ite .gt 152 37 54 37, .bin .sub 54 153, .ite .gt 151 37 154 37, .bin .sub 55 0, .bin .sub 45 156, .ite .gt 157 37 54 37, .bin .sub 54 158, .ite .gt 155 37 159 37, .bin .sub 64 53, .ite .gt 161 37 54 37, .bin .sub 54 162, .ite .gt 160 37 163 37, .bin .sub 62 1, .bin .sub 53 165]
def B6 : List Node := [.ite .gt 166 37 54 37, .bin .sub 54 167, .ite .gt 164 37 168 37, .una .abs 0, .una .abs 1, .bin .add 170 171, .una .abs 2, .bin .add 172 173, .una .abs 6, .bin .add 174 175, .una .abs 7, .bin .add 176 177, .una .abs 8, .bin .add 178 179, .una .abs 9, .bin .add 180 181, .una .abs 10, .bin .add 182 183, .una .abs 11, .bin .add 184 185, .una .abs 12, .bin .add 186 187, .una .abs 13, .bin .add 188 189, .una .abs 14]
def B7 : List Node := [.bin .add 190 191, .una .abs 15, .bin .add 192 193, .una .abs 16, .bin .add 194 195, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 197 196, .ite .gt 198 37 54 37, .una .neg 6, .ite .gt 200 37 37 199, .ite .gt 6 37 37 201, .ite .gt 202 37 169 37, .ite .gt 203 37 46 0, .bin .add 1 53, .ite .gt 203 37 205 1, .una .abs 46, .bin .sub 13 207, .ite .gt 208 37 2 54, .ite .gt 203 37 209 2, .ite .gt 203 37 40 3, .bin .sub 15 44, .ite .gt 203 37 212 4, .bin .mul 40 212, .bin .mul 44 44, .bin .mul 9 215]
def B8 : List Node := [.bin .add 214 216, .ite .gt 203 37 217 5, .ite .gt 203 37 37 54, .lit 0xbff3333333333333 (-5404319552844595) 4503599627370496, .lit 0x3ff3333333333333 (5404319552844595) 4503599627370496, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936, .lit 0x3fa70a3d70a3d70a (3242591731706757) 72057594037927936, .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984, .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936]
def T8 : List Node := B8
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
  input : ∀ k < 10, f (7 + k) = u k
  rows : Rows f T0 17
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 17 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 17 ∧ Rows f T1 42 := rows_append B0 T1 17 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 42 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 42 ∧ Rows f T2 67 := rows_append B1 T2 42 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 67 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 67 ∧ Rows f T3 92 := rows_append B2 T3 67 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 92 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 92 ∧ Rows f T4 117 := rows_append B3 T4 92 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 117 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 117 ∧ Rows f T5 142 := rows_append B4 T5 117 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 142 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 142 ∧ Rows f T6 167 := rows_append B5 T6 142 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 167 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 167 ∧ Rows f T7 192 := rows_append B6 T7 167 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 192 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 192 ∧ Rows f T8 217 := rows_append B7 T8 192 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 217 := (k7 E).2
theorem S0 (E : Eqs s u f) : f 17 = f 1 * f 7 ∧ f 18 = f 8 * f 14 ∧ f 19 = f 0 * f 18 ∧ f 20 = f 17 - f 19 ∧ f 21 = f 12 * f 16 ∧ f 22 = f 11 * f 21 ∧ f 23 = -f 22 ∧ f 24 = f 9 * f 14 ∧ f 25 = f 7 + f 24 ∧ f 26 = f 14 * f 14 ∧ f 27 = f 8 * f 26 ∧ f 28 = f 25 + f 27 ∧ f 29 = f 15 * f 28 ∧ f 30 = f 29 - f 20 ∧ f 31 = f 10 * f 30 ∧ f 32 = f 10 * f 14 ∧ f 33 = f 28 + f 32 ∧ f 34 = (f 33)⁻¹ ∧ f 35 = f 31 * f 34 ∧ f 36 = f 23 - f 35 ∧ f 37 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = sel (f 37 < f 36) (f 23) (f 35) ∧ f 39 = f 22 - f 38 ∧ f 40 = sel (f 37 < f 39) (f 38) (f 22) ∧ f 41 = f 14 * f 40 ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 1 * f 7 := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 8 * f 14 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = f 0 * f 18 := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 17 - f 19 := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 12 * f 16 := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 11 * f 21 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = -f 22 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 9 * f 14 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 7 + f 24 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 14 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 8 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 25 + f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 15 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 29 - f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 10 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 10 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 28 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 33)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 31 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 23 - f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 37 < f 36) (f 23) (f 35) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 22 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 37 < f 39) (f 38) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 14 * f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = f 20 + f 41 ∧ f 43 = (f 28)⁻¹ ∧ f 44 = f 42 * f 43 ∧ f 45 = f 14 * f 44 ∧ f 46 = f 0 + f 45 ∧ f 47 = f 0 * f 8 ∧ f 48 = f 40 - f 47 ∧ f 49 = f 9 + f 18 ∧ f 50 = f 1 * f 49 ∧ f 51 = f 48 - f 50 ∧ f 52 = f 43 * f 51 ∧ f 53 = f 14 * f 52 ∧ f 54 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 55 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 56 = (((-6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 57 = f 56 - f 0 ∧ f 58 = sel (f 37 < f 57) (f 54) (f 37) ∧ f 59 = f 54 - f 58 ∧ f 60 = f 0 - f 55 ∧ f 61 = sel (f 37 < f 60) (f 37) (f 59) ∧ f 62 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = (((-8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 64 = f 63 - f 1 ∧ f 65 = sel (f 37 < f 64) (f 54) (f 37) ∧ f 66 = f 54 - f 65 ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = f 20 + f 41 := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = (f 28)⁻¹ := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = f 42 * f 43 := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 14 * f 44 := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 0 + f 45 := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 0 * f 8 := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 40 - f 47 := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 9 + f 18 := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 1 * f 49 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 48 - f 50 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 43 * f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 14 * f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((-6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 56 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 37 < f 57) (f 54) (f 37) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 54 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 0 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 37 < f 60) (f 37) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((-8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 63 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 37 < f 64) (f 54) (f 37) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 54 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = f 1 - f 62 ∧ f 68 = sel (f 37 < f 67) (f 37) (f 66) ∧ f 69 = sel (f 37 < f 61) (f 68) (f 37) ∧ f 70 = -f 2 ∧ f 71 = sel (f 37 < f 70) (f 54) (f 37) ∧ f 72 = f 54 - f 71 ∧ f 73 = f 2 - f 54 ∧ f 74 = sel (f 37 < f 73) (f 37) (f 72) ∧ f 75 = sel (f 37 < f 69) (f 74) (f 37) ∧ f 76 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 77 = f 76 - f 7 ∧ f 78 = sel (f 37 < f 77) (f 54) (f 37) ∧ f 79 = f 54 - f 78 ∧ f 80 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 81 = f 7 - f 80 ∧ f 82 = sel (f 37 < f 81) (f 37) (f 79) ∧ f 83 = sel (f 37 < f 75) (f 82) (f 37) ∧ f 84 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 85 = f 84 - f 8 ∧ f 86 = sel (f 37 < f 85) (f 54) (f 37) ∧ f 87 = f 54 - f 86 ∧ f 88 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 89 = f 8 - f 88 ∧ f 90 = sel (f 37 < f 89) (f 37) (f 87) ∧ f 91 = sel (f 37 < f 83) (f 90) (f 37) ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = f 1 - f 62 := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 37 < f 67) (f 37) (f 66) := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 37 < f 61) (f 68) (f 37) := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = -f 2 := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 37 < f 70) (f 54) (f 37) := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 54 - f 71 := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 2 - f 54 := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 37 < f 73) (f 37) (f 72) := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 37 < f 69) (f 74) (f 37) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 76 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 37 < f 77) (f 54) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 54 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 7 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 37 < f 81) (f 37) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 37 < f 75) (f 82) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 84 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 37 < f 85) (f 54) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 54 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 8 - f 88 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 37 < f 89) (f 37) (f 87) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 37 < f 83) (f 90) (f 37) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 93 = f 92 - f 9 ∧ f 94 = sel (f 37 < f 93) (f 54) (f 37) ∧ f 95 = f 54 - f 94 ∧ f 96 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 97 = f 9 - f 96 ∧ f 98 = sel (f 37 < f 97) (f 37) (f 95) ∧ f 99 = sel (f 37 < f 91) (f 98) (f 37) ∧ f 100 = f 96 - f 10 ∧ f 101 = sel (f 37 < f 100) (f 54) (f 37) ∧ f 102 = f 54 - f 101 ∧ f 103 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 104 = f 10 - f 103 ∧ f 105 = sel (f 37 < f 104) (f 37) (f 102) ∧ f 106 = sel (f 37 < f 99) (f 105) (f 37) ∧ f 107 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 108 = f 107 - f 11 ∧ f 109 = sel (f 37 < f 108) (f 54) (f 37) ∧ f 110 = f 54 - f 109 ∧ f 111 = (((9) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 112 = f 11 - f 111 ∧ f 113 = sel (f 37 < f 112) (f 37) (f 110) ∧ f 114 = sel (f 37 < f 106) (f 113) (f 37) ∧ f 115 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 116 = f 115 - f 12 ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = f 92 - f 9 := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 37 < f 93) (f 54) (f 37) := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 54 - f 94 := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 9 - f 96 := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 37 < f 97) (f 37) (f 95) := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 37 < f 91) (f 98) (f 37) := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 96 - f 10 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 37 < f 100) (f 54) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 54 - f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 10 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 37 < f 104) (f 37) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 37 < f 99) (f 105) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 107 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 37 < f 108) (f 54) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 54 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = (((9) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 11 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 37 < f 112) (f 37) (f 110) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 37 < f 106) (f 113) (f 37) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 115 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = sel (f 37 < f 116) (f 54) (f 37) ∧ f 118 = f 54 - f 117 ∧ f 119 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 120 = f 12 - f 119 ∧ f 121 = sel (f 37 < f 120) (f 37) (f 118) ∧ f 122 = sel (f 37 < f 114) (f 121) (f 37) ∧ f 123 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 124 = f 123 - f 13 ∧ f 125 = sel (f 37 < f 124) (f 54) (f 37) ∧ f 126 = f 54 - f 125 ∧ f 127 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 128 = f 13 - f 127 ∧ f 129 = sel (f 37 < f 128) (f 37) (f 126) ∧ f 130 = sel (f 37 < f 122) (f 129) (f 37) ∧ f 131 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 132 = f 131 - f 14 ∧ f 133 = sel (f 37 < f 132) (f 54) (f 37) ∧ f 134 = f 54 - f 133 ∧ f 135 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 136 = f 14 - f 135 ∧ f 137 = sel (f 37 < f 136) (f 37) (f 134) ∧ f 138 = sel (f 37 < f 130) (f 137) (f 37) ∧ f 139 = f 63 - f 15 ∧ f 140 = sel (f 37 < f 139) (f 54) (f 37) ∧ f 141 = f 54 - f 140 ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 37 < f 116) (f 54) (f 37) := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = f 54 - f 117 := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 12 - f 119 := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 37 < f 120) (f 37) (f 118) := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 37 < f 114) (f 121) (f 37) := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 123 - f 13 := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 37 < f 124) (f 54) (f 37) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 54 - f 125 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 13 - f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 37 < f 128) (f 37) (f 126) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 37 < f 122) (f 129) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 131 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 37 < f 132) (f 54) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 54 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 14 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 37 < f 136) (f 37) (f 134) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 37 < f 130) (f 137) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 63 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 37 < f 139) (f 54) (f 37) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 54 - f 140 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = f 15 - f 62 ∧ f 143 = sel (f 37 < f 142) (f 37) (f 141) ∧ f 144 = sel (f 37 < f 138) (f 143) (f 37) ∧ f 145 = f 96 - f 16 ∧ f 146 = sel (f 37 < f 145) (f 54) (f 37) ∧ f 147 = f 54 - f 146 ∧ f 148 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 149 = f 16 - f 148 ∧ f 150 = sel (f 37 < f 149) (f 37) (f 147) ∧ f 151 = sel (f 37 < f 144) (f 150) (f 37) ∧ f 152 = f 57 - f 45 ∧ f 153 = sel (f 37 < f 152) (f 54) (f 37) ∧ f 154 = f 54 - f 153 ∧ f 155 = sel (f 37 < f 151) (f 154) (f 37) ∧ f 156 = f 55 - f 0 ∧ f 157 = f 45 - f 156 ∧ f 158 = sel (f 37 < f 157) (f 54) (f 37) ∧ f 159 = f 54 - f 158 ∧ f 160 = sel (f 37 < f 155) (f 159) (f 37) ∧ f 161 = f 64 - f 53 ∧ f 162 = sel (f 37 < f 161) (f 54) (f 37) ∧ f 163 = f 54 - f 162 ∧ f 164 = sel (f 37 < f 160) (f 163) (f 37) ∧ f 165 = f 62 - f 1 ∧ f 166 = f 53 - f 165 ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = f 15 - f 62 := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 37 < f 142) (f 37) (f 141) := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 37 < f 138) (f 143) (f 37) := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 96 - f 16 := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 37 < f 145) (f 54) (f 37) := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 54 - f 146 := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 16 - f 148 := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 37 < f 149) (f 37) (f 147) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 37 < f 144) (f 150) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 57 - f 45 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 37 < f 152) (f 54) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 54 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 37 < f 151) (f 154) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 55 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 45 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 37 < f 157) (f 54) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 54 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 37 < f 155) (f 159) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 64 - f 53 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 37 < f 161) (f 54) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 54 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 37 < f 160) (f 163) (f 37) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 62 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 53 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = sel (f 37 < f 166) (f 54) (f 37) ∧ f 168 = f 54 - f 167 ∧ f 169 = sel (f 37 < f 164) (f 168) (f 37) ∧ f 170 = |f 0| ∧ f 171 = |f 1| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 2| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 6| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 7| ∧ f 178 = f 176 + f 177 ∧ f 179 = |f 8| ∧ f 180 = f 178 + f 179 ∧ f 181 = |f 9| ∧ f 182 = f 180 + f 181 ∧ f 183 = |f 10| ∧ f 184 = f 182 + f 183 ∧ f 185 = |f 11| ∧ f 186 = f 184 + f 185 ∧ f 187 = |f 12| ∧ f 188 = f 186 + f 187 ∧ f 189 = |f 13| ∧ f 190 = f 188 + f 189 ∧ f 191 = |f 14| ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 37 < f 166) (f 54) (f 37) := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 54 - f 167 := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 37 < f 164) (f 168) (f 37) := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 0| := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 1| := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 2| := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 6| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 + f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 182 + f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 184 + f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 186 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = f 190 + f 191 ∧ f 193 = |f 15| ∧ f 194 = f 192 + f 193 ∧ f 195 = |f 16| ∧ f 196 = f 194 + f 195 ∧ f 197 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 198 = f 197 - f 196 ∧ f 199 = sel (f 37 < f 198) (f 54) (f 37) ∧ f 200 = -f 6 ∧ f 201 = sel (f 37 < f 200) (f 37) (f 199) ∧ f 202 = sel (f 37 < f 6) (f 37) (f 201) ∧ f 203 = sel (f 37 < f 202) (f 169) (f 37) ∧ f 204 = sel (f 37 < f 203) (f 46) (f 0) ∧ f 205 = f 1 + f 53 ∧ f 206 = sel (f 37 < f 203) (f 205) (f 1) ∧ f 207 = |f 46| ∧ f 208 = f 13 - f 207 ∧ f 209 = sel (f 37 < f 208) (f 2) (f 54) ∧ f 210 = sel (f 37 < f 203) (f 209) (f 2) ∧ f 211 = sel (f 37 < f 203) (f 40) (f 3) ∧ f 212 = f 15 - f 44 ∧ f 213 = sel (f 37 < f 203) (f 212) (f 4) ∧ f 214 = f 40 * f 212 ∧ f 215 = f 44 * f 44 ∧ f 216 = f 9 * f 215 ∧ True := (k7 E).1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = |f 15| := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 16| := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 197 - f 196 := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 37 < f 198) (f 54) (f 37) := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = -f 6 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 37 < f 200) (f 37) (f 199) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 37 < f 6) (f 37) (f 201) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 37 < f 202) (f 169) (f 37) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 37 < f 203) (f 46) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 1 + f 53 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 37 < f 203) (f 205) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 46| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 13 - f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 37 < f 208) (f 2) (f 54) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = sel (f 37 < f 203) (f 209) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 37 < f 203) (f 40) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 15 - f 44 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = sel (f 37 < f 203) (f 212) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 40 * f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 44 * f 44 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 9 * f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 217 = f 214 + f 216 ∧ f 218 = sel (f 37 < f 203) (f 217) (f 5) ∧ f 219 = sel (f 37 < f 203) (f 37) (f 54) ∧ f 220 = (((-5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 221 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 222 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ f 223 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 224 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 225 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 226 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 227 = (((3242591731706757) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 228 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 229 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 230 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 231 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ True := a8 E
theorem r217 (E : Eqs s u f) : f 217 = f 214 + f 216 := (S8 E).1
theorem r218 (E : Eqs s u f) : f 218 = sel (f 37 < f 203) (f 217) (f 5) := (S8 E).2.1
theorem r219 (E : Eqs s u f) : f 219 = sel (f 37 < f 203) (f 37) (f 54) := (S8 E).2.2.1
theorem r220 (E : Eqs s u f) : f 220 = (((-5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S8 E).2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S8 E).2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = (((3242591731706757) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n37 (E : Eqs s u f) : f 37 = (0:ℝ) := lit_of (r37 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (1:ℝ) := lit_of (r54 E) (by norm_num)
theorem n55 (E : Eqs s u f) : f 55 = (6/5:ℝ) := lit_of (r55 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (-6/5:ℝ) := lit_of (r56 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (8:ℝ) := lit_of (r62 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (-8:ℝ) := lit_of (r63 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (1/5000:ℝ) := lit_of (r76 E) (by norm_num)
theorem n80 (E : Eqs s u f) : f 80 = (1/50:ℝ) := lit_of (r80 E) (by norm_num)
theorem n84 (E : Eqs s u f) : f 84 = (1/10:ℝ) := lit_of (r84 E) (by norm_num)
theorem n88 (E : Eqs s u f) : f 88 = (3:ℝ) := lit_of (r88 E) (by norm_num)
theorem n92 (E : Eqs s u f) : f 92 = (1/500:ℝ) := lit_of (r92 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (1/2:ℝ) := lit_of (r96 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (50:ℝ) := lit_of (r103 E) (by norm_num)
theorem n107 (E : Eqs s u f) : f 107 = (3/200:ℝ) := lit_of (r107 E) (by norm_num)
theorem n111 (E : Eqs s u f) : f 111 = (9/200:ℝ) := lit_of (r111 E) (by norm_num)
theorem n115 (E : Eqs s u f) : f 115 = (1/4:ℝ) := lit_of (r115 E) (by norm_num)
theorem n119 (E : Eqs s u f) : f 119 = (3/2:ℝ) := lit_of (r119 E) (by norm_num)
theorem n123 (E : Eqs s u f) : f 123 = (3/10:ℝ) := lit_of (r123 E) (by norm_num)
theorem n127 (E : Eqs s u f) : f 127 = (9/10:ℝ) := lit_of (r127 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (1/100000:ℝ) := lit_of (r131 E) (by norm_num)
theorem n135 (E : Eqs s u f) : f 135 = (1/20:ℝ) := lit_of (r135 E) (by norm_num)
theorem n148 (E : Eqs s u f) : f 148 = (40:ℝ) := lit_of (r148 E) (by norm_num)
theorem n197 (E : Eqs s u f) : f 197 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r197 E) (by norm_num)
theorem n220 (E : Eqs s u f) : f 220 = (-5404319552844595/4503599627370496:ℝ) := lit_of (r220 E) (by norm_num)
theorem n221 (E : Eqs s u f) : f 221 = (5404319552844595/4503599627370496:ℝ) := lit_of (r221 E) (by norm_num)
theorem n222 (E : Eqs s u f) : f 222 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r222 E) (by norm_num)
theorem n223 (E : Eqs s u f) : f 223 = (5764607523034235/288230376151711744:ℝ) := lit_of (r223 E) (by norm_num)
theorem n224 (E : Eqs s u f) : f 224 = (3602879701896397/36028797018963968:ℝ) := lit_of (r224 E) (by norm_num)
theorem n225 (E : Eqs s u f) : f 225 = (1152921504606847/576460752303423488:ℝ) := lit_of (r225 E) (by norm_num)
theorem n226 (E : Eqs s u f) : f 226 = (1080863910568919/72057594037927936:ℝ) := lit_of (r226 E) (by norm_num)
theorem n227 (E : Eqs s u f) : f 227 = (3242591731706757/72057594037927936:ℝ) := lit_of (r227 E) (by norm_num)
theorem n228 (E : Eqs s u f) : f 228 = (5404319552844595/18014398509481984:ℝ) := lit_of (r228 E) (by norm_num)
theorem n229 (E : Eqs s u f) : f 229 = (8106479329266893/9007199254740992:ℝ) := lit_of (r229 E) (by norm_num)
theorem n230 (E : Eqs s u f) : f 230 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r230 E) (by norm_num)
theorem n231 (E : Eqs s u f) : f 231 = (3602879701896397/72057594037927936:ℝ) := lit_of (r231 E) (by norm_num)
def P58 (f : ℕ → ℝ) : Prop := (f 37 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n54 E) (n37 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n54 E) (b58 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 60) ∧ P59 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n37 E) (b59 E)
def P65 (f : ℕ → ℝ) : Prop := (f 37 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n54 E) (n37 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n54 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 67) ∧ P66 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and_not (r68 E) Iff.rfl (n37 E) (b66 E)
def P69 (f : ℕ → ℝ) : Prop := P61 f ∧ P68 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and (r69 E) ((gt_zero (n37 E) rfl).trans (says_pos (b61 E))) (b68 E) (n37 E)
def P71 (f : ℕ → ℝ) : Prop := (f 37 < f 70)
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_if (r71 E) (n54 E) (n37 E) Iff.rfl
def P72 (f : ℕ → ℝ) : Prop := ¬P71 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_not (r72 E) (n54 E) (b71 E)
def P74 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 73) ∧ P72 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and_not (r74 E) Iff.rfl (n37 E) (b72 E)
def P75 (f : ℕ → ℝ) : Prop := P69 f ∧ P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and (r75 E) ((gt_zero (n37 E) rfl).trans (says_pos (b69 E))) (b74 E) (n37 E)
def P78 (f : ℕ → ℝ) : Prop := (f 37 < f 77)
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_if (r78 E) (n54 E) (n37 E) Iff.rfl
def P79 (f : ℕ → ℝ) : Prop := ¬P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_not (r79 E) (n54 E) (b78 E)
def P82 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 81) ∧ P79 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and_not (r82 E) Iff.rfl (n37 E) (b79 E)
def P83 (f : ℕ → ℝ) : Prop := P75 f ∧ P82 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_and (r83 E) ((gt_zero (n37 E) rfl).trans (says_pos (b75 E))) (b82 E) (n37 E)
def P86 (f : ℕ → ℝ) : Prop := (f 37 < f 85)
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_if (r86 E) (n54 E) (n37 E) Iff.rfl
def P87 (f : ℕ → ℝ) : Prop := ¬P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_not (r87 E) (n54 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 89) ∧ P87 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and_not (r90 E) Iff.rfl (n37 E) (b87 E)
def P91 (f : ℕ → ℝ) : Prop := P83 f ∧ P90 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and (r91 E) ((gt_zero (n37 E) rfl).trans (says_pos (b83 E))) (b90 E) (n37 E)
def P94 (f : ℕ → ℝ) : Prop := (f 37 < f 93)
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_if (r94 E) (n54 E) (n37 E) Iff.rfl
def P95 (f : ℕ → ℝ) : Prop := ¬P94 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_not (r95 E) (n54 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 97) ∧ P95 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and_not (r98 E) Iff.rfl (n37 E) (b95 E)
def P99 (f : ℕ → ℝ) : Prop := P91 f ∧ P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and (r99 E) ((gt_zero (n37 E) rfl).trans (says_pos (b91 E))) (b98 E) (n37 E)
def P101 (f : ℕ → ℝ) : Prop := (f 37 < f 100)
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_if (r101 E) (n54 E) (n37 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_not (r102 E) (n54 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 104) ∧ P102 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n37 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := P99 f ∧ P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and (r106 E) ((gt_zero (n37 E) rfl).trans (says_pos (b99 E))) (b105 E) (n37 E)
def P109 (f : ℕ → ℝ) : Prop := (f 37 < f 108)
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_if (r109 E) (n54 E) (n37 E) Iff.rfl
def P110 (f : ℕ → ℝ) : Prop := ¬P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_not (r110 E) (n54 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 112) ∧ P110 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and_not (r113 E) Iff.rfl (n37 E) (b110 E)
def P114 (f : ℕ → ℝ) : Prop := P106 f ∧ P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and (r114 E) ((gt_zero (n37 E) rfl).trans (says_pos (b106 E))) (b113 E) (n37 E)
def P117 (f : ℕ → ℝ) : Prop := (f 37 < f 116)
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_if (r117 E) (n54 E) (n37 E) Iff.rfl
def P118 (f : ℕ → ℝ) : Prop := ¬P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_not (r118 E) (n54 E) (b117 E)
def P121 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 120) ∧ P118 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and_not (r121 E) Iff.rfl (n37 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := P114 f ∧ P121 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and (r122 E) ((gt_zero (n37 E) rfl).trans (says_pos (b114 E))) (b121 E) (n37 E)
def P125 (f : ℕ → ℝ) : Prop := (f 37 < f 124)
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_if (r125 E) (n54 E) (n37 E) Iff.rfl
def P126 (f : ℕ → ℝ) : Prop := ¬P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_not (r126 E) (n54 E) (b125 E)
def P129 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 128) ∧ P126 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_and_not (r129 E) Iff.rfl (n37 E) (b126 E)
def P130 (f : ℕ → ℝ) : Prop := P122 f ∧ P129 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and (r130 E) ((gt_zero (n37 E) rfl).trans (says_pos (b122 E))) (b129 E) (n37 E)
def P133 (f : ℕ → ℝ) : Prop := (f 37 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n54 E) (n37 E) Iff.rfl
def P134 (f : ℕ → ℝ) : Prop := ¬P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_not (r134 E) (n54 E) (b133 E)
def P137 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 136) ∧ P134 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and_not (r137 E) Iff.rfl (n37 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := P130 f ∧ P137 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and (r138 E) ((gt_zero (n37 E) rfl).trans (says_pos (b130 E))) (b137 E) (n37 E)
def P140 (f : ℕ → ℝ) : Prop := (f 37 < f 139)
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_if (r140 E) (n54 E) (n37 E) Iff.rfl
def P141 (f : ℕ → ℝ) : Prop := ¬P140 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_not (r141 E) (n54 E) (b140 E)
def P143 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 142) ∧ P141 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and_not (r143 E) Iff.rfl (n37 E) (b141 E)
def P144 (f : ℕ → ℝ) : Prop := P138 f ∧ P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and (r144 E) ((gt_zero (n37 E) rfl).trans (says_pos (b138 E))) (b143 E) (n37 E)
def P146 (f : ℕ → ℝ) : Prop := (f 37 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n54 E) (n37 E) Iff.rfl
def P147 (f : ℕ → ℝ) : Prop := ¬P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_not (r147 E) (n54 E) (b146 E)
def P150 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 149) ∧ P147 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and_not (r150 E) Iff.rfl (n37 E) (b147 E)
def P151 (f : ℕ → ℝ) : Prop := P144 f ∧ P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_and (r151 E) ((gt_zero (n37 E) rfl).trans (says_pos (b144 E))) (b150 E) (n37 E)
def P153 (f : ℕ → ℝ) : Prop := (f 37 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n54 E) (n37 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n54 E) (b153 E)
def P155 (f : ℕ → ℝ) : Prop := P151 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n37 E) rfl).trans (says_pos (b151 E))) (b154 E) (n37 E)
def P158 (f : ℕ → ℝ) : Prop := (f 37 < f 157)
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_if (r158 E) (n54 E) (n37 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_not (r159 E) (n54 E) (b158 E)
def P160 (f : ℕ → ℝ) : Prop := P155 f ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and (r160 E) ((gt_zero (n37 E) rfl).trans (says_pos (b155 E))) (b159 E) (n37 E)
def P162 (f : ℕ → ℝ) : Prop := (f 37 < f 161)
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_if (r162 E) (n54 E) (n37 E) Iff.rfl
def P163 (f : ℕ → ℝ) : Prop := ¬P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_not (r163 E) (n54 E) (b162 E)
def P164 (f : ℕ → ℝ) : Prop := P160 f ∧ P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and (r164 E) ((gt_zero (n37 E) rfl).trans (says_pos (b160 E))) (b163 E) (n37 E)
def P167 (f : ℕ → ℝ) : Prop := (f 37 < f 166)
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_if (r167 E) (n54 E) (n37 E) Iff.rfl
def P168 (f : ℕ → ℝ) : Prop := ¬P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_not (r168 E) (n54 E) (b167 E)
def P169 (f : ℕ → ℝ) : Prop := P164 f ∧ P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and (r169 E) ((gt_zero (n37 E) rfl).trans (says_pos (b164 E))) (b168 E) (n37 E)
def P199 (f : ℕ → ℝ) : Prop := (f 37 < f 198)
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_if (r199 E) (n54 E) (n37 E) Iff.rfl
def P201 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 200) ∧ P199 f
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_and_not (r201 E) Iff.rfl (n37 E) (b199 E)
def P202 (f : ℕ → ℝ) : Prop := ¬(f 37 < f 6) ∧ P201 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_and_not (r202 E) Iff.rfl (n37 E) (b201 E)
def P203 (f : ℕ → ℝ) : Prop := P202 f ∧ P169 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_and (r203 E) ((gt_zero (n37 E) rfl).trans (says_pos (b202 E))) (b169 E) (n37 E)
def P219 (f : ℕ → ℝ) : Prop := ¬P203 f
theorem b219 (E : Eqs s u f) : Says (f 219) (P219 f) := says_unless (r219 E) (n37 E) (n54 E) ((gt_zero (n37 E) rfl).trans (says_pos (b203 E)))
noncomputable def p57 (s u : ℕ → ℝ) : ℝ := ((-6/5:ℝ) - (s 0))
theorem t57 (E : Eqs s u f) : f 57 = (p57 s u) := (sub_of (r57 E) (n56 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 37 < f 57) ↔ ((-6/5:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (t57 E)))
theorem g1 (E : Eqs s u f) : ¬(f 37 < f 60) ↔ ((s 0) ≤ (6/5:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r60 E) (l0 E) (n55 E))))
noncomputable def p64 (s u : ℕ → ℝ) : ℝ := ((-8:ℝ) - (s 1))
theorem t64 (E : Eqs s u f) : f 64 = (p64 s u) := (sub_of (r64 E) (n63 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 37 < f 64) ↔ ((-8:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (t64 E)))
theorem g3 (E : Eqs s u f) : ¬(f 37 < f 67) ↔ ((s 1) ≤ (8:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r67 E) (l1 E) (n62 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 37 < f 70) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((neg_of (r70 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 37 < f 73) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r73 E) (l2 E) (n54 E))))
theorem g6 (E : Eqs s u f) : ¬(f 37 < f 77) ↔ ((1/5000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r77 E) (n76 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 37 < f 81) ↔ ((u 0) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r81 E) (l7 E) (n80 E))))
theorem g8 (E : Eqs s u f) : ¬(f 37 < f 85) ↔ ((1/10:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r85 E) (n84 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 37 < f 89) ↔ ((u 1) ≤ (3:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r89 E) (l8 E) (n88 E))))
theorem g10 (E : Eqs s u f) : ¬(f 37 < f 93) ↔ ((1/500:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r93 E) (n92 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 37 < f 97) ↔ ((u 2) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r97 E) (l9 E) (n96 E))))
theorem g12 (E : Eqs s u f) : ¬(f 37 < f 100) ↔ ((1/2:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r100 E) (n96 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 37 < f 104) ↔ ((u 3) ≤ (50:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r104 E) (l10 E) (n103 E))))
theorem g14 (E : Eqs s u f) : ¬(f 37 < f 108) ↔ ((3/200:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r108 E) (n107 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 37 < f 112) ↔ ((u 4) ≤ (9/200:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r112 E) (l11 E) (n111 E))))
theorem g16 (E : Eqs s u f) : ¬(f 37 < f 116) ↔ ((1/4:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r116 E) (n115 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 37 < f 120) ↔ ((u 5) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r120 E) (l12 E) (n119 E))))
theorem g18 (E : Eqs s u f) : ¬(f 37 < f 124) ↔ ((3/10:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r124 E) (n123 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 37 < f 128) ↔ ((u 6) ≤ (9/10:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r128 E) (l13 E) (n127 E))))
theorem g20 (E : Eqs s u f) : ¬(f 37 < f 132) ↔ ((1/100000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r132 E) (n131 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 37 < f 136) ↔ ((u 7) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r136 E) (l14 E) (n135 E))))
theorem g22 (E : Eqs s u f) : ¬(f 37 < f 139) ↔ ((-8:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r139 E) (n63 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 37 < f 142) ↔ ((u 8) ≤ (8:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r142 E) (l15 E) (n62 E))))
theorem g24 (E : Eqs s u f) : ¬(f 37 < f 145) ↔ ((1/2:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r145 E) (n96 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 37 < f 149) ↔ ((u 9) ≤ (40:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r149 E) (l16 E) (n148 E))))
theorem g26 (E : Eqs s u f) : ¬(f 37 < f 200) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((neg_of (r200 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 37 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
noncomputable def p18 (s u : ℕ → ℝ) : ℝ := ((u 1) * (u 7))
theorem t18 (E : Eqs s u f) : f 18 = (p18 s u) := (mul_of (r18 E) (l8 E) (l14 E))
theorem e2 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) - (x2 * (x3 * x4))) = ((x1 * x0) - ((x4 * x3) * x2)) := by field_identity
theorem t20 (E : Eqs s u f) : f 20 = (c2 s u) := ((sub_of (r20 E) (mul_of (r17 E) (l1 E) (l7 E)) (mul_of (r19 E) (l0 E) (t18 E))).trans (e2 (s 1) (u 0) (s 0) (u 1) (u 7)))
theorem e3 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x1 * x2) * x0) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c0 s u) := ((mul_of (r22 E) (l11 E) (mul_of (r21 E) (l12 E) (l16 E))).trans (e3 (u 4) (u 5) (u 9)))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := (-(c0 s u))
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (neg_of (r23 E) (t22 E))
theorem e4 (x0 x1 x2 x3 : ℝ) : ((x0 + (x1 * x2)) + (x3 * (x2 * x2))) = ((x0 + (x2 * x1)) + ((x2 ^ 2) * x3)) := by field_identity
theorem t28 (E : Eqs s u f) : f 28 = (c1 s u) := ((add_of (r28 E) (add_of (r25 E) (l7 E) (mul_of (r24 E) (l9 E) (l14 E))) (mul_of (r27 E) (l8 E) (mul_of (r26 E) (l14 E) (l14 E)))).trans (e4 (u 0) (u 2) (u 7) (u 1)))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * ((x1 * x2) - x3)) * ((x2 + (x0 * x4))⁻¹)) = ((x0 * ((x2 * x1) - x3)) / (x2 + (x4 * x0))) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c3 s u) := ((mul_of (r35 E) (mul_of (r31 E) (l10 E) (sub_of (r30 E) (mul_of (r29 E) (l15 E) (t28 E)) (t20 E))) (rcp_of (r34 E) (add_of (r33 E) (t28 E) (mul_of (r32 E) (l10 E) (l14 E))))).trans (e5 (u 3) (u 8) (c1 s u) (c2 s u) (u 7)))
theorem t38 (E : Eqs s u f) : f 38 = (max (-(c0 s u)) (c3 s u)) := ((max_sel (r38 E) (n37 E) (sub_of (r36 E) (t23 E) (t35 E)) (t23 E) (t35 E)))
theorem t40 (E : Eqs s u f) : f 40 = (c4 s u) := ((min_sel (r40 E) (n37 E) (sub_of (r39 E) (t22 E) (t38 E)) (t38 E) (t22 E)))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((c1 s u)⁻¹)
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (rcp_of (r43 E) (t28 E))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 + (x1 * x2)) * (x3⁻¹)) = ((x0 + (x1 * x2)) / x3) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c5 s u) := ((mul_of (r44 E) (add_of (r42 E) (t20 E) (mul_of (r41 E) (l14 E) (t40 E))) (t43 E)).trans (e6 (c2 s u) (u 7) (c4 s u) (c1 s u)))
noncomputable def p45 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c5 s u))
theorem t45 (E : Eqs s u f) : f 45 = (p45 s u) := (mul_of (r45 E) (l14 E) (t44 E))
theorem g28 (E : Eqs s u f) : ¬(f 37 < f 152) ↔ (((-6/5:ℝ) - (s 0)) ≤ ((u 7) * (c7 s u))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r152 E) (t57 E) (t45 E))))
theorem g29 (E : Eqs s u f) : ¬(f 37 < f 157) ↔ (((u 7) * (c7 s u)) ≤ ((6/5:ℝ) - (s 0))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r157 E) (t45 E) (sub_of (r156 E) (n55 E) (l0 E)))))
theorem e7 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((x0⁻¹) * ((x1 - (x2 * x3)) - (x4 * (x5 + (x3 * x6))))) = (((x1 - (x3 * x2)) - ((x5 + (x6 * x3)) * x4)) / x0) := by field_identity
theorem t52 (E : Eqs s u f) : f 52 = (c6 s u) := ((mul_of (r52 E) (t43 E) (sub_of (r51 E) (sub_of (r48 E) (t40 E) (mul_of (r47 E) (l0 E) (l8 E))) (mul_of (r50 E) (l1 E) (add_of (r49 E) (l9 E) (t18 E))))).trans (e7 (c1 s u) (c4 s u) (s 0) (u 1) (s 1) (u 2) (u 7)))
noncomputable def p53 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c6 s u))
theorem t53 (E : Eqs s u f) : f 53 = (p53 s u) := (mul_of (r53 E) (l14 E) (t52 E))
theorem g30 (E : Eqs s u f) : ¬(f 37 < f 161) ↔ (((-8:ℝ) - (s 1)) ≤ ((u 7) * (c6 s u))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r161 E) (t64 E) (t53 E))))
theorem g31 (E : Eqs s u f) : ¬(f 37 < f 166) ↔ (((u 7) * (c6 s u)) ≤ ((8:ℝ) - (s 1))) := ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r166 E) (t53 E) (sub_of (r165 E) (n62 E) (l1 E)))))
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (6/5:ℝ) := abs_le_of (r170 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (8:ℝ) := abs_le_of (r171 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (46/5:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (1:ℝ) := abs_le_of (r173 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (51/5:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (0:ℝ) := abs_le_of (r175 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (51/5:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (1/50:ℝ) := abs_le_of (r177 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (511/50:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (3:ℝ) := abs_le_of (r179 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (661/50:ℝ) := add_bound (r180 E) (m178 E h) (m179 E h) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (1/2:ℝ) := abs_le_of (r181 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (343/25:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (50:ℝ) := abs_le_of (r183 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (1593/25:ℝ) := add_bound (r184 E) (m182 E h) (m183 E h) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (9/200:ℝ) := abs_le_of (r185 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (12753/200:ℝ) := add_bound (r186 E) (m184 E h) (m185 E h) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (3/2:ℝ) := abs_le_of (r187 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (13053/200:ℝ) := add_bound (r188 E) (m186 E h) (m187 E h) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (9/10:ℝ) := abs_le_of (r189 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (13233/200:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (1/20:ℝ) := abs_le_of (r191 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (13243/200:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (8:ℝ) := abs_le_of (r193 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (14843/200:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (40:ℝ) := abs_le_of (r195 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (22843/200:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P203 f) : Valid s u := by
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
  have q40 := q37.1
  have q41 := q37.2
  have q42 := q35.1
  have q43 := q35.2
  have q44 := q33.1
  have q45 := q33.2
  have q46 := q31.1
  have q47 := q31.2
  have q48 := q29.1
  have q49 := q29.2
  have q50 := q27.1
  have q51 := q27.2
  have q52 := q25.1
  have q53 := q25.2
  have q54 := q23.1
  have q55 := q23.2
  have q56 := q21.1
  have q57 := q21.2
  have q58 := q19.1
  have q59 := q19.2
  have q60 := q17.1
  have q61 := q17.2
  have q62 := q15.1
  have q63 := q15.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q39) (And.intro ((g1 E).1 q38) (And.intro ((g2 E).1 q41) (And.intro ((g3 E).1 q40) (And.intro ((g4 E).1 q43) (And.intro ((g5 E).1 q42) (And.intro ((g6 E).1 q45) ((g7 E).1 q44)))))))) (And.intro (And.intro ((g8 E).1 q47) (And.intro ((g9 E).1 q46) (And.intro ((g10 E).1 q49) (And.intro ((g11 E).1 q48) (And.intro ((g12 E).1 q51) (And.intro ((g13 E).1 q50) (And.intro ((g14 E).1 q53) ((g15 E).1 q52)))))))) (And.intro (And.intro ((g16 E).1 q55) (And.intro ((g17 E).1 q54) (And.intro ((g18 E).1 q57) (And.intro ((g19 E).1 q56) (And.intro ((g20 E).1 q59) (And.intro ((g21 E).1 q58) (And.intro ((g22 E).1 q61) ((g23 E).1 q60)))))))) (And.intro ((g24 E).1 q63) ((g25 E).1 q62))))) (And.intro ((g26 E).1 q4) (And.intro ((g27 E).1 q2) (And.intro ((g28 E).1 q13) (And.intro ((g29 E).1 q11) (And.intro ((g30 E).1 q9) ((g31 E).1 q7)))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P203 f := by
  have v61 : P61 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v68 : P68 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v69 : P69 f := And.intro v61 v68
  have v74 : P74 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v75 : P75 f := And.intro v69 v74
  have v82 : P82 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v83 : P83 f := And.intro v75 v82
  have v90 : P90 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v91 : P91 f := And.intro v83 v90
  have v98 : P98 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v99 : P99 f := And.intro v91 v98
  have v105 : P105 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v106 : P106 f := And.intro v99 v105
  have v113 : P113 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v114 : P114 f := And.intro v106 v113
  have v121 : P121 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v122 : P122 f := And.intro v114 v121
  have v129 : P129 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v130 : P130 f := And.intro v122 v129
  have v137 : P137 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v138 : P138 f := And.intro v130 v137
  have v143 : P143 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v144 : P144 f := And.intro v138 v143
  have v150 : P150 f := And.intro ((g25 E).2 h.1.2.2.2.2) ((g24 E).2 h.1.2.2.2.1)
  have v151 : P151 f := And.intro v144 v150
  have v155 : P155 f := And.intro v151 ((g28 E).2 h.2.2.2.1)
  have v160 : P160 f := And.intro v155 ((g29 E).2 h.2.2.2.2.1)
  have v164 : P164 f := And.intro v160 ((g30 E).2 h.2.2.2.2.2.1)
  have v169 : P169 f := And.intro v164 ((g31 E).2 h.2.2.2.2.2.2)
  have v201 : P201 f := And.intro ((g26 E).2 h.2.1) ((gt_zero (n37 E) rfl).2 (fits (r198 E) (n197 E) (m196 E h) (by norm_num)))
  have v202 : P202 f := And.intro ((g27 E).2 h.2.2.1) v201
  have v203 : P203 f := And.intro v202 v169
  exact v203
theorem valid (E : Eqs s u f) : f 37 < f 203 ↔ Valid s u :=
  ((gt_zero (n37 E) rfl).trans (says_pos (b203 E))).trans ⟨back E, forth E⟩
theorem t46 (E : Eqs s u f) : f 46 = (c9 s u) := (add_of (r46 E) (l0 E) (t45 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 204 = (c9 s u) := (pick_yes (r204 E) (valid E) h).trans (t46 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 204 = (s 0) := (pick_no (r204 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t205 (E : Eqs s u f) : f 205 = (c10 s u) := (add_of (r205 E) (l1 E) (t53 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 206 = (c10 s u) := (pick_yes (r206 E) (valid E) h).trans (t205 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 206 = (s 1) := (pick_no (r206 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t207 (E : Eqs s u f) : f 207 = (abs (c9 s u)) := (abs_of (r207 E) (t46 E))
theorem t209 (E : Eqs s u f) : f 209 = (c14 s u) := (unless_of (r209 E) ((not_congr (gt_zero (n37 E) rfl)).trans (le_iff (sub_of (r208 E) (l13 E) (t207 E)))) (l2 E) (n54 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 210 = (c14 s u) := (pick_yes (r210 E) (valid E) h).trans (t209 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 210 = (s 2) := (pick_no (r210 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 211 = (c11 s u) := (pick_yes (r211 E) (valid E) h).trans (t40 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 211 = (s 3) := (pick_no (r211 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t212 (E : Eqs s u f) : f 212 = (c8 s u) := (sub_of (r212 E) (l15 E) (t44 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 213 = (c12 s u) := (pick_yes (r213 E) (valid E) h).trans (t212 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 213 = (s 4) := (pick_no (r213 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e8 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * (x3 * x3))) = ((x0 * x1) + (x2 * (x3 ^ 2))) := by field_identity
theorem t217 (E : Eqs s u f) : f 217 = (c13 s u) := ((add_of (r217 E) (mul_of (r214 E) (t40 E) (t212 E)) (mul_of (r216 E) (l9 E) (mul_of (r215 E) (t44 E) (t44 E)))).trans (e8 (c4 s u) (c8 s u) (u 2) (c5 s u)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 218 = (c13 s u) := (pick_yes (r218 E) (valid E) h).trans (t217 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 218 = (s 5) := (pick_no (r218 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 219 = (0:ℝ) := (pick_yes (r219 E) (valid E) h).trans (n37 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 219 = (1:ℝ) := (pick_no (r219 E) (valid E) h).trans (n54 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 6900061362979371225069798806780631774677164080212971513630730332536832 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 402994350491446617261515421365686122110928155592859947205239111680 k = true → prog.defR s u k := closed_sound (C := 402994350491446617261515421365686122110928155592859947205239111680) (K := []) (N := [28, 33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t28 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.1.2.2.1))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.1)))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t28 (eqs s u)) (mul_of (r32 (eqs s u)) (l10 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.1.2.2.1))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.1)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1))))) trivial)) trivial
theorem d155 (s u : ℕ → ℝ) : prog.defR s u 155 := (defR_ite (k := 138) (c := .gt) (a := 151) (b := 37) (x := 154) (y := 37) wf (by decide +kernel) (by decide +kernel) (dU s u 151 (by decide +kernel) (by decide +kernel)) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 39962935395766876669632007144820121368084217856) (K := []) (N := [28, 33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t28 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t28 (eqs s u)) (mul_of (r32 (eqs s u)) (l10 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.2.2)))))) trivial)) trivial 154 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d160 (s u : ℕ → ℝ) : prog.defR s u 160 := (defR_ite (k := 143) (c := .gt) (a := 155) (b := 37) (x := 159) (y := 37) wf (by decide +kernel) (by decide +kernel) (d155 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1370157784997721485815954530671569444491709251584) (K := []) (N := [28, 33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t28 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t28 (eqs s u)) (mul_of (r32 (eqs s u)) (l10 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.2.2)))))) trivial)) trivial 159 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d164 (s u : ℕ → ℝ) : prog.defR s u 164 := (defR_ite (k := 147) (c := .gt) (a := 160) (b := 37) (x := 163) (y := 37) wf (by decide +kernel) (by decide +kernel) (d160 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 20461022922632640854851587658055668290348266684416) (K := []) (N := [28, 33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t28 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t28 (eqs s u)) (mul_of (r32 (eqs s u)) (l10 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2)))))) trivial)) trivial 163 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d169 (s u : ℕ → ℝ) : prog.defR s u 169 := (defR_ite (k := 152) (c := .gt) (a := 164) (b := 37) (x := 168) (y := 37) wf (by decide +kernel) (by decide +kernel) (d164 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 701520785918833400737768719703820497019920694771712) (K := []) (N := [28, 33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t28 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t28 (eqs s u)) (mul_of (r32 (eqs s u)) (l10 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n37 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))) trivial)) trivial 168 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem d203 (s u : ℕ → ℝ) : prog.defR s u 203 := (defR_ite (k := 186) (c := .gt) (a := 202) (b := 37) (x := 169) (y := 37) wf (by decide +kernel) (by decide +kernel) (dU s u 202 (by decide +kernel) (by decide +kernel)) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t0 => (d169 s u)) (fun t0 => (dU s u 37 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 46 := dV h 46 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 187) (c := .gt) (a := 203) (b := 37) (x := 46) (y := 0) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 205 := dV h 205 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 189) (c := .gt) (a := 203) (b := 37) (x := 205) (y := 1) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 209 := dV h 209 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 193) (c := .gt) (a := 203) (b := 37) (x := 209) (y := 2) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 40 := dV h 40 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 194) (c := .gt) (a := 203) (b := 37) (x := 40) (y := 3) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 212 := dV h 212 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 196) (c := .gt) (a := 203) (b := 37) (x := 212) (y := 4) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 217 := dV h 217 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 201) (c := .gt) (a := 203) (b := 37) (x := 217) (y := 5) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 37 := dV h 37 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 202) (c := .gt) (a := 203) (b := 37) (x := 37) (y := 54) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 37 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 54 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 10 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 10 6 Valid next := judged

#print axioms verdict
