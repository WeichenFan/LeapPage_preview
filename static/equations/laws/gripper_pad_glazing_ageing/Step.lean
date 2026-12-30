import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract gripper_pad_glazing_ageing, SHA-256 ee2e6bfa7c171f9e59ff2956cdb061ea81247e3d8f6cdee178cbc80a512f4b94. `s j` are the states, `u k` the inputs:
(s 0) a_age
(s 1) pad_replace_due
(s 2) C10_eff
(s 3) F_pinch
(s 4) F_grip_max
(s 5) invalid
(u 0) C10_0
(u 1) alpha_stiff
(u 2) A_pad
(u 3) H_pad
(u 4) u_set_max
(u 5) mu_0
(u 6) beta_glaze
(u 7) tau_thermal
(u 8) k_slip
(u 9) dt
(u 10) u_close
(u 11) P_slip
-/

/-- lam_age -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((1:ℝ) / (u 7)) + ((u 8) * (u 11)))
/-- r_age -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((c0 s u) * ((1:ℝ) - (s 0))) / ((1:ℝ) + ((u 9) * (c0 s u))))
/-- a_next -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c1 s u)))
/-- C10_n -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 0) * ((1:ℝ) + ((u 1) * (c2 s u))))
/-- u_el -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 10) - ((u 4) * (c2 s u)))
/-- H_def -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((u 3) - (c4 s u))
/-- Fp_n -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((((2:ℝ) * (c3 s u)) * (u 2)) * (c4 s u)) * ((((3:ℝ) * ((u 3) ^ 2)) - (((3:ℝ) * (u 3)) * (c4 s u))) + ((c4 s u) ^ 2))) / ((u 3) * ((c5 s u) ^ 2)))
/-- next.a_age -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c1 s u)))
/-- next.C10_eff -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.F_pinch -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.F_grip_max -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((u 5) * ((1:ℝ) - ((u 6) * (c2 s u)))) * (c6 s u))
/-- next.pad_replace_due -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (sel ((1/2:ℝ) ≤ (c7 s u)) (1:ℝ) (s 1))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (19/20:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1:ℝ)) ∧ ((500000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (5000000:ℝ)) ∧ ((1/20:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (3/5:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/200:ℝ)) ∧ ((3/1000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/50:ℝ)) ∧ ((1/5000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/250:ℝ)) ∧ ((2/5:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (3/2:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/2:ℝ)) ∧ ((100:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1000000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1/20:ℝ)) ∧ ((1/10:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (500:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/2000:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1/125:ℝ)) ∧ ((0:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (40:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (0:ℝ)) ∧ (((2/5:ℝ) * (u 3)) ≤ (c5 s u)) ∧ ((((u 4) * ((s 0) + ((u 9) * (c1 s u)))) + (1/10000:ℝ)) ≤ (u 10)) ∧ (((u 9) * (c1 s u)) ≤ ((19/20:ℝ) - (s 0)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c7 s u), (c11 s u), (c8 s u), (c9 s u), (c10 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨6, 12, [
    .lit 0x3ff0000000000000 (1) 1,
    .una .rcp 13,
    .bin .mul 14 17,
    .bin .add 19 20,
    .bin .sub 18 0,
    .bin .mul 21 22,
    .bin .mul 15 21,
    .bin .add 18 24,
    .una .rcp 25,
    .bin .mul 23 26,
    .bin .mul 15 27,
    .bin .add 0 28,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 10 29,
    .bin .sub 16 31,
    .bin .sub 9 32,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 35 34 18 34,
    .bin .sub 18 36,
    .lit 0x3fee666666666666 (19) 20,
    .bin .sub 0 38,
    .ite .gt 39 34 34 37,
    .una .neg 1,
    .ite .gt 41 34 18 34,
    .bin .sub 18 42,
    .bin .sub 1 18,
    .ite .gt 44 34 34 43,
    .ite .gt 40 34 45 34,
    .lit 0x411e848000000000 (500000) 1,
    .bin .sub 47 6,
    .ite .gt 48 34 18 34,
    .bin .sub 18 49,
    .lit 0x415312d000000000 (5000000) 1,
    .bin .sub 6 51,
    .ite .gt 52 34 34 50,
    .ite .gt 46 34 53 34,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 55 7,
    .ite .gt 56 34 18 34,
    .bin .sub 18 57,
    .lit 0x3fe3333333333333 (3) 5,
    .bin .sub 7 59,
    .ite .gt 60 34 34 58,
    .ite .gt 54 34 61 34,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 63 8,
    .ite .gt 64 34 18 34,
    .bin .sub 18 65,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 8 67,
    .ite .gt 68 34 34 66,
    .ite .gt 62 34 69 34,
    .lit 0x3f689374bc6a7efa (3) 1000,
    .bin .sub 71 9,
    .ite .gt 72 34 18 34,
    .bin .sub 18 73,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 9 75,
    .ite .gt 76 34 34 74,
    .ite .gt 70 34 77 34,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 79 10,
    .ite .gt 80 34 18 34,
    .bin .sub 18 81,
    .lit 0x3f70624dd2f1a9fc (1) 250,
    .bin .sub 10 83,
    .ite .gt 84 34 34 82,
    .ite .gt 78 34 85 34,
    .lit 0x3fd999999999999a (2) 5,
    .bin .sub 87 11,
    .ite .gt 88 34 18 34,
    .bin .sub 18 89,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .sub 11 91,
    .ite .gt 92 34 34 90,
    .ite .gt 86 34 93 34,
    .bin .sub 55 12,
    .ite .gt 95 34 18 34,
    .bin .sub 18 96,
    .bin .sub 12 30,
    .ite .gt 98 34 34 97,
    .ite .gt 94 34 99 34,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 101 13,
    .ite .gt 102 34 18 34,
    .bin .sub 18 103,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 13 105,
    .ite .gt 106 34 34 104,
    .ite .gt 100 34 107 34,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 109 14,
    .ite .gt 110 34 18 34,
    .bin .sub 18 111,
    .bin .sub 14 55,
    .ite .gt 113 34 34 112,
    .ite .gt 108 34 114 34,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 116 15,
    .ite .gt 117 34 18 34,
    .bin .sub 18 118,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 15 120,
    .ite .gt 121 34 34 119,
    .ite .gt 115 34 122 34,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 124 16,
    .ite .gt 125 34 18 34,
    .bin .sub 18 126,
    .lit 0x3f80624dd2f1a9fc (1) 125,
    .bin .sub 16 128,
    .ite .gt 129 34 34 127,
    .ite .gt 123 34 130 34,
    .una .neg 17,
    .ite .gt 132 34 18 34,
    .bin .sub 18 133,
    .lit 0x4044000000000000 (40) 1,
    .bin .sub 17 135,
    .ite .gt 136 34 34 134,
    .ite .gt 131 34 137 34,
    .bin .mul 9 87,
    .bin .sub 139 33,
    .ite .gt 140 34 18 34,
    .bin .sub 18 141,
    .ite .gt 138 34 142 34,
    .bin .add 31 63,
    .bin .sub 144 16,
    .ite .gt 145 34 18 34,
    .bin .sub 18 146,
    .ite .gt 143 34 147 34,
    .bin .sub 38 0,
    .bin .sub 28 149,
    .ite .gt 150 34 18 34,
    .bin .sub 18 151,
    .ite .gt 148 34 152 34,
    .una .abs 0,
    .una .abs 1,
    .bin .add 154 155,
    .una .abs 5,
    .bin .add 156 157,
    .una .abs 6,
    .bin .add 158 159,
    .una .abs 7,
    .bin .add 160 161,
    .una .abs 8,
    .bin .add 162 163,
    .una .abs 9,
    .bin .add 164 165,
    .una .abs 10,
    .bin .add 166 167,
    .una .abs 11,
    .bin .add 168 169,
    .una .abs 12,
    .bin .add 170 171,
    .una .abs 13,
    .bin .add 172 173,
    .una .abs 14,
    .bin .add 174 175,
    .una .abs 15,
    .bin .add 176 177,
    .una .abs 16,
    .bin .add 178 179,
    .una .abs 17,
    .bin .add 180 181,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 183 182,
    .ite .gt 184 34 18 34,
    .una .neg 5,
    .ite .gt 186 34 34 185,
    .ite .gt 5 34 34 187,
    .ite .gt 188 34 153 34,
    .ite .gt 189 34 29 0,
    .bin .sub 30 29,
    .ite .gt 191 34 1 18,
    .ite .gt 189 34 192 1,
    .bin .mul 7 29,
    .bin .add 18 194,
    .bin .mul 6 195,
    .ite .gt 189 34 196 2,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 196 198,
    .bin .mul 8 199,
    .bin .mul 32 200,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 9 9,
    .bin .mul 202 203,
    .bin .mul 9 202,
    .bin .mul 32 205,
    .bin .sub 204 206,
    .bin .mul 32 32,
    .bin .add 207 208,
    .bin .mul 201 209,
    .bin .mul 33 33,
    .bin .mul 9 211,
    .una .rcp 212,
    .bin .mul 210 213,
    .ite .gt 189 34 214 3,
    .bin .mul 12 29,
    .bin .sub 18 216,
    .bin .mul 11 217,
    .bin .mul 214 218,
    .ite .gt 189 34 219 4,
    .ite .gt 189 34 34 18,
    .lit 0x3fee666666666666 (4278419646001971) 4503599627370496,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232,
    .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744,
    .lit 0x3fd999999999999a (3602879701896397) 9007199254740992,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3f80624dd2f1a9fc (1152921504606847) 144115188075855872],
  [190, 193, 197, 215, 220, 221], [⟨.ge, 0, 34⟩, ⟨.le, 0, 222⟩, ⟨.ge, 1, 34⟩, ⟨.le, 1, 18⟩, ⟨.ge, 5, 34⟩, ⟨.le, 5, 34⟩, ⟨.ge, 6, 47⟩, ⟨.le, 6, 51⟩, ⟨.ge, 7, 223⟩, ⟨.le, 7, 224⟩, ⟨.ge, 8, 225⟩, ⟨.le, 8, 226⟩, ⟨.ge, 9, 227⟩, ⟨.le, 9, 228⟩, ⟨.ge, 10, 229⟩, ⟨.le, 10, 230⟩, ⟨.ge, 11, 231⟩, ⟨.le, 11, 91⟩, ⟨.ge, 12, 223⟩, ⟨.le, 12, 30⟩, ⟨.ge, 13, 101⟩, ⟨.le, 13, 105⟩, ⟨.ge, 14, 232⟩, ⟨.le, 14, 223⟩, ⟨.ge, 15, 233⟩, ⟨.le, 15, 120⟩, ⟨.ge, 16, 234⟩, ⟨.le, 16, 235⟩, ⟨.ge, 17, 34⟩, ⟨.le, 17, 135⟩]⟩

def B0 : List Node := [.lit 0x3ff0000000000000 (1) 1, .una .rcp 13, .bin .mul 14 17, .bin .add 19 20, .bin .sub 18 0, .bin .mul 21 22, .bin .mul 15 21, .bin .add 18 24, .una .rcp 25, .bin .mul 23 26, .bin .mul 15 27, .bin .add 0 28, .lit 0x3fe0000000000000 (1) 2, .bin .mul 10 29, .bin .sub 16 31, .bin .sub 9 32, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 35 34 18 34, .bin .sub 18 36, .lit 0x3fee666666666666 (19) 20, .bin .sub 0 38, .ite .gt 39 34 34 37, .una .neg 1, .ite .gt 41 34 18 34]
def B1 : List Node := [.bin .sub 18 42, .bin .sub 1 18, .ite .gt 44 34 34 43, .ite .gt 40 34 45 34, .lit 0x411e848000000000 (500000) 1, .bin .sub 47 6, .ite .gt 48 34 18 34, .bin .sub 18 49, .lit 0x415312d000000000 (5000000) 1, .bin .sub 6 51, .ite .gt 52 34 34 50, .ite .gt 46 34 53 34, .lit 0x3fa999999999999a (1) 20, .bin .sub 55 7, .ite .gt 56 34 18 34, .bin .sub 18 57, .lit 0x3fe3333333333333 (3) 5, .bin .sub 7 59, .ite .gt 60 34 34 58, .ite .gt 54 34 61 34, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 63 8, .ite .gt 64 34 18 34, .bin .sub 18 65, .lit 0x3f747ae147ae147b (1) 200]
def B2 : List Node := [.bin .sub 8 67, .ite .gt 68 34 34 66, .ite .gt 62 34 69 34, .lit 0x3f689374bc6a7efa (3) 1000, .bin .sub 71 9, .ite .gt 72 34 18 34, .bin .sub 18 73, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 9 75, .ite .gt 76 34 34 74, .ite .gt 70 34 77 34, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 79 10, .ite .gt 80 34 18 34, .bin .sub 18 81, .lit 0x3f70624dd2f1a9fc (1) 250, .bin .sub 10 83, .ite .gt 84 34 34 82, .ite .gt 78 34 85 34, .lit 0x3fd999999999999a (2) 5, .bin .sub 87 11, .ite .gt 88 34 18 34, .bin .sub 18 89, .lit 0x3ff8000000000000 (3) 2, .bin .sub 11 91]
def B3 : List Node := [.ite .gt 92 34 34 90, .ite .gt 86 34 93 34, .bin .sub 55 12, .ite .gt 95 34 18 34, .bin .sub 18 96, .bin .sub 12 30, .ite .gt 98 34 34 97, .ite .gt 94 34 99 34, .lit 0x4059000000000000 (100) 1, .bin .sub 101 13, .ite .gt 102 34 18 34, .bin .sub 18 103, .lit 0x412e848000000000 (1000000) 1, .bin .sub 13 105, .ite .gt 106 34 34 104, .ite .gt 100 34 107 34, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 109 14, .ite .gt 110 34 18 34, .bin .sub 18 111, .bin .sub 14 55, .ite .gt 113 34 34 112, .ite .gt 108 34 114 34, .lit 0x3fb999999999999a (1) 10, .bin .sub 116 15]
def B4 : List Node := [.ite .gt 117 34 18 34, .bin .sub 18 118, .lit 0x407f400000000000 (500) 1, .bin .sub 15 120, .ite .gt 121 34 34 119, .ite .gt 115 34 122 34, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 124 16, .ite .gt 125 34 18 34, .bin .sub 18 126, .lit 0x3f80624dd2f1a9fc (1) 125, .bin .sub 16 128, .ite .gt 129 34 34 127, .ite .gt 123 34 130 34, .una .neg 17, .ite .gt 132 34 18 34, .bin .sub 18 133, .lit 0x4044000000000000 (40) 1, .bin .sub 17 135, .ite .gt 136 34 34 134, .ite .gt 131 34 137 34, .bin .mul 9 87, .bin .sub 139 33, .ite .gt 140 34 18 34, .bin .sub 18 141]
def B5 : List Node := [.ite .gt 138 34 142 34, .bin .add 31 63, .bin .sub 144 16, .ite .gt 145 34 18 34, .bin .sub 18 146, .ite .gt 143 34 147 34, .bin .sub 38 0, .bin .sub 28 149, .ite .gt 150 34 18 34, .bin .sub 18 151, .ite .gt 148 34 152 34, .una .abs 0, .una .abs 1, .bin .add 154 155, .una .abs 5, .bin .add 156 157, .una .abs 6, .bin .add 158 159, .una .abs 7, .bin .add 160 161, .una .abs 8, .bin .add 162 163, .una .abs 9, .bin .add 164 165, .una .abs 10]
def B6 : List Node := [.bin .add 166 167, .una .abs 11, .bin .add 168 169, .una .abs 12, .bin .add 170 171, .una .abs 13, .bin .add 172 173, .una .abs 14, .bin .add 174 175, .una .abs 15, .bin .add 176 177, .una .abs 16, .bin .add 178 179, .una .abs 17, .bin .add 180 181, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 183 182, .ite .gt 184 34 18 34, .una .neg 5, .ite .gt 186 34 34 185, .ite .gt 5 34 34 187, .ite .gt 188 34 153 34, .ite .gt 189 34 29 0, .bin .sub 30 29, .ite .gt 191 34 1 18]
def B7 : List Node := [.ite .gt 189 34 192 1, .bin .mul 7 29, .bin .add 18 194, .bin .mul 6 195, .ite .gt 189 34 196 2, .lit 0x4000000000000000 (2) 1, .bin .mul 196 198, .bin .mul 8 199, .bin .mul 32 200, .lit 0x4008000000000000 (3) 1, .bin .mul 9 9, .bin .mul 202 203, .bin .mul 9 202, .bin .mul 32 205, .bin .sub 204 206, .bin .mul 32 32, .bin .add 207 208, .bin .mul 201 209, .bin .mul 33 33, .bin .mul 9 211, .una .rcp 212, .bin .mul 210 213, .ite .gt 189 34 214 3, .bin .mul 12 29, .bin .sub 18 216]
def B8 : List Node := [.bin .mul 11 217, .bin .mul 214 218, .ite .gt 189 34 219 4, .ite .gt 189 34 34 18, .lit 0x3fee666666666666 (4278419646001971) 4503599627370496, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232, .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744, .lit 0x3fd999999999999a (3602879701896397) 9007199254740992, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3f80624dd2f1a9fc (1152921504606847) 144115188075855872]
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
  state : ∀ k < 6, f k = s k
  input : ∀ k < 12, f (6 + k) = u k
  rows : Rows f T0 18
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 18 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 18 ∧ Rows f T1 43 := rows_append B0 T1 18 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 43 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 43 ∧ Rows f T2 68 := rows_append B1 T2 43 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 68 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 68 ∧ Rows f T3 93 := rows_append B2 T3 68 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 93 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 93 ∧ Rows f T4 118 := rows_append B3 T4 93 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 118 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 118 ∧ Rows f T5 143 := rows_append B4 T5 118 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 143 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 143 ∧ Rows f T6 168 := rows_append B5 T6 143 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 168 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 168 ∧ Rows f T7 193 := rows_append B6 T7 168 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 193 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 193 ∧ Rows f T8 218 := rows_append B7 T8 193 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 218 := (k7 E).2
theorem S0 (E : Eqs s u f) : f 18 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 19 = (f 13)⁻¹ ∧ f 20 = f 14 * f 17 ∧ f 21 = f 19 + f 20 ∧ f 22 = f 18 - f 0 ∧ f 23 = f 21 * f 22 ∧ f 24 = f 15 * f 21 ∧ f 25 = f 18 + f 24 ∧ f 26 = (f 25)⁻¹ ∧ f 27 = f 23 * f 26 ∧ f 28 = f 15 * f 27 ∧ f 29 = f 0 + f 28 ∧ f 30 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 31 = f 10 * f 29 ∧ f 32 = f 16 - f 31 ∧ f 33 = f 9 - f 32 ∧ f 34 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 35 = -f 0 ∧ f 36 = sel (f 34 < f 35) (f 18) (f 34) ∧ f 37 = f 18 - f 36 ∧ f 38 = (((19) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 39 = f 0 - f 38 ∧ f 40 = sel (f 34 < f 39) (f 34) (f 37) ∧ f 41 = -f 1 ∧ f 42 = sel (f 34 < f 41) (f 18) (f 34) ∧ True := (k0 E).1
theorem r18 (E : Eqs s u f) : f 18 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r19 (E : Eqs s u f) : f 19 = (f 13)⁻¹ := (S0 E).2.1
theorem r20 (E : Eqs s u f) : f 20 = f 14 * f 17 := (S0 E).2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 19 + f 20 := (S0 E).2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 18 - f 0 := (S0 E).2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 21 * f 22 := (S0 E).2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 15 * f 21 := (S0 E).2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 18 + f 24 := (S0 E).2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (f 25)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 23 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 15 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 0 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 10 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 16 - f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 9 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = -f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 34 < f 35) (f 18) (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 18 - f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = (((19) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 0 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 34 < f 39) (f 34) (f 37) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = -f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 34 < f 41) (f 18) (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 43 = f 18 - f 42 ∧ f 44 = f 1 - f 18 ∧ f 45 = sel (f 34 < f 44) (f 34) (f 43) ∧ f 46 = sel (f 34 < f 40) (f 45) (f 34) ∧ f 47 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 48 = f 47 - f 6 ∧ f 49 = sel (f 34 < f 48) (f 18) (f 34) ∧ f 50 = f 18 - f 49 ∧ f 51 = (((5000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 52 = f 6 - f 51 ∧ f 53 = sel (f 34 < f 52) (f 34) (f 50) ∧ f 54 = sel (f 34 < f 46) (f 53) (f 34) ∧ f 55 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 56 = f 55 - f 7 ∧ f 57 = sel (f 34 < f 56) (f 18) (f 34) ∧ f 58 = f 18 - f 57 ∧ f 59 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 60 = f 7 - f 59 ∧ f 61 = sel (f 34 < f 60) (f 34) (f 58) ∧ f 62 = sel (f 34 < f 54) (f 61) (f 34) ∧ f 63 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 64 = f 63 - f 8 ∧ f 65 = sel (f 34 < f 64) (f 18) (f 34) ∧ f 66 = f 18 - f 65 ∧ f 67 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ True := (k1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 18 - f 42 := (S1 E).1
theorem r44 (E : Eqs s u f) : f 44 = f 1 - f 18 := (S1 E).2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 34 < f 44) (f 34) (f 43) := (S1 E).2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 34 < f 40) (f 45) (f 34) := (S1 E).2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 47 - f 6 := (S1 E).2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 34 < f 48) (f 18) (f 34) := (S1 E).2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 18 - f 49 := (S1 E).2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = (((5000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 6 - f 51 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 34 < f 52) (f 34) (f 50) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 34 < f 46) (f 53) (f 34) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 55 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 34 < f 56) (f 18) (f 34) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 18 - f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 7 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 34 < f 60) (f 34) (f 58) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 34 < f 54) (f 61) (f 34) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 63 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 34 < f 64) (f 18) (f 34) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 18 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 68 = f 8 - f 67 ∧ f 69 = sel (f 34 < f 68) (f 34) (f 66) ∧ f 70 = sel (f 34 < f 62) (f 69) (f 34) ∧ f 71 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 72 = f 71 - f 9 ∧ f 73 = sel (f 34 < f 72) (f 18) (f 34) ∧ f 74 = f 18 - f 73 ∧ f 75 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 76 = f 9 - f 75 ∧ f 77 = sel (f 34 < f 76) (f 34) (f 74) ∧ f 78 = sel (f 34 < f 70) (f 77) (f 34) ∧ f 79 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 80 = f 79 - f 10 ∧ f 81 = sel (f 34 < f 80) (f 18) (f 34) ∧ f 82 = f 18 - f 81 ∧ f 83 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) ∧ f 84 = f 10 - f 83 ∧ f 85 = sel (f 34 < f 84) (f 34) (f 82) ∧ f 86 = sel (f 34 < f 78) (f 85) (f 34) ∧ f 87 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 88 = f 87 - f 11 ∧ f 89 = sel (f 34 < f 88) (f 18) (f 34) ∧ f 90 = f 18 - f 89 ∧ f 91 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 92 = f 11 - f 91 ∧ True := (k2 E).1
theorem r68 (E : Eqs s u f) : f 68 = f 8 - f 67 := (S2 E).1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 34 < f 68) (f 34) (f 66) := (S2 E).2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 34 < f 62) (f 69) (f 34) := (S2 E).2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 71 - f 9 := (S2 E).2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 34 < f 72) (f 18) (f 34) := (S2 E).2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 18 - f 73 := (S2 E).2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 9 - f 75 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 34 < f 76) (f 34) (f 74) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 34 < f 70) (f 77) (f 34) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 79 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 34 < f 80) (f 18) (f 34) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 18 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 10 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 34 < f 84) (f 34) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 34 < f 78) (f 85) (f 34) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 34 < f 88) (f 18) (f 34) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 18 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 11 - f 91 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 93 = sel (f 34 < f 92) (f 34) (f 90) ∧ f 94 = sel (f 34 < f 86) (f 93) (f 34) ∧ f 95 = f 55 - f 12 ∧ f 96 = sel (f 34 < f 95) (f 18) (f 34) ∧ f 97 = f 18 - f 96 ∧ f 98 = f 12 - f 30 ∧ f 99 = sel (f 34 < f 98) (f 34) (f 97) ∧ f 100 = sel (f 34 < f 94) (f 99) (f 34) ∧ f 101 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 102 = f 101 - f 13 ∧ f 103 = sel (f 34 < f 102) (f 18) (f 34) ∧ f 104 = f 18 - f 103 ∧ f 105 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 106 = f 13 - f 105 ∧ f 107 = sel (f 34 < f 106) (f 34) (f 104) ∧ f 108 = sel (f 34 < f 100) (f 107) (f 34) ∧ f 109 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 110 = f 109 - f 14 ∧ f 111 = sel (f 34 < f 110) (f 18) (f 34) ∧ f 112 = f 18 - f 111 ∧ f 113 = f 14 - f 55 ∧ f 114 = sel (f 34 < f 113) (f 34) (f 112) ∧ f 115 = sel (f 34 < f 108) (f 114) (f 34) ∧ f 116 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 117 = f 116 - f 15 ∧ True := (k3 E).1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 34 < f 92) (f 34) (f 90) := (S3 E).1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 34 < f 86) (f 93) (f 34) := (S3 E).2.1
theorem r95 (E : Eqs s u f) : f 95 = f 55 - f 12 := (S3 E).2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 34 < f 95) (f 18) (f 34) := (S3 E).2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 18 - f 96 := (S3 E).2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 12 - f 30 := (S3 E).2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 34 < f 98) (f 34) (f 97) := (S3 E).2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 34 < f 94) (f 99) (f 34) := (S3 E).2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 101 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 34 < f 102) (f 18) (f 34) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 18 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 13 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 34 < f 106) (f 34) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 34 < f 100) (f 107) (f 34) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 109 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 34 < f 110) (f 18) (f 34) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 18 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 14 - f 55 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 34 < f 113) (f 34) (f 112) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 34 < f 108) (f 114) (f 34) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 116 - f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 118 = sel (f 34 < f 117) (f 18) (f 34) ∧ f 119 = f 18 - f 118 ∧ f 120 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 121 = f 15 - f 120 ∧ f 122 = sel (f 34 < f 121) (f 34) (f 119) ∧ f 123 = sel (f 34 < f 115) (f 122) (f 34) ∧ f 124 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 125 = f 124 - f 16 ∧ f 126 = sel (f 34 < f 125) (f 18) (f 34) ∧ f 127 = f 18 - f 126 ∧ f 128 = (((1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) ∧ f 129 = f 16 - f 128 ∧ f 130 = sel (f 34 < f 129) (f 34) (f 127) ∧ f 131 = sel (f 34 < f 123) (f 130) (f 34) ∧ f 132 = -f 17 ∧ f 133 = sel (f 34 < f 132) (f 18) (f 34) ∧ f 134 = f 18 - f 133 ∧ f 135 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 136 = f 17 - f 135 ∧ f 137 = sel (f 34 < f 136) (f 34) (f 134) ∧ f 138 = sel (f 34 < f 131) (f 137) (f 34) ∧ f 139 = f 9 * f 87 ∧ f 140 = f 139 - f 33 ∧ f 141 = sel (f 34 < f 140) (f 18) (f 34) ∧ f 142 = f 18 - f 141 ∧ True := (k4 E).1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 34 < f 117) (f 18) (f 34) := (S4 E).1
theorem r119 (E : Eqs s u f) : f 119 = f 18 - f 118 := (S4 E).2.1
theorem r120 (E : Eqs s u f) : f 120 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 15 - f 120 := (S4 E).2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 34 < f 121) (f 34) (f 119) := (S4 E).2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 34 < f 115) (f 122) (f 34) := (S4 E).2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 124 - f 16 := (S4 E).2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 34 < f 125) (f 18) (f 34) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 18 - f 126 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 16 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 34 < f 129) (f 34) (f 127) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 34 < f 123) (f 130) (f 34) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = -f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 34 < f 132) (f 18) (f 34) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 18 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 17 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 34 < f 136) (f 34) (f 134) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 34 < f 131) (f 137) (f 34) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 9 * f 87 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 139 - f 33 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 34 < f 140) (f 18) (f 34) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 18 - f 141 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 143 = sel (f 34 < f 138) (f 142) (f 34) ∧ f 144 = f 31 + f 63 ∧ f 145 = f 144 - f 16 ∧ f 146 = sel (f 34 < f 145) (f 18) (f 34) ∧ f 147 = f 18 - f 146 ∧ f 148 = sel (f 34 < f 143) (f 147) (f 34) ∧ f 149 = f 38 - f 0 ∧ f 150 = f 28 - f 149 ∧ f 151 = sel (f 34 < f 150) (f 18) (f 34) ∧ f 152 = f 18 - f 151 ∧ f 153 = sel (f 34 < f 148) (f 152) (f 34) ∧ f 154 = |f 0| ∧ f 155 = |f 1| ∧ f 156 = f 154 + f 155 ∧ f 157 = |f 5| ∧ f 158 = f 156 + f 157 ∧ f 159 = |f 6| ∧ f 160 = f 158 + f 159 ∧ f 161 = |f 7| ∧ f 162 = f 160 + f 161 ∧ f 163 = |f 8| ∧ f 164 = f 162 + f 163 ∧ f 165 = |f 9| ∧ f 166 = f 164 + f 165 ∧ f 167 = |f 10| ∧ True := (k5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 34 < f 138) (f 142) (f 34) := (S5 E).1
theorem r144 (E : Eqs s u f) : f 144 = f 31 + f 63 := (S5 E).2.1
theorem r145 (E : Eqs s u f) : f 145 = f 144 - f 16 := (S5 E).2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 34 < f 145) (f 18) (f 34) := (S5 E).2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 18 - f 146 := (S5 E).2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 34 < f 143) (f 147) (f 34) := (S5 E).2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 38 - f 0 := (S5 E).2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 28 - f 149 := (S5 E).2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 34 < f 150) (f 18) (f 34) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 18 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 34 < f 148) (f 152) (f 34) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = |f 0| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = |f 1| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 154 + f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = |f 5| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 156 + f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = |f 6| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 158 + f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = |f 7| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 160 + f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = |f 8| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 162 + f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = |f 9| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 164 + f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = |f 10| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 168 = f 166 + f 167 ∧ f 169 = |f 11| ∧ f 170 = f 168 + f 169 ∧ f 171 = |f 12| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 13| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 14| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 15| ∧ f 178 = f 176 + f 177 ∧ f 179 = |f 16| ∧ f 180 = f 178 + f 179 ∧ f 181 = |f 17| ∧ f 182 = f 180 + f 181 ∧ f 183 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 184 = f 183 - f 182 ∧ f 185 = sel (f 34 < f 184) (f 18) (f 34) ∧ f 186 = -f 5 ∧ f 187 = sel (f 34 < f 186) (f 34) (f 185) ∧ f 188 = sel (f 34 < f 5) (f 34) (f 187) ∧ f 189 = sel (f 34 < f 188) (f 153) (f 34) ∧ f 190 = sel (f 34 < f 189) (f 29) (f 0) ∧ f 191 = f 30 - f 29 ∧ f 192 = sel (f 34 < f 191) (f 1) (f 18) ∧ True := (k6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 166 + f 167 := (S6 E).1
theorem r169 (E : Eqs s u f) : f 169 = |f 11| := (S6 E).2.1
theorem r170 (E : Eqs s u f) : f 170 = f 168 + f 169 := (S6 E).2.2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 12| := (S6 E).2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 13| := (S6 E).2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 14| := (S6 E).2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 15| := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = |f 16| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 + f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 17| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 183 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 34 < f 184) (f 18) (f 34) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = -f 5 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 34 < f 186) (f 34) (f 185) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 34 < f 5) (f 34) (f 187) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 34 < f 188) (f 153) (f 34) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 34 < f 189) (f 29) (f 0) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 30 - f 29 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 34 < f 191) (f 1) (f 18) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 193 = sel (f 34 < f 189) (f 192) (f 1) ∧ f 194 = f 7 * f 29 ∧ f 195 = f 18 + f 194 ∧ f 196 = f 6 * f 195 ∧ f 197 = sel (f 34 < f 189) (f 196) (f 2) ∧ f 198 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 199 = f 196 * f 198 ∧ f 200 = f 8 * f 199 ∧ f 201 = f 32 * f 200 ∧ f 202 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 203 = f 9 * f 9 ∧ f 204 = f 202 * f 203 ∧ f 205 = f 9 * f 202 ∧ f 206 = f 32 * f 205 ∧ f 207 = f 204 - f 206 ∧ f 208 = f 32 * f 32 ∧ f 209 = f 207 + f 208 ∧ f 210 = f 201 * f 209 ∧ f 211 = f 33 * f 33 ∧ f 212 = f 9 * f 211 ∧ f 213 = (f 212)⁻¹ ∧ f 214 = f 210 * f 213 ∧ f 215 = sel (f 34 < f 189) (f 214) (f 3) ∧ f 216 = f 12 * f 29 ∧ f 217 = f 18 - f 216 ∧ True := (k7 E).1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 34 < f 189) (f 192) (f 1) := (S7 E).1
theorem r194 (E : Eqs s u f) : f 194 = f 7 * f 29 := (S7 E).2.1
theorem r195 (E : Eqs s u f) : f 195 = f 18 + f 194 := (S7 E).2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 6 * f 195 := (S7 E).2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 34 < f 189) (f 196) (f 2) := (S7 E).2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 196 * f 198 := (S7 E).2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 8 * f 199 := (S7 E).2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 32 * f 200 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 9 * f 9 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 * f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 9 * f 202 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 32 * f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 204 - f 206 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 32 * f 32 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 207 + f 208 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 201 * f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 33 * f 33 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 9 * f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = (f 212)⁻¹ := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 210 * f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 34 < f 189) (f 214) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 12 * f 29 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 18 - f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 218 = f 11 * f 217 ∧ f 219 = f 214 * f 218 ∧ f 220 = sel (f 34 < f 189) (f 219) (f 4) ∧ f 221 = sel (f 34 < f 189) (f 34) (f 18) ∧ f 222 = (((4278419646001971) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 223 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 224 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 225 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 226 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 227 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 228 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 229 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ f 230 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 231 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 232 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 233 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 234 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 235 = (((1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ True := a8 E
theorem r218 (E : Eqs s u f) : f 218 = f 11 * f 217 := (S8 E).1
theorem r219 (E : Eqs s u f) : f 219 = f 214 * f 218 := (S8 E).2.1
theorem r220 (E : Eqs s u f) : f 220 = sel (f 34 < f 189) (f 219) (f 4) := (S8 E).2.2.1
theorem r221 (E : Eqs s u f) : f 221 = sel (f 34 < f 189) (f 34) (f 18) := (S8 E).2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = (((4278419646001971) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S8 E).2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = (((1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 0) := E.input 0 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 1) := E.input 1 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 2) := E.input 2 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 3) := E.input 3 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 4) := E.input 4 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 5) := E.input 5 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 6) := E.input 6 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 7) := E.input 7 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 8) := E.input 8 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 9) := E.input 9 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (u 10) := E.input 10 (by decide)
theorem l17 (E : Eqs s u f) : f 17 = (u 11) := E.input 11 (by decide)
theorem n18 (E : Eqs s u f) : f 18 = (1:ℝ) := lit_of (r18 E) (by norm_num)
theorem n30 (E : Eqs s u f) : f 30 = (1/2:ℝ) := lit_of (r30 E) (by norm_num)
theorem n34 (E : Eqs s u f) : f 34 = (0:ℝ) := lit_of (r34 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (19/20:ℝ) := lit_of (r38 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (500000:ℝ) := lit_of (r47 E) (by norm_num)
theorem n51 (E : Eqs s u f) : f 51 = (5000000:ℝ) := lit_of (r51 E) (by norm_num)
theorem n55 (E : Eqs s u f) : f 55 = (1/20:ℝ) := lit_of (r55 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (3/5:ℝ) := lit_of (r59 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (1/10000:ℝ) := lit_of (r63 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (1/200:ℝ) := lit_of (r67 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (3/1000:ℝ) := lit_of (r71 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (1/50:ℝ) := lit_of (r75 E) (by norm_num)
theorem n79 (E : Eqs s u f) : f 79 = (1/5000:ℝ) := lit_of (r79 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (1/250:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (2/5:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (3/2:ℝ) := lit_of (r91 E) (by norm_num)
theorem n101 (E : Eqs s u f) : f 101 = (100:ℝ) := lit_of (r101 E) (by norm_num)
theorem n105 (E : Eqs s u f) : f 105 = (1000000:ℝ) := lit_of (r105 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (1/100000:ℝ) := lit_of (r109 E) (by norm_num)
theorem n116 (E : Eqs s u f) : f 116 = (1/10:ℝ) := lit_of (r116 E) (by norm_num)
theorem n120 (E : Eqs s u f) : f 120 = (500:ℝ) := lit_of (r120 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (1/2000:ℝ) := lit_of (r124 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (1/125:ℝ) := lit_of (r128 E) (by norm_num)
theorem n135 (E : Eqs s u f) : f 135 = (40:ℝ) := lit_of (r135 E) (by norm_num)
theorem n183 (E : Eqs s u f) : f 183 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r183 E) (by norm_num)
theorem n198 (E : Eqs s u f) : f 198 = (2:ℝ) := lit_of (r198 E) (by norm_num)
theorem n202 (E : Eqs s u f) : f 202 = (3:ℝ) := lit_of (r202 E) (by norm_num)
theorem n222 (E : Eqs s u f) : f 222 = (4278419646001971/4503599627370496:ℝ) := lit_of (r222 E) (by norm_num)
theorem n223 (E : Eqs s u f) : f 223 = (3602879701896397/72057594037927936:ℝ) := lit_of (r223 E) (by norm_num)
theorem n224 (E : Eqs s u f) : f 224 = (5404319552844595/9007199254740992:ℝ) := lit_of (r224 E) (by norm_num)
theorem n225 (E : Eqs s u f) : f 225 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r225 E) (by norm_num)
theorem n226 (E : Eqs s u f) : f 226 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r226 E) (by norm_num)
theorem n227 (E : Eqs s u f) : f 227 = (3458764513820541/1152921504606846976:ℝ) := lit_of (r227 E) (by norm_num)
theorem n228 (E : Eqs s u f) : f 228 = (5764607523034235/288230376151711744:ℝ) := lit_of (r228 E) (by norm_num)
theorem n229 (E : Eqs s u f) : f 229 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r229 E) (by norm_num)
theorem n230 (E : Eqs s u f) : f 230 = (1152921504606847/288230376151711744:ℝ) := lit_of (r230 E) (by norm_num)
theorem n231 (E : Eqs s u f) : f 231 = (3602879701896397/9007199254740992:ℝ) := lit_of (r231 E) (by norm_num)
theorem n232 (E : Eqs s u f) : f 232 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r232 E) (by norm_num)
theorem n233 (E : Eqs s u f) : f 233 = (3602879701896397/36028797018963968:ℝ) := lit_of (r233 E) (by norm_num)
theorem n234 (E : Eqs s u f) : f 234 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r234 E) (by norm_num)
theorem n235 (E : Eqs s u f) : f 235 = (1152921504606847/144115188075855872:ℝ) := lit_of (r235 E) (by norm_num)
def P36 (f : ℕ → ℝ) : Prop := (f 34 < f 35)
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_if (r36 E) (n18 E) (n34 E) Iff.rfl
def P37 (f : ℕ → ℝ) : Prop := ¬P36 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_not (r37 E) (n18 E) (b36 E)
def P40 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 39) ∧ P37 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_and_not (r40 E) Iff.rfl (n34 E) (b37 E)
def P42 (f : ℕ → ℝ) : Prop := (f 34 < f 41)
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_if (r42 E) (n18 E) (n34 E) Iff.rfl
def P43 (f : ℕ → ℝ) : Prop := ¬P42 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_not (r43 E) (n18 E) (b42 E)
def P45 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 44) ∧ P43 f
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_and_not (r45 E) Iff.rfl (n34 E) (b43 E)
def P46 (f : ℕ → ℝ) : Prop := P40 f ∧ P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_and (r46 E) ((gt_zero (n34 E) rfl).trans (says_pos (b40 E))) (b45 E) (n34 E)
def P49 (f : ℕ → ℝ) : Prop := (f 34 < f 48)
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_if (r49 E) (n18 E) (n34 E) Iff.rfl
def P50 (f : ℕ → ℝ) : Prop := ¬P49 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_not (r50 E) (n18 E) (b49 E)
def P53 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 52) ∧ P50 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_and_not (r53 E) Iff.rfl (n34 E) (b50 E)
def P54 (f : ℕ → ℝ) : Prop := P46 f ∧ P53 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_and (r54 E) ((gt_zero (n34 E) rfl).trans (says_pos (b46 E))) (b53 E) (n34 E)
def P57 (f : ℕ → ℝ) : Prop := (f 34 < f 56)
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_if (r57 E) (n18 E) (n34 E) Iff.rfl
def P58 (f : ℕ → ℝ) : Prop := ¬P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_not (r58 E) (n18 E) (b57 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 60) ∧ P58 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n34 E) (b58 E)
def P62 (f : ℕ → ℝ) : Prop := P54 f ∧ P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and (r62 E) ((gt_zero (n34 E) rfl).trans (says_pos (b54 E))) (b61 E) (n34 E)
def P65 (f : ℕ → ℝ) : Prop := (f 34 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n18 E) (n34 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n18 E) (b65 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 68) ∧ P66 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n34 E) (b66 E)
def P70 (f : ℕ → ℝ) : Prop := P62 f ∧ P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and (r70 E) ((gt_zero (n34 E) rfl).trans (says_pos (b62 E))) (b69 E) (n34 E)
def P73 (f : ℕ → ℝ) : Prop := (f 34 < f 72)
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_if (r73 E) (n18 E) (n34 E) Iff.rfl
def P74 (f : ℕ → ℝ) : Prop := ¬P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_not (r74 E) (n18 E) (b73 E)
def P77 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 76) ∧ P74 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and_not (r77 E) Iff.rfl (n34 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := P70 f ∧ P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and (r78 E) ((gt_zero (n34 E) rfl).trans (says_pos (b70 E))) (b77 E) (n34 E)
def P81 (f : ℕ → ℝ) : Prop := (f 34 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n18 E) (n34 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n18 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n34 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := P78 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n34 E) rfl).trans (says_pos (b78 E))) (b85 E) (n34 E)
def P89 (f : ℕ → ℝ) : Prop := (f 34 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n18 E) (n34 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n18 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 92) ∧ P90 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n34 E) (b90 E)
def P94 (f : ℕ → ℝ) : Prop := P86 f ∧ P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and (r94 E) ((gt_zero (n34 E) rfl).trans (says_pos (b86 E))) (b93 E) (n34 E)
def P96 (f : ℕ → ℝ) : Prop := (f 34 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n18 E) (n34 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n18 E) (b96 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 98) ∧ P97 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n34 E) (b97 E)
def P100 (f : ℕ → ℝ) : Prop := P94 f ∧ P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and (r100 E) ((gt_zero (n34 E) rfl).trans (says_pos (b94 E))) (b99 E) (n34 E)
def P103 (f : ℕ → ℝ) : Prop := (f 34 < f 102)
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_if (r103 E) (n18 E) (n34 E) Iff.rfl
def P104 (f : ℕ → ℝ) : Prop := ¬P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_not (r104 E) (n18 E) (b103 E)
def P107 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 106) ∧ P104 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and_not (r107 E) Iff.rfl (n34 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := P100 f ∧ P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and (r108 E) ((gt_zero (n34 E) rfl).trans (says_pos (b100 E))) (b107 E) (n34 E)
def P111 (f : ℕ → ℝ) : Prop := (f 34 < f 110)
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_if (r111 E) (n18 E) (n34 E) Iff.rfl
def P112 (f : ℕ → ℝ) : Prop := ¬P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_not (r112 E) (n18 E) (b111 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 113) ∧ P112 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n34 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := P108 f ∧ P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n34 E) rfl).trans (says_pos (b108 E))) (b114 E) (n34 E)
def P118 (f : ℕ → ℝ) : Prop := (f 34 < f 117)
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_if (r118 E) (n18 E) (n34 E) Iff.rfl
def P119 (f : ℕ → ℝ) : Prop := ¬P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_not (r119 E) (n18 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 121) ∧ P119 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and_not (r122 E) Iff.rfl (n34 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := P115 f ∧ P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and (r123 E) ((gt_zero (n34 E) rfl).trans (says_pos (b115 E))) (b122 E) (n34 E)
def P126 (f : ℕ → ℝ) : Prop := (f 34 < f 125)
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_if (r126 E) (n18 E) (n34 E) Iff.rfl
def P127 (f : ℕ → ℝ) : Prop := ¬P126 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_not (r127 E) (n18 E) (b126 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 129) ∧ P127 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n34 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := P123 f ∧ P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and (r131 E) ((gt_zero (n34 E) rfl).trans (says_pos (b123 E))) (b130 E) (n34 E)
def P133 (f : ℕ → ℝ) : Prop := (f 34 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n18 E) (n34 E) Iff.rfl
def P134 (f : ℕ → ℝ) : Prop := ¬P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_not (r134 E) (n18 E) (b133 E)
def P137 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 136) ∧ P134 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and_not (r137 E) Iff.rfl (n34 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := P131 f ∧ P137 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and (r138 E) ((gt_zero (n34 E) rfl).trans (says_pos (b131 E))) (b137 E) (n34 E)
def P141 (f : ℕ → ℝ) : Prop := (f 34 < f 140)
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_if (r141 E) (n18 E) (n34 E) Iff.rfl
def P142 (f : ℕ → ℝ) : Prop := ¬P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_not (r142 E) (n18 E) (b141 E)
def P143 (f : ℕ → ℝ) : Prop := P138 f ∧ P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and (r143 E) ((gt_zero (n34 E) rfl).trans (says_pos (b138 E))) (b142 E) (n34 E)
def P146 (f : ℕ → ℝ) : Prop := (f 34 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n18 E) (n34 E) Iff.rfl
def P147 (f : ℕ → ℝ) : Prop := ¬P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_not (r147 E) (n18 E) (b146 E)
def P148 (f : ℕ → ℝ) : Prop := P143 f ∧ P147 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and (r148 E) ((gt_zero (n34 E) rfl).trans (says_pos (b143 E))) (b147 E) (n34 E)
def P151 (f : ℕ → ℝ) : Prop := (f 34 < f 150)
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_if (r151 E) (n18 E) (n34 E) Iff.rfl
def P152 (f : ℕ → ℝ) : Prop := ¬P151 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_not (r152 E) (n18 E) (b151 E)
def P153 (f : ℕ → ℝ) : Prop := P148 f ∧ P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and (r153 E) ((gt_zero (n34 E) rfl).trans (says_pos (b148 E))) (b152 E) (n34 E)
def P185 (f : ℕ → ℝ) : Prop := (f 34 < f 184)
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_if (r185 E) (n18 E) (n34 E) Iff.rfl
def P187 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 186) ∧ P185 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_and_not (r187 E) Iff.rfl (n34 E) (b185 E)
def P188 (f : ℕ → ℝ) : Prop := ¬(f 34 < f 5) ∧ P187 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and_not (r188 E) Iff.rfl (n34 E) (b187 E)
def P189 (f : ℕ → ℝ) : Prop := P188 f ∧ P153 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_and (r189 E) ((gt_zero (n34 E) rfl).trans (says_pos (b188 E))) (b153 E) (n34 E)
def P221 (f : ℕ → ℝ) : Prop := ¬P189 f
theorem b221 (E : Eqs s u f) : Says (f 221) (P221 f) := says_unless (r221 E) (n34 E) (n18 E) ((gt_zero (n34 E) rfl).trans (says_pos (b189 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 34 < f 35) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff ((neg_of (r35 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 34 < f 39) ↔ ((s 0) ≤ (19/20:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r39 E) (l0 E) (n38 E))))
theorem g2 (E : Eqs s u f) : ¬(f 34 < f 41) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff ((neg_of (r41 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 34 < f 44) ↔ ((s 1) ≤ (1:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r44 E) (l1 E) (n18 E))))
theorem g4 (E : Eqs s u f) : ¬(f 34 < f 48) ↔ ((500000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r48 E) (n47 E) (l6 E))))
theorem g5 (E : Eqs s u f) : ¬(f 34 < f 52) ↔ ((u 0) ≤ (5000000:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r52 E) (l6 E) (n51 E))))
theorem g6 (E : Eqs s u f) : ¬(f 34 < f 56) ↔ ((1/20:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r56 E) (n55 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 34 < f 60) ↔ ((u 1) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r60 E) (l7 E) (n59 E))))
theorem g8 (E : Eqs s u f) : ¬(f 34 < f 64) ↔ ((1/10000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r64 E) (n63 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 34 < f 68) ↔ ((u 2) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r68 E) (l8 E) (n67 E))))
theorem g10 (E : Eqs s u f) : ¬(f 34 < f 72) ↔ ((3/1000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r72 E) (n71 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 34 < f 76) ↔ ((u 3) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r76 E) (l9 E) (n75 E))))
theorem g12 (E : Eqs s u f) : ¬(f 34 < f 80) ↔ ((1/5000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r80 E) (n79 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 34 < f 84) ↔ ((u 4) ≤ (1/250:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r84 E) (l10 E) (n83 E))))
theorem g14 (E : Eqs s u f) : ¬(f 34 < f 88) ↔ ((2/5:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 34 < f 92) ↔ ((u 5) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r92 E) (l11 E) (n91 E))))
theorem g16 (E : Eqs s u f) : ¬(f 34 < f 95) ↔ ((1/20:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r95 E) (n55 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 34 < f 98) ↔ ((u 6) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r98 E) (l12 E) (n30 E))))
theorem g18 (E : Eqs s u f) : ¬(f 34 < f 102) ↔ ((100:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r102 E) (n101 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 34 < f 106) ↔ ((u 7) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r106 E) (l13 E) (n105 E))))
theorem g20 (E : Eqs s u f) : ¬(f 34 < f 110) ↔ ((1/100000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r110 E) (n109 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 34 < f 113) ↔ ((u 8) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r113 E) (l14 E) (n55 E))))
theorem g22 (E : Eqs s u f) : ¬(f 34 < f 117) ↔ ((1/10:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r117 E) (n116 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 34 < f 121) ↔ ((u 9) ≤ (500:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r121 E) (l15 E) (n120 E))))
theorem g24 (E : Eqs s u f) : ¬(f 34 < f 125) ↔ ((1/2000:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r125 E) (n124 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 34 < f 129) ↔ ((u 10) ≤ (1/125:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r129 E) (l16 E) (n128 E))))
theorem g26 (E : Eqs s u f) : ¬(f 34 < f 132) ↔ ((0:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff ((neg_of (r132 E) (l17 E)).trans (e0 (u 11)))))
theorem g27 (E : Eqs s u f) : ¬(f 34 < f 136) ↔ ((u 11) ≤ (40:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r136 E) (l17 E) (n135 E))))
theorem g28 (E : Eqs s u f) : ¬(f 34 < f 186) ↔ ((0:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff ((neg_of (r186 E) (l5 E)).trans (e0 (s 5)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 34 < f 5) ↔ ((s 5) ≤ (0:ℝ)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff ((l5 E).trans (e1 (s 5)))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0⁻¹) + (x1 * x2)) = (((1:ℝ) / x0) + (x1 * x2)) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c0 s u) := ((add_of (r21 E) (rcp_of (r19 E) (l13 E)) (mul_of (r20 E) (l14 E) (l17 E))).trans (e2 (u 7) (u 8) (u 11)))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * ((1:ℝ) - x1)) * (((1:ℝ) + (x2 * x0))⁻¹)) = ((x0 * ((1:ℝ) - x1)) / ((1:ℝ) + (x2 * x0))) := by field_identity
theorem t27 (E : Eqs s u f) : f 27 = (c1 s u) := ((mul_of (r27 E) (mul_of (r23 E) (t21 E) (sub_of (r22 E) (n18 E) (l0 E))) (rcp_of (r26 E) (add_of (r25 E) (n18 E) (mul_of (r24 E) (l15 E) (t21 E))))).trans (e3 (c0 s u) (s 0) (u 9)))
noncomputable def p28 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c1 s u))
theorem t28 (E : Eqs s u f) : f 28 = (p28 s u) := (mul_of (r28 E) (l15 E) (t27 E))
theorem t29 (E : Eqs s u f) : f 29 = (c2 s u) := (add_of (r29 E) (l0 E) (t28 E))
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := ((u 4) * (c2 s u))
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (mul_of (r31 E) (l10 E) (t29 E))
theorem t32 (E : Eqs s u f) : f 32 = (c4 s u) := (sub_of (r32 E) (l16 E) (t31 E))
theorem t33 (E : Eqs s u f) : f 33 = (c5 s u) := (sub_of (r33 E) (l9 E) (t32 E))
theorem e4 (x0 x1 : ℝ) : ((x0 * (2/5:ℝ)) - x1) = (((2/5:ℝ) * x0) - x1) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 34 < f 140) ↔ (((2/5:ℝ) * (u 3)) ≤ (c5 s u)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff ((sub_of (r140 E) (mul_of (r139 E) (l9 E) (n87 E)) (t33 E)).trans (e4 (u 3) (c5 s u)))))
theorem g31 (E : Eqs s u f) : ¬(f 34 < f 145) ↔ ((((u 4) * ((s 0) + ((u 9) * (c1 s u)))) + (1/10000:ℝ)) ≤ (u 10)) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r145 E) (add_of (r144 E) (t31 E) (n63 E)) (l16 E))))
theorem g32 (E : Eqs s u f) : ¬(f 34 < f 150) ↔ (((u 9) * (c1 s u)) ≤ ((19/20:ℝ) - (s 0))) := ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r150 E) (t28 E) (sub_of (r149 E) (n38 E) (l0 E)))))
theorem m154 (E : Eqs s u f) (h : Valid s u) : f 154 ≤ (19/20:ℝ) := abs_le_of (r154 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m155 (E : Eqs s u f) (h : Valid s u) : f 155 ≤ (1:ℝ) := abs_le_of (r155 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m156 (E : Eqs s u f) (h : Valid s u) : f 156 ≤ (39/20:ℝ) := add_bound (r156 E) (m154 E h) (m155 E h) (by norm_num)
theorem m157 (E : Eqs s u f) (h : Valid s u) : f 157 ≤ (0:ℝ) := abs_le_of (r157 E) (l5 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m158 (E : Eqs s u f) (h : Valid s u) : f 158 ≤ (39/20:ℝ) := add_bound (r158 E) (m156 E h) (m157 E h) (by norm_num)
theorem m159 (E : Eqs s u f) (h : Valid s u) : f 159 ≤ (5000000:ℝ) := abs_le_of (r159 E) (l6 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m160 (E : Eqs s u f) (h : Valid s u) : f 160 ≤ (100000039/20:ℝ) := add_bound (r160 E) (m158 E h) (m159 E h) (by norm_num)
theorem m161 (E : Eqs s u f) (h : Valid s u) : f 161 ≤ (3/5:ℝ) := abs_le_of (r161 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m162 (E : Eqs s u f) (h : Valid s u) : f 162 ≤ (100000051/20:ℝ) := add_bound (r162 E) (m160 E h) (m161 E h) (by norm_num)
theorem m163 (E : Eqs s u f) (h : Valid s u) : f 163 ≤ (1/200:ℝ) := abs_le_of (r163 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m164 (E : Eqs s u f) (h : Valid s u) : f 164 ≤ (1000000511/200:ℝ) := add_bound (r164 E) (m162 E h) (m163 E h) (by norm_num)
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (1/50:ℝ) := abs_le_of (r165 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (200000103/40:ℝ) := add_bound (r166 E) (m164 E h) (m165 E h) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (1/250:ℝ) := abs_le_of (r167 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (5000002579/1000:ℝ) := add_bound (r168 E) (m166 E h) (m167 E h) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (3/2:ℝ) := abs_le_of (r169 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (5000004079/1000:ℝ) := add_bound (r170 E) (m168 E h) (m169 E h) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (1/2:ℝ) := abs_le_of (r171 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (5000004579/1000:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (1000000:ℝ) := abs_le_of (r173 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (6000004579/1000:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (1/20:ℝ) := abs_le_of (r175 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (6000004629/1000:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (500:ℝ) := abs_le_of (r177 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (6000504629/1000:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (1/125:ℝ) := abs_le_of (r179 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (6000504637/1000:ℝ) := add_bound (r180 E) (m178 E h) (m179 E h) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (40:ℝ) := abs_le_of (r181 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (6000544637/1000:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P189 f) : Valid s u := by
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
  have q64 := q13.1
  have q65 := q13.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q39) (And.intro ((g1 E).1 q38) (And.intro ((g2 E).1 q41) (And.intro ((g3 E).1 q40) (And.intro ((g4 E).1 q43) (And.intro ((g5 E).1 q42) (And.intro ((g6 E).1 q45) ((g7 E).1 q44)))))))) (And.intro (And.intro ((g8 E).1 q47) (And.intro ((g9 E).1 q46) (And.intro ((g10 E).1 q49) (And.intro ((g11 E).1 q48) (And.intro ((g12 E).1 q51) (And.intro ((g13 E).1 q50) (And.intro ((g14 E).1 q53) ((g15 E).1 q52)))))))) (And.intro (And.intro ((g16 E).1 q55) (And.intro ((g17 E).1 q54) (And.intro ((g18 E).1 q57) (And.intro ((g19 E).1 q56) (And.intro ((g20 E).1 q59) (And.intro ((g21 E).1 q58) (And.intro ((g22 E).1 q61) ((g23 E).1 q60)))))))) (And.intro ((g24 E).1 q63) (And.intro ((g25 E).1 q62) (And.intro ((g26 E).1 q65) ((g27 E).1 q64))))))) (And.intro ((g28 E).1 q4) (And.intro ((g29 E).1 q2) (And.intro ((g30 E).1 q11) (And.intro ((g31 E).1 q9) ((g32 E).1 q7))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P189 f := by
  have v40 : P40 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v45 : P45 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v46 : P46 f := And.intro v40 v45
  have v53 : P53 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v54 : P54 f := And.intro v46 v53
  have v61 : P61 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v62 : P62 f := And.intro v54 v61
  have v69 : P69 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v70 : P70 f := And.intro v62 v69
  have v77 : P77 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v78 : P78 f := And.intro v70 v77
  have v85 : P85 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v86 : P86 f := And.intro v78 v85
  have v93 : P93 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v94 : P94 f := And.intro v86 v93
  have v99 : P99 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v100 : P100 f := And.intro v94 v99
  have v107 : P107 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v108 : P108 f := And.intro v100 v107
  have v114 : P114 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v115 : P115 f := And.intro v108 v114
  have v122 : P122 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v123 : P123 f := And.intro v115 v122
  have v130 : P130 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v131 : P131 f := And.intro v123 v130
  have v137 : P137 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v138 : P138 f := And.intro v131 v137
  have v143 : P143 f := And.intro v138 ((g30 E).2 h.2.2.2.1)
  have v148 : P148 f := And.intro v143 ((g31 E).2 h.2.2.2.2.1)
  have v153 : P153 f := And.intro v148 ((g32 E).2 h.2.2.2.2.2)
  have v187 : P187 f := And.intro ((g28 E).2 h.2.1) ((gt_zero (n34 E) rfl).2 (fits (r184 E) (n183 E) (m182 E h) (by norm_num)))
  have v188 : P188 f := And.intro ((g29 E).2 h.2.2.1) v187
  have v189 : P189 f := And.intro v188 v153
  exact v189
theorem valid (E : Eqs s u f) : f 34 < f 189 ↔ Valid s u :=
  ((gt_zero (n34 E) rfl).trans (says_pos (b189 E))).trans ⟨back E, forth E⟩
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 190 = (c7 s u) := (pick_yes (r190 E) (valid E) h).trans (t29 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 190 = (s 0) := (pick_no (r190 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 5 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t192 (E : Eqs s u f) : f 192 = (c11 s u) := (unless_of (r192 E) ((not_congr (gt_zero (n34 E) rfl)).trans (le_iff (sub_of (r191 E) (n30 E) (t29 E)))) (l1 E) (n18 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 193 = (c11 s u) := (pick_yes (r193 E) (valid E) h).trans (t192 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 193 = (s 1) := (pick_no (r193 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 5 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t196 (E : Eqs s u f) : f 196 = (c3 s u) := (mul_of (r196 E) (l6 E) (add_of (r195 E) (n18 E) (mul_of (r194 E) (l7 E) (t29 E))))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 197 = (c8 s u) := (pick_yes (r197 E) (valid E) h).trans (t196 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 197 = (s 2) := (pick_no (r197 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 5 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : (((x0 * (x1 * (x2 * (2:ℝ)))) * ((((3:ℝ) * (x3 * x3)) - (x0 * (x3 * (3:ℝ)))) + (x0 * x0))) * ((x3 * (x4 * x4))⁻¹)) = ((((((2:ℝ) * x2) * x1) * x0) * ((((3:ℝ) * (x3 ^ 2)) - (((3:ℝ) * x3) * x0)) + (x0 ^ 2))) / (x3 * (x4 ^ 2))) := by field_identity
theorem t214 (E : Eqs s u f) : f 214 = (c6 s u) := ((mul_of (r214 E) (mul_of (r210 E) (mul_of (r201 E) (t32 E) (mul_of (r200 E) (l8 E) (mul_of (r199 E) (t196 E) (n198 E)))) (add_of (r209 E) (sub_of (r207 E) (mul_of (r204 E) (n202 E) (mul_of (r203 E) (l9 E) (l9 E))) (mul_of (r206 E) (t32 E) (mul_of (r205 E) (l9 E) (n202 E)))) (mul_of (r208 E) (t32 E) (t32 E)))) (rcp_of (r213 E) (mul_of (r212 E) (l9 E) (mul_of (r211 E) (t33 E) (t33 E))))).trans (e5 (c4 s u) (u 2) (c3 s u) (u 3) (c5 s u)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 215 = (c9 s u) := (pick_yes (r215 E) (valid E) h).trans (t214 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 215 = (s 3) := (pick_no (r215 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 5 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e6 (x0 x1 x2 x3 : ℝ) : (x0 * (x1 * ((1:ℝ) - (x2 * x3)))) = ((x1 * ((1:ℝ) - (x2 * x3))) * x0) := by field_identity
theorem t219 (E : Eqs s u f) : f 219 = (c10 s u) := ((mul_of (r219 E) (t214 E) (mul_of (r218 E) (l11 E) (sub_of (r217 E) (n18 E) (mul_of (r216 E) (l12 E) (t29 E))))).trans (e6 (c6 s u) (u 5) (u 6) (c2 s u)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 220 = (c10 s u) := (pick_yes (r220 E) (valid E) h).trans (t219 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 220 = (s 4) := (pick_no (r220 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 5 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 221 = (0:ℝ) := (pick_yes (r221 E) (valid E) h).trans (n34 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 221 = (1:ℝ) := (pick_no (r221 E) (valid E) h).trans (n18 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 5 then 1 else s 5 := (w5 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 110421201658801034743328492358213907501312289571798748834189830570377216 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1632340304302626522977243076762156600278382623177248390466988933120 k = true → prog.defR s u k := closed_sound (C := 1632340304302626522977243076762156600278382623177248390466988933120) (K := []) (N := [13, 25, 212]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) h.1.2.2.1.2.2.1))) (And.intro (ne_of (add_of (r25 (eqs s u)) (n18 (eqs s u)) (mul_of (r24 (eqs s u)) (l15 (eqs s u)) (t21 (eqs s u)))) (LT.lt.ne' (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (div_pos (by norm_num : (0:ℝ) < (1:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) h.1.2.2.1.2.2.1)) (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1)) (le_trans (le_refl (0:ℝ)) h.1.2.2.2.2.2.1)))))))) (And.intro (ne_of (mul_of (r212 (eqs s u)) (l9 (eqs s u)) (mul_of (r211 (eqs s u)) (t33 (eqs s u)) (t33 (eqs s u)))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/1000:ℝ)) h.1.2.1.2.2.1) (mul_pos (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < (2/5:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/1000:ℝ)) h.1.2.1.2.2.1)) h.2.2.2.1) (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < (2/5:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/1000:ℝ)) h.1.2.1.2.2.1)) h.2.2.2.1))))) trivial))) trivial
theorem d143 (s u : ℕ → ℝ) : prog.defR s u 143 := (defR_ite (k := 125) (c := .gt) (a := 138) (b := 34) (x := 142) (y := 34) wf (by decide +kernel) (by decide +kernel) (dU s u 138 (by decide +kernel) (by decide +kernel)) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 10453474311811229752337372850976487104053248) (K := []) (N := [13, 25]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r25 (eqs s u)) (n18 (eqs s u)) (mul_of (r24 (eqs s u)) (l15 (eqs s u)) (t21 (eqs s u)))) (LT.lt.ne' (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).1.1.2.2)) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (div_pos (by norm_num : (0:ℝ) < (1:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).1.1.1.1.2.2))) (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).1.1.1.2.2))) (le_trans (le_refl (0:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b138 (eqs s u)))).1 t0).2.2))))))))) trivial)) trivial 142 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 34 (by decide +kernel) (by decide +kernel))))
theorem d148 (s u : ℕ → ℝ) : prog.defR s u 148 := (defR_ite (k := 130) (c := .gt) (a := 143) (b := 34) (x := 147) (y := 34) wf (by decide +kernel) (by decide +kernel) (d143 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 334511177977959347123035783313097479845314560) (K := []) (N := [13, 25]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b143 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r25 (eqs s u)) (n18 (eqs s u)) (mul_of (r24 (eqs s u)) (l15 (eqs s u)) (t21 (eqs s u)))) (LT.lt.ne' (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b143 (eqs s u)))).1 t0).1.1.1.2.2)) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (div_pos (by norm_num : (0:ℝ) < (1:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b143 (eqs s u)))).1 t0).1.1.1.1.1.2.2))) (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b143 (eqs s u)))).1 t0).1.1.1.1.2.2))) (le_trans (le_refl (0:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b143 (eqs s u)))).1 t0).1.2.2))))))))) trivial)) trivial 147 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 34 (by decide +kernel) (by decide +kernel))))
theorem d153 (s u : ℕ → ℝ) : prog.defR s u 153 := (defR_ite (k := 135) (c := .gt) (a := 148) (b := 34) (x := 152) (y := 34) wf (by decide +kernel) (by decide +kernel) (d148 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 10704357695294699107937144770871213815464984576) (K := []) (N := [13, 25]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r25 (eqs s u)) (n18 (eqs s u)) (mul_of (r24 (eqs s u)) (l15 (eqs s u)) (t21 (eqs s u)))) (LT.lt.ne' (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.2.2)) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (div_pos (by norm_num : (0:ℝ) < (1:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.2.2))) (le_trans (le_refl (0:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n34 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.2.2))))))))) trivial)) trivial 152 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 34 (by decide +kernel) (by decide +kernel))))
theorem d189 (s u : ℕ → ℝ) : prog.defR s u 189 := (defR_ite (k := 171) (c := .gt) (a := 188) (b := 34) (x := 153) (y := 34) wf (by decide +kernel) (by decide +kernel) (dU s u 188 (by decide +kernel) (by decide +kernel)) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t0 => (d153 s u)) (fun t0 => (dU s u 34 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 29 := dV h 29 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 172) (c := .gt) (a := 189) (b := 34) (x := 29) (y := 0) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 192 := dV h 192 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 175) (c := .gt) (a := 189) (b := 34) (x := 192) (y := 1) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 196 := dV h 196 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 179) (c := .gt) (a := 189) (b := 34) (x := 196) (y := 2) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 214 := dV h 214 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 197) (c := .gt) (a := 189) (b := 34) (x := 214) (y := 3) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 219 := dV h 219 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 202) (c := .gt) (a := 189) (b := 34) (x := 219) (y := 4) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 34 := dV h 34 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 203) (c := .gt) (a := 189) (b := 34) (x := 34) (y := 18) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 34 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 18 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 6 12 5 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 5 then 1 else s j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 6 12 5 Valid next := judged

#print axioms verdict
