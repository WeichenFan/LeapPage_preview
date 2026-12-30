import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract spalled_bearing_defect_drag, SHA-256 7ed7366bfbf69b5d980f91ae21a414a00e36312b7f7bc4345f1688f83de83a65. `s j` are the states, `u k` the inputs:
(s 0) phi_cage
(s 1) omega_shaft
(s 2) spall_impact
(s 3) M_drag_lim
(s 4) M_fric
(s 5) P_diss
(s 6) invalid
(u 0) I_rotor
(u 1) F_radial
(u 2) D_ball
(u 3) D_pitch
(u 4) h_spall
(u 5) w_spall
(u 6) f_1
(u 7) c_lub
(u 8) c_stick
(u 9) dt
(u 10) tau_motor
-/

/-- D_sp -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 5) ^ 2) + ((s 0) ^ 2))
/-- S_sp -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((((u 5) ^ 2) * (abs (s 0))) / ((c0 s u) ^ 2))
/-- M_lim -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((((u 6) * (u 1)) * (u 3)) + (((((1/2:ℝ) * ((1:ℝ) - ((u 2) / (u 3)))) * (u 1)) * (u 4)) * (c1 s u)))
/-- R_imp -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + ((u 9) * (u 10)))
/-- M_st -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 8) * (c3 s u)) / ((u 0) + ((u 9) * ((u 7) + (u 8)))))
/-- Mf_val -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (min (c2 s u) (max (-(c2 s u)) (c4 s u)))
/-- r_om -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((u 10) - (c5 s u)) - ((u 7) * (s 1))) / ((u 0) + ((u 9) * (u 7))))
/-- om_next -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c6 s u)))
/-- r_phi -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (((1/2:ℝ) * (c7 s u)) * ((1:ℝ) - ((u 2) / (u 3))))
/-- next.phi_cage -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c8 s u)))
/-- next.omega_shaft -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c6 s u)))
/-- next.M_drag_lim -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.M_fric -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.P_diss -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (((c5 s u) * (c7 s u)) + ((u 7) * ((c7 s u) ^ 2)))
/-- next.spall_impact -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (sel ((3/20:ℝ) ≤ (c11 s u)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-3/5:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/5:ℝ)) ∧ ((-40:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (40:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((5:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (2000:ℝ)) ∧ ((3/1000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/40:ℝ)) ∧ ((3/200:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (3/25:ℝ)) ∧ ((0:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/2000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/50:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/5:ℝ)) ∧ ((1/2000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/100:ℝ)) ∧ ((1/5000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/5:ℝ)) ∧ ((1/2:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (500:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/50:ℝ)) ∧ ((-15:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (15:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ ((u 2) ≤ ((3/5:ℝ) * (u 3))) ∧ ((0:ℝ) ≤ ((s 1) * (c7 s u))) ∧ ((((((2:ℝ) * ((u 9) ^ 2)) * (u 1)) * (u 4)) * (u 3)) ≤ (((u 0) * (u 2)) * (u 5))) ∧ (((-3/5:ℝ) - (s 0)) ≤ ((u 9) * (c8 s u))) ∧ (((u 9) * (c8 s u)) ≤ ((3/5:ℝ) - (s 0))) ∧ (((-40:ℝ) - (s 1)) ≤ ((u 9) * (c6 s u)))
def Requires1 (s u : ℕ → ℝ) : Prop := (((u 9) * (c6 s u)) ≤ ((40:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c9 s u), (c10 s u), (c14 s u), (c11 s u), (c12 s u), (c13 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 11, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 8 13,
    .bin .mul 10 19,
    .lit 0x3ff0000000000000 (1) 1,
    .una .rcp 10,
    .bin .mul 9 22,
    .bin .sub 21 23,
    .bin .mul 18 24,
    .bin .mul 8 25,
    .bin .mul 11 26,
    .bin .mul 12 12,
    .una .abs 0,
    .bin .mul 28 29,
    .bin .mul 0 0,
    .bin .add 28 31,
    .bin .mul 32 32,
    .una .rcp 33,
    .bin .mul 30 34,
    .bin .mul 27 35,
    .bin .add 20 36,
    .una .neg 37,
    .bin .mul 1 7,
    .bin .mul 16 17,
    .bin .add 39 40,
    .bin .mul 15 41,
    .bin .add 14 15,
    .bin .mul 16 43,
    .bin .add 7 44,
    .una .rcp 45,
    .bin .mul 42 46,
    .bin .sub 38 47,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 48 49 38 47,
    .bin .sub 37 50,
    .ite .gt 51 49 50 37,
    .bin .sub 17 52,
    .bin .mul 1 14,
    .bin .sub 53 54,
    .bin .mul 14 16,
    .bin .add 7 56,
    .una .rcp 57,
    .bin .mul 55 58,
    .bin .mul 16 59,
    .bin .add 1 60,
    .bin .mul 18 61,
    .bin .mul 24 62,
    .bin .mul 16 63,
    .bin .add 0 64,
    .lit 0x3fe3333333333333 (3) 5,
    .lit 0xbfe3333333333333 (-3) 5,
    .bin .sub 67 0,
    .ite .gt 68 49 21 49,
    .bin .sub 21 69,
    .bin .sub 0 66,
    .ite .gt 71 49 49 70,
    .lit 0x4044000000000000 (40) 1,
    .lit 0xc044000000000000 (-40) 1,
    .bin .sub 74 1,
    .ite .gt 75 49 21 49,
    .bin .sub 21 76,
    .bin .sub 1 73,
    .ite .gt 78 49 49 77,
    .ite .gt 72 49 79 49,
    .una .neg 2,
    .ite .gt 81 49 21 49,
    .bin .sub 21 82,
    .bin .sub 2 21,
    .ite .gt 84 49 49 83,
    .ite .gt 80 49 85 49,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 87 7,
    .ite .gt 88 49 21 49,
    .bin .sub 21 89,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 7 91,
    .ite .gt 92 49 49 90,
    .ite .gt 86 49 93 49,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 95 8,
    .ite .gt 96 49 21 49,
    .bin .sub 21 97,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 8 99,
    .ite .gt 100 49 49 98,
    .ite .gt 94 49 101 49,
    .lit 0x3f689374bc6a7efa (3) 1000,
    .bin .sub 103 9,
    .ite .gt 104 49 21 49,
    .bin .sub 21 105,
    .lit 0x3f9999999999999a (1) 40,
    .bin .sub 9 107,
    .ite .gt 108 49 49 106,
    .ite .gt 102 49 109 49,
    .lit 0x3f8eb851eb851eb8 (3) 200,
    .bin .sub 111 10,
    .ite .gt 112 49 21 49,
    .bin .sub 21 113,
    .lit 0x3fbeb851eb851eb8 (3) 25,
    .bin .sub 10 115,
    .ite .gt 116 49 49 114,
    .ite .gt 110 49 117 49,
    .una .neg 11,
    .ite .gt 119 49 21 49,
    .bin .sub 21 120,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 11 122,
    .ite .gt 123 49 49 121,
    .ite .gt 118 49 124 49,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 126 12,
    .ite .gt 127 49 21 49,
    .bin .sub 21 128,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 12 130,
    .ite .gt 131 49 49 129,
    .ite .gt 125 49 132 49,
    .bin .sub 122 13,
    .ite .gt 134 49 21 49,
    .bin .sub 21 135,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 13 137,
    .ite .gt 138 49 49 136,
    .ite .gt 133 49 139 49,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 141 14,
    .ite .gt 142 49 21 49,
    .bin .sub 21 143,
    .bin .sub 14 130,
    .ite .gt 145 49 49 144,
    .ite .gt 140 49 146 49,
    .bin .sub 18 15,
    .ite .gt 148 49 21 49,
    .bin .sub 21 149,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 15 151,
    .ite .gt 152 49 49 150,
    .ite .gt 147 49 153 49,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 155 16,
    .ite .gt 156 49 21 49,
    .bin .sub 21 157,
    .bin .sub 16 126,
    .ite .gt 159 49 49 158,
    .ite .gt 154 49 160 49,
    .lit 0x402e000000000000 (15) 1,
    .lit 0xc02e000000000000 (-15) 1,
    .bin .sub 163 17,
    .ite .gt 164 49 21 49,
    .bin .sub 21 165,
    .bin .sub 17 162,
    .ite .gt 167 49 49 166,
    .ite .gt 161 49 168 49,
    .bin .mul 10 66,
    .bin .sub 9 170,
    .ite .gt 171 49 49 169,
    .bin .mul 1 61,
    .una .neg 173,
    .ite .gt 174 49 21 49,
    .bin .sub 21 175,
    .ite .gt 172 49 176 49,
    .bin .mul 16 16,
    .bin .mul 91 178,
    .bin .mul 8 179,
    .bin .mul 11 180,
    .bin .mul 10 181,
    .bin .mul 7 9,
    .bin .mul 12 183,
    .bin .sub 182 184,
    .ite .gt 185 49 49 177,
    .bin .sub 68 64,
    .ite .gt 187 49 21 49,
    .bin .sub 21 188,
    .ite .gt 186 49 189 49,
    .bin .sub 66 0,
    .bin .sub 64 191,
    .ite .gt 192 49 21 49,
    .bin .sub 21 193,
    .ite .gt 190 49 194 49,
    .bin .sub 75 60,
    .ite .gt 196 49 21 49,
    .bin .sub 21 197,
    .ite .gt 195 49 198 49,
    .bin .sub 73 1,
    .bin .sub 60 200,
    .ite .gt 201 49 21 49,
    .bin .sub 21 202,
    .ite .gt 199 49 203 49,
    .una .abs 1,
    .bin .add 29 205,
    .una .abs 2,
    .bin .add 206 207,
    .una .abs 6,
    .bin .add 208 209,
    .una .abs 7,
    .bin .add 210 211,
    .una .abs 8,
    .bin .add 212 213,
    .una .abs 9,
    .bin .add 214 215,
    .una .abs 10,
    .bin .add 216 217,
    .una .abs 11,
    .bin .add 218 219,
    .una .abs 12,
    .bin .add 220 221,
    .una .abs 13,
    .bin .add 222 223,
    .una .abs 14,
    .bin .add 224 225,
    .una .abs 15,
    .bin .add 226 227,
    .una .abs 16,
    .bin .add 228 229,
    .una .abs 17,
    .bin .add 230 231,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 233 232,
    .ite .gt 234 49 21 49,
    .una .neg 6,
    .ite .gt 236 49 49 235,
    .ite .gt 6 49 49 237,
    .ite .gt 238 49 204 49,
    .ite .gt 239 49 65 0,
    .ite .gt 239 49 61 1,
    .lit 0x3fc3333333333333 (3) 20,
    .bin .sub 242 37,
    .ite .gt 243 49 2 21,
    .ite .gt 239 49 244 2,
    .ite .gt 239 49 37 3,
    .ite .gt 239 49 52 4,
    .bin .mul 52 61,
    .bin .mul 61 61,
    .bin .mul 14 249,
    .bin .add 248 250,
    .ite .gt 239 49 251 5,
    .ite .gt 239 49 49 21,
    .lit 0xbfe3333333333333 (-5404319552844595) 9007199254740992,
    .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976,
    .lit 0x3f9999999999999a (3602879701896397) 144115188075855872,
    .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936,
    .lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [240, 241, 245, 246, 247, 252, 253], [⟨.ge, 0, 254⟩, ⟨.le, 0, 255⟩, ⟨.ge, 1, 74⟩, ⟨.le, 1, 73⟩, ⟨.ge, 2, 49⟩, ⟨.le, 2, 21⟩, ⟨.ge, 6, 49⟩, ⟨.le, 6, 49⟩, ⟨.ge, 7, 256⟩, ⟨.le, 7, 91⟩, ⟨.ge, 8, 95⟩, ⟨.le, 8, 99⟩, ⟨.ge, 9, 257⟩, ⟨.le, 9, 258⟩, ⟨.ge, 10, 259⟩, ⟨.le, 10, 260⟩, ⟨.ge, 11, 49⟩, ⟨.le, 11, 261⟩, ⟨.ge, 12, 262⟩, ⟨.le, 12, 263⟩, ⟨.ge, 13, 261⟩, ⟨.le, 13, 264⟩, ⟨.ge, 14, 265⟩, ⟨.le, 14, 263⟩, ⟨.ge, 15, 18⟩, ⟨.le, 15, 151⟩, ⟨.ge, 16, 266⟩, ⟨.le, 16, 262⟩, ⟨.ge, 17, 163⟩, ⟨.le, 17, 162⟩]⟩

def B0 : List Node := [.lit 0x3fe0000000000000 (1) 2, .bin .mul 8 13, .bin .mul 10 19, .lit 0x3ff0000000000000 (1) 1, .una .rcp 10, .bin .mul 9 22, .bin .sub 21 23, .bin .mul 18 24, .bin .mul 8 25, .bin .mul 11 26, .bin .mul 12 12, .una .abs 0, .bin .mul 28 29, .bin .mul 0 0, .bin .add 28 31, .bin .mul 32 32, .una .rcp 33, .bin .mul 30 34, .bin .mul 27 35, .bin .add 20 36, .una .neg 37, .bin .mul 1 7, .bin .mul 16 17, .bin .add 39 40, .bin .mul 15 41]
def B1 : List Node := [.bin .add 14 15, .bin .mul 16 43, .bin .add 7 44, .una .rcp 45, .bin .mul 42 46, .bin .sub 38 47, .lit 0x0000000000000000 (0) 1, .ite .gt 48 49 38 47, .bin .sub 37 50, .ite .gt 51 49 50 37, .bin .sub 17 52, .bin .mul 1 14, .bin .sub 53 54, .bin .mul 14 16, .bin .add 7 56, .una .rcp 57, .bin .mul 55 58, .bin .mul 16 59, .bin .add 1 60, .bin .mul 18 61, .bin .mul 24 62, .bin .mul 16 63, .bin .add 0 64, .lit 0x3fe3333333333333 (3) 5, .lit 0xbfe3333333333333 (-3) 5]
def B2 : List Node := [.bin .sub 67 0, .ite .gt 68 49 21 49, .bin .sub 21 69, .bin .sub 0 66, .ite .gt 71 49 49 70, .lit 0x4044000000000000 (40) 1, .lit 0xc044000000000000 (-40) 1, .bin .sub 74 1, .ite .gt 75 49 21 49, .bin .sub 21 76, .bin .sub 1 73, .ite .gt 78 49 49 77, .ite .gt 72 49 79 49, .una .neg 2, .ite .gt 81 49 21 49, .bin .sub 21 82, .bin .sub 2 21, .ite .gt 84 49 49 83, .ite .gt 80 49 85 49, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 87 7, .ite .gt 88 49 21 49, .bin .sub 21 89, .lit 0x4000000000000000 (2) 1, .bin .sub 7 91]
def B3 : List Node := [.ite .gt 92 49 49 90, .ite .gt 86 49 93 49, .lit 0x4014000000000000 (5) 1, .bin .sub 95 8, .ite .gt 96 49 21 49, .bin .sub 21 97, .lit 0x409f400000000000 (2000) 1, .bin .sub 8 99, .ite .gt 100 49 49 98, .ite .gt 94 49 101 49, .lit 0x3f689374bc6a7efa (3) 1000, .bin .sub 103 9, .ite .gt 104 49 21 49, .bin .sub 21 105, .lit 0x3f9999999999999a (1) 40, .bin .sub 9 107, .ite .gt 108 49 49 106, .ite .gt 102 49 109 49, .lit 0x3f8eb851eb851eb8 (3) 200, .bin .sub 111 10, .ite .gt 112 49 21 49, .bin .sub 21 113, .lit 0x3fbeb851eb851eb8 (3) 25, .bin .sub 10 115, .ite .gt 116 49 49 114]
def B4 : List Node := [.ite .gt 110 49 117 49, .una .neg 11, .ite .gt 119 49 21 49, .bin .sub 21 120, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 11 122, .ite .gt 123 49 49 121, .ite .gt 118 49 124 49, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 126 12, .ite .gt 127 49 21 49, .bin .sub 21 128, .lit 0x3fc999999999999a (1) 5, .bin .sub 12 130, .ite .gt 131 49 49 129, .ite .gt 125 49 132 49, .bin .sub 122 13, .ite .gt 134 49 21 49, .bin .sub 21 135, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 13 137, .ite .gt 138 49 49 136, .ite .gt 133 49 139 49, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 141 14]
def B5 : List Node := [.ite .gt 142 49 21 49, .bin .sub 21 143, .bin .sub 14 130, .ite .gt 145 49 49 144, .ite .gt 140 49 146 49, .bin .sub 18 15, .ite .gt 148 49 21 49, .bin .sub 21 149, .lit 0x407f400000000000 (500) 1, .bin .sub 15 151, .ite .gt 152 49 49 150, .ite .gt 147 49 153 49, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 155 16, .ite .gt 156 49 21 49, .bin .sub 21 157, .bin .sub 16 126, .ite .gt 159 49 49 158, .ite .gt 154 49 160 49, .lit 0x402e000000000000 (15) 1, .lit 0xc02e000000000000 (-15) 1, .bin .sub 163 17, .ite .gt 164 49 21 49, .bin .sub 21 165, .bin .sub 17 162]
def B6 : List Node := [.ite .gt 167 49 49 166, .ite .gt 161 49 168 49, .bin .mul 10 66, .bin .sub 9 170, .ite .gt 171 49 49 169, .bin .mul 1 61, .una .neg 173, .ite .gt 174 49 21 49, .bin .sub 21 175, .ite .gt 172 49 176 49, .bin .mul 16 16, .bin .mul 91 178, .bin .mul 8 179, .bin .mul 11 180, .bin .mul 10 181, .bin .mul 7 9, .bin .mul 12 183, .bin .sub 182 184, .ite .gt 185 49 49 177, .bin .sub 68 64, .ite .gt 187 49 21 49, .bin .sub 21 188, .ite .gt 186 49 189 49, .bin .sub 66 0, .bin .sub 64 191]
def B7 : List Node := [.ite .gt 192 49 21 49, .bin .sub 21 193, .ite .gt 190 49 194 49, .bin .sub 75 60, .ite .gt 196 49 21 49, .bin .sub 21 197, .ite .gt 195 49 198 49, .bin .sub 73 1, .bin .sub 60 200, .ite .gt 201 49 21 49, .bin .sub 21 202, .ite .gt 199 49 203 49, .una .abs 1, .bin .add 29 205, .una .abs 2, .bin .add 206 207, .una .abs 6, .bin .add 208 209, .una .abs 7, .bin .add 210 211, .una .abs 8, .bin .add 212 213, .una .abs 9, .bin .add 214 215, .una .abs 10]
def B8 : List Node := [.bin .add 216 217, .una .abs 11, .bin .add 218 219, .una .abs 12, .bin .add 220 221, .una .abs 13, .bin .add 222 223, .una .abs 14, .bin .add 224 225, .una .abs 15, .bin .add 226 227, .una .abs 16, .bin .add 228 229, .una .abs 17, .bin .add 230 231, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 233 232, .ite .gt 234 49 21 49, .una .neg 6, .ite .gt 236 49 49 235, .ite .gt 6 49 49 237, .ite .gt 238 49 204 49, .ite .gt 239 49 65 0, .ite .gt 239 49 61 1, .lit 0x3fc3333333333333 (3) 20]
def B9 : List Node := [.bin .sub 242 37, .ite .gt 243 49 2 21, .ite .gt 239 49 244 2, .ite .gt 239 49 37 3, .ite .gt 239 49 52 4, .bin .mul 52 61, .bin .mul 61 61, .bin .mul 14 249, .bin .add 248 250, .ite .gt 239 49 251 5, .ite .gt 239 49 49 21, .lit 0xbfe3333333333333 (-5404319552844595) 9007199254740992, .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976, .lit 0x3f9999999999999a (3602879701896397) 144115188075855872, .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936, .lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
  input : ∀ k < 11, f (7 + k) = u k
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
theorem k8 (E : Eqs s u f) : Rows f B8 218 ∧ Rows f T9 243 := rows_append B8 T9 218 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 243 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 18 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 19 = f 8 * f 13 ∧ f 20 = f 10 * f 19 ∧ f 21 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 22 = (f 10)⁻¹ ∧ f 23 = f 9 * f 22 ∧ f 24 = f 21 - f 23 ∧ f 25 = f 18 * f 24 ∧ f 26 = f 8 * f 25 ∧ f 27 = f 11 * f 26 ∧ f 28 = f 12 * f 12 ∧ f 29 = |f 0| ∧ f 30 = f 28 * f 29 ∧ f 31 = f 0 * f 0 ∧ f 32 = f 28 + f 31 ∧ f 33 = f 32 * f 32 ∧ f 34 = (f 33)⁻¹ ∧ f 35 = f 30 * f 34 ∧ f 36 = f 27 * f 35 ∧ f 37 = f 20 + f 36 ∧ f 38 = -f 37 ∧ f 39 = f 1 * f 7 ∧ f 40 = f 16 * f 17 ∧ f 41 = f 39 + f 40 ∧ f 42 = f 15 * f 41 ∧ True := (k0 E).1
theorem r18 (E : Eqs s u f) : f 18 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).1
theorem r19 (E : Eqs s u f) : f 19 = f 8 * f 13 := (S0 E).2.1
theorem r20 (E : Eqs s u f) : f 20 = f 10 * f 19 := (S0 E).2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (f 10)⁻¹ := (S0 E).2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 9 * f 22 := (S0 E).2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 21 - f 23 := (S0 E).2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 18 * f 24 := (S0 E).2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 8 * f 25 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 11 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 12 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = |f 0| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 28 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 0 * f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 28 + f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 32 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 33)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 30 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 27 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 20 + f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = -f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 1 * f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 16 * f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 39 + f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 15 * f 41 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 43 = f 14 + f 15 ∧ f 44 = f 16 * f 43 ∧ f 45 = f 7 + f 44 ∧ f 46 = (f 45)⁻¹ ∧ f 47 = f 42 * f 46 ∧ f 48 = f 38 - f 47 ∧ f 49 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = sel (f 49 < f 48) (f 38) (f 47) ∧ f 51 = f 37 - f 50 ∧ f 52 = sel (f 49 < f 51) (f 50) (f 37) ∧ f 53 = f 17 - f 52 ∧ f 54 = f 1 * f 14 ∧ f 55 = f 53 - f 54 ∧ f 56 = f 14 * f 16 ∧ f 57 = f 7 + f 56 ∧ f 58 = (f 57)⁻¹ ∧ f 59 = f 55 * f 58 ∧ f 60 = f 16 * f 59 ∧ f 61 = f 1 + f 60 ∧ f 62 = f 18 * f 61 ∧ f 63 = f 24 * f 62 ∧ f 64 = f 16 * f 63 ∧ f 65 = f 0 + f 64 ∧ f 66 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 67 = (((-3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ True := (k1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 14 + f 15 := (S1 E).1
theorem r44 (E : Eqs s u f) : f 44 = f 16 * f 43 := (S1 E).2.1
theorem r45 (E : Eqs s u f) : f 45 = f 7 + f 44 := (S1 E).2.2.1
theorem r46 (E : Eqs s u f) : f 46 = (f 45)⁻¹ := (S1 E).2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 42 * f 46 := (S1 E).2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 38 - f 47 := (S1 E).2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 49 < f 48) (f 38) (f 47) := (S1 E).2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 37 - f 50 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 49 < f 51) (f 50) (f 37) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 17 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 * f 14 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 53 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 14 * f 16 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 7 + f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (f 57)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 55 * f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 16 * f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 1 + f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 18 * f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 24 * f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 16 * f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 0 + f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((-3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 68 = f 67 - f 0 ∧ f 69 = sel (f 49 < f 68) (f 21) (f 49) ∧ f 70 = f 21 - f 69 ∧ f 71 = f 0 - f 66 ∧ f 72 = sel (f 49 < f 71) (f 49) (f 70) ∧ f 73 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 74 = (((-40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 75 = f 74 - f 1 ∧ f 76 = sel (f 49 < f 75) (f 21) (f 49) ∧ f 77 = f 21 - f 76 ∧ f 78 = f 1 - f 73 ∧ f 79 = sel (f 49 < f 78) (f 49) (f 77) ∧ f 80 = sel (f 49 < f 72) (f 79) (f 49) ∧ f 81 = -f 2 ∧ f 82 = sel (f 49 < f 81) (f 21) (f 49) ∧ f 83 = f 21 - f 82 ∧ f 84 = f 2 - f 21 ∧ f 85 = sel (f 49 < f 84) (f 49) (f 83) ∧ f 86 = sel (f 49 < f 80) (f 85) (f 49) ∧ f 87 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 88 = f 87 - f 7 ∧ f 89 = sel (f 49 < f 88) (f 21) (f 49) ∧ f 90 = f 21 - f 89 ∧ f 91 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 7 - f 91 ∧ True := (k2 E).1
theorem r68 (E : Eqs s u f) : f 68 = f 67 - f 0 := (S2 E).1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 49 < f 68) (f 21) (f 49) := (S2 E).2.1
theorem r70 (E : Eqs s u f) : f 70 = f 21 - f 69 := (S2 E).2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 0 - f 66 := (S2 E).2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 49 < f 71) (f 49) (f 70) := (S2 E).2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((-40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 74 - f 1 := (S2 E).2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 49 < f 75) (f 21) (f 49) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 21 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 1 - f 73 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 49 < f 78) (f 49) (f 77) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 49 < f 72) (f 79) (f 49) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = -f 2 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 49 < f 81) (f 21) (f 49) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 21 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 2 - f 21 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 49 < f 84) (f 49) (f 83) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 49 < f 80) (f 85) (f 49) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 49 < f 88) (f 21) (f 49) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 21 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 7 - f 91 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 93 = sel (f 49 < f 92) (f 49) (f 90) ∧ f 94 = sel (f 49 < f 86) (f 93) (f 49) ∧ f 95 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 96 = f 95 - f 8 ∧ f 97 = sel (f 49 < f 96) (f 21) (f 49) ∧ f 98 = f 21 - f 97 ∧ f 99 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 100 = f 8 - f 99 ∧ f 101 = sel (f 49 < f 100) (f 49) (f 98) ∧ f 102 = sel (f 49 < f 94) (f 101) (f 49) ∧ f 103 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 104 = f 103 - f 9 ∧ f 105 = sel (f 49 < f 104) (f 21) (f 49) ∧ f 106 = f 21 - f 105 ∧ f 107 = (((1) : ℤ) : ℝ) / ((40 : ℕ) : ℝ) ∧ f 108 = f 9 - f 107 ∧ f 109 = sel (f 49 < f 108) (f 49) (f 106) ∧ f 110 = sel (f 49 < f 102) (f 109) (f 49) ∧ f 111 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 112 = f 111 - f 10 ∧ f 113 = sel (f 49 < f 112) (f 21) (f 49) ∧ f 114 = f 21 - f 113 ∧ f 115 = (((3) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 116 = f 10 - f 115 ∧ f 117 = sel (f 49 < f 116) (f 49) (f 114) ∧ True := (k3 E).1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 49 < f 92) (f 49) (f 90) := (S3 E).1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 49 < f 86) (f 93) (f 49) := (S3 E).2.1
theorem r95 (E : Eqs s u f) : f 95 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 95 - f 8 := (S3 E).2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 49 < f 96) (f 21) (f 49) := (S3 E).2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 21 - f 97 := (S3 E).2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 8 - f 99 := (S3 E).2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 49 < f 100) (f 49) (f 98) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 49 < f 94) (f 101) (f 49) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 103 - f 9 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 49 < f 104) (f 21) (f 49) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 21 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = (((1) : ℤ) : ℝ) / ((40 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 9 - f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 49 < f 108) (f 49) (f 106) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 49 < f 102) (f 109) (f 49) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 111 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 49 < f 112) (f 21) (f 49) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 21 - f 113 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = (((3) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 10 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 49 < f 116) (f 49) (f 114) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 118 = sel (f 49 < f 110) (f 117) (f 49) ∧ f 119 = -f 11 ∧ f 120 = sel (f 49 < f 119) (f 21) (f 49) ∧ f 121 = f 21 - f 120 ∧ f 122 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 123 = f 11 - f 122 ∧ f 124 = sel (f 49 < f 123) (f 49) (f 121) ∧ f 125 = sel (f 49 < f 118) (f 124) (f 49) ∧ f 126 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 127 = f 126 - f 12 ∧ f 128 = sel (f 49 < f 127) (f 21) (f 49) ∧ f 129 = f 21 - f 128 ∧ f 130 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 131 = f 12 - f 130 ∧ f 132 = sel (f 49 < f 131) (f 49) (f 129) ∧ f 133 = sel (f 49 < f 125) (f 132) (f 49) ∧ f 134 = f 122 - f 13 ∧ f 135 = sel (f 49 < f 134) (f 21) (f 49) ∧ f 136 = f 21 - f 135 ∧ f 137 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 138 = f 13 - f 137 ∧ f 139 = sel (f 49 < f 138) (f 49) (f 136) ∧ f 140 = sel (f 49 < f 133) (f 139) (f 49) ∧ f 141 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 142 = f 141 - f 14 ∧ True := (k4 E).1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 49 < f 110) (f 117) (f 49) := (S4 E).1
theorem r119 (E : Eqs s u f) : f 119 = -f 11 := (S4 E).2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 49 < f 119) (f 21) (f 49) := (S4 E).2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 21 - f 120 := (S4 E).2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 11 - f 122 := (S4 E).2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 49 < f 123) (f 49) (f 121) := (S4 E).2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 49 < f 118) (f 124) (f 49) := (S4 E).2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 126 - f 12 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 49 < f 127) (f 21) (f 49) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 21 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 12 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 49 < f 131) (f 49) (f 129) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 49 < f 125) (f 132) (f 49) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 122 - f 13 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 49 < f 134) (f 21) (f 49) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 21 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 13 - f 137 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 49 < f 138) (f 49) (f 136) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 49 < f 133) (f 139) (f 49) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 141 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 143 = sel (f 49 < f 142) (f 21) (f 49) ∧ f 144 = f 21 - f 143 ∧ f 145 = f 14 - f 130 ∧ f 146 = sel (f 49 < f 145) (f 49) (f 144) ∧ f 147 = sel (f 49 < f 140) (f 146) (f 49) ∧ f 148 = f 18 - f 15 ∧ f 149 = sel (f 49 < f 148) (f 21) (f 49) ∧ f 150 = f 21 - f 149 ∧ f 151 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 152 = f 15 - f 151 ∧ f 153 = sel (f 49 < f 152) (f 49) (f 150) ∧ f 154 = sel (f 49 < f 147) (f 153) (f 49) ∧ f 155 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 156 = f 155 - f 16 ∧ f 157 = sel (f 49 < f 156) (f 21) (f 49) ∧ f 158 = f 21 - f 157 ∧ f 159 = f 16 - f 126 ∧ f 160 = sel (f 49 < f 159) (f 49) (f 158) ∧ f 161 = sel (f 49 < f 154) (f 160) (f 49) ∧ f 162 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 163 = (((-15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 164 = f 163 - f 17 ∧ f 165 = sel (f 49 < f 164) (f 21) (f 49) ∧ f 166 = f 21 - f 165 ∧ f 167 = f 17 - f 162 ∧ True := (k5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 49 < f 142) (f 21) (f 49) := (S5 E).1
theorem r144 (E : Eqs s u f) : f 144 = f 21 - f 143 := (S5 E).2.1
theorem r145 (E : Eqs s u f) : f 145 = f 14 - f 130 := (S5 E).2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 49 < f 145) (f 49) (f 144) := (S5 E).2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 49 < f 140) (f 146) (f 49) := (S5 E).2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 18 - f 15 := (S5 E).2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 49 < f 148) (f 21) (f 49) := (S5 E).2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 21 - f 149 := (S5 E).2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 15 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 49 < f 152) (f 49) (f 150) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 49 < f 147) (f 153) (f 49) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 155 - f 16 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 49 < f 156) (f 21) (f 49) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 21 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 16 - f 126 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 49 < f 159) (f 49) (f 158) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 49 < f 154) (f 160) (f 49) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = (((-15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 163 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 49 < f 164) (f 21) (f 49) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 21 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 17 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 168 = sel (f 49 < f 167) (f 49) (f 166) ∧ f 169 = sel (f 49 < f 161) (f 168) (f 49) ∧ f 170 = f 10 * f 66 ∧ f 171 = f 9 - f 170 ∧ f 172 = sel (f 49 < f 171) (f 49) (f 169) ∧ f 173 = f 1 * f 61 ∧ f 174 = -f 173 ∧ f 175 = sel (f 49 < f 174) (f 21) (f 49) ∧ f 176 = f 21 - f 175 ∧ f 177 = sel (f 49 < f 172) (f 176) (f 49) ∧ f 178 = f 16 * f 16 ∧ f 179 = f 91 * f 178 ∧ f 180 = f 8 * f 179 ∧ f 181 = f 11 * f 180 ∧ f 182 = f 10 * f 181 ∧ f 183 = f 7 * f 9 ∧ f 184 = f 12 * f 183 ∧ f 185 = f 182 - f 184 ∧ f 186 = sel (f 49 < f 185) (f 49) (f 177) ∧ f 187 = f 68 - f 64 ∧ f 188 = sel (f 49 < f 187) (f 21) (f 49) ∧ f 189 = f 21 - f 188 ∧ f 190 = sel (f 49 < f 186) (f 189) (f 49) ∧ f 191 = f 66 - f 0 ∧ f 192 = f 64 - f 191 ∧ True := (k6 E).1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 49 < f 167) (f 49) (f 166) := (S6 E).1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 49 < f 161) (f 168) (f 49) := (S6 E).2.1
theorem r170 (E : Eqs s u f) : f 170 = f 10 * f 66 := (S6 E).2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 9 - f 170 := (S6 E).2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 49 < f 171) (f 49) (f 169) := (S6 E).2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 1 * f 61 := (S6 E).2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = -f 173 := (S6 E).2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 49 < f 174) (f 21) (f 49) := (S6 E).2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 21 - f 175 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 49 < f 172) (f 176) (f 49) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 16 * f 16 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 91 * f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 8 * f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 11 * f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 10 * f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 7 * f 9 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 12 * f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 182 - f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 49 < f 185) (f 49) (f 177) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 68 - f 64 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 49 < f 187) (f 21) (f 49) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 21 - f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 49 < f 186) (f 189) (f 49) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 66 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 64 - f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 193 = sel (f 49 < f 192) (f 21) (f 49) ∧ f 194 = f 21 - f 193 ∧ f 195 = sel (f 49 < f 190) (f 194) (f 49) ∧ f 196 = f 75 - f 60 ∧ f 197 = sel (f 49 < f 196) (f 21) (f 49) ∧ f 198 = f 21 - f 197 ∧ f 199 = sel (f 49 < f 195) (f 198) (f 49) ∧ f 200 = f 73 - f 1 ∧ f 201 = f 60 - f 200 ∧ f 202 = sel (f 49 < f 201) (f 21) (f 49) ∧ f 203 = f 21 - f 202 ∧ f 204 = sel (f 49 < f 199) (f 203) (f 49) ∧ f 205 = |f 1| ∧ f 206 = f 29 + f 205 ∧ f 207 = |f 2| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 6| ∧ f 210 = f 208 + f 209 ∧ f 211 = |f 7| ∧ f 212 = f 210 + f 211 ∧ f 213 = |f 8| ∧ f 214 = f 212 + f 213 ∧ f 215 = |f 9| ∧ f 216 = f 214 + f 215 ∧ f 217 = |f 10| ∧ True := (k7 E).1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 49 < f 192) (f 21) (f 49) := (S7 E).1
theorem r194 (E : Eqs s u f) : f 194 = f 21 - f 193 := (S7 E).2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 49 < f 190) (f 194) (f 49) := (S7 E).2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 75 - f 60 := (S7 E).2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 49 < f 196) (f 21) (f 49) := (S7 E).2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 21 - f 197 := (S7 E).2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 49 < f 195) (f 198) (f 49) := (S7 E).2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 73 - f 1 := (S7 E).2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 60 - f 200 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 49 < f 201) (f 21) (f 49) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 21 - f 202 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 49 < f 199) (f 203) (f 49) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 29 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 6| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 210 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 212 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 214 + f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 218 = f 216 + f 217 ∧ f 219 = |f 11| ∧ f 220 = f 218 + f 219 ∧ f 221 = |f 12| ∧ f 222 = f 220 + f 221 ∧ f 223 = |f 13| ∧ f 224 = f 222 + f 223 ∧ f 225 = |f 14| ∧ f 226 = f 224 + f 225 ∧ f 227 = |f 15| ∧ f 228 = f 226 + f 227 ∧ f 229 = |f 16| ∧ f 230 = f 228 + f 229 ∧ f 231 = |f 17| ∧ f 232 = f 230 + f 231 ∧ f 233 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 234 = f 233 - f 232 ∧ f 235 = sel (f 49 < f 234) (f 21) (f 49) ∧ f 236 = -f 6 ∧ f 237 = sel (f 49 < f 236) (f 49) (f 235) ∧ f 238 = sel (f 49 < f 6) (f 49) (f 237) ∧ f 239 = sel (f 49 < f 238) (f 204) (f 49) ∧ f 240 = sel (f 49 < f 239) (f 65) (f 0) ∧ f 241 = sel (f 49 < f 239) (f 61) (f 1) ∧ f 242 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ True := (k8 E).1
theorem r218 (E : Eqs s u f) : f 218 = f 216 + f 217 := (S8 E).1
theorem r219 (E : Eqs s u f) : f 219 = |f 11| := (S8 E).2.1
theorem r220 (E : Eqs s u f) : f 220 = f 218 + f 219 := (S8 E).2.2.1
theorem r221 (E : Eqs s u f) : f 221 = |f 12| := (S8 E).2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = f 220 + f 221 := (S8 E).2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = |f 13| := (S8 E).2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = f 222 + f 223 := (S8 E).2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = |f 14| := (S8 E).2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 224 + f 225 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 226 + f 227 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 228 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = f 230 + f 231 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = f 233 - f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = sel (f 49 < f 234) (f 21) (f 49) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = -f 6 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = sel (f 49 < f 236) (f 49) (f 235) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = sel (f 49 < f 6) (f 49) (f 237) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = sel (f 49 < f 238) (f 204) (f 49) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = sel (f 49 < f 239) (f 65) (f 0) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = sel (f 49 < f 239) (f 61) (f 1) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 243 = f 242 - f 37 ∧ f 244 = sel (f 49 < f 243) (f 2) (f 21) ∧ f 245 = sel (f 49 < f 239) (f 244) (f 2) ∧ f 246 = sel (f 49 < f 239) (f 37) (f 3) ∧ f 247 = sel (f 49 < f 239) (f 52) (f 4) ∧ f 248 = f 52 * f 61 ∧ f 249 = f 61 * f 61 ∧ f 250 = f 14 * f 249 ∧ f 251 = f 248 + f 250 ∧ f 252 = sel (f 49 < f 239) (f 251) (f 5) ∧ f 253 = sel (f 49 < f 239) (f 49) (f 21) ∧ f 254 = (((-5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 255 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 256 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 257 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 258 = (((3602879701896397) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ f 259 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 260 = (((1080863910568919) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 261 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 262 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 263 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 264 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 265 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ f 266 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a9 E
theorem r243 (E : Eqs s u f) : f 243 = f 242 - f 37 := (S9 E).1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 49 < f 243) (f 2) (f 21) := (S9 E).2.1
theorem r245 (E : Eqs s u f) : f 245 = sel (f 49 < f 239) (f 244) (f 2) := (S9 E).2.2.1
theorem r246 (E : Eqs s u f) : f 246 = sel (f 49 < f 239) (f 37) (f 3) := (S9 E).2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = sel (f 49 < f 239) (f 52) (f 4) := (S9 E).2.2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = f 52 * f 61 := (S9 E).2.2.2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = f 61 * f 61 := (S9 E).2.2.2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = f 14 * f 249 := (S9 E).2.2.2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = f 248 + f 250 := (S9 E).2.2.2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 49 < f 239) (f 251) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = sel (f 49 < f 239) (f 49) (f 21) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = (((-5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = (((3602879701896397) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = (((1080863910568919) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l17 (E : Eqs s u f) : f 17 = (u 10) := E.input 10 (by decide)
theorem n18 (E : Eqs s u f) : f 18 = (1/2:ℝ) := lit_of (r18 E) (by norm_num)
theorem n21 (E : Eqs s u f) : f 21 = (1:ℝ) := lit_of (r21 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (0:ℝ) := lit_of (r49 E) (by norm_num)
theorem n66 (E : Eqs s u f) : f 66 = (3/5:ℝ) := lit_of (r66 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (-3/5:ℝ) := lit_of (r67 E) (by norm_num)
theorem n73 (E : Eqs s u f) : f 73 = (40:ℝ) := lit_of (r73 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (-40:ℝ) := lit_of (r74 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (1/1000:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (2:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (5:ℝ) := lit_of (r95 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (2000:ℝ) := lit_of (r99 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (3/1000:ℝ) := lit_of (r103 E) (by norm_num)
theorem n107 (E : Eqs s u f) : f 107 = (1/40:ℝ) := lit_of (r107 E) (by norm_num)
theorem n111 (E : Eqs s u f) : f 111 = (3/200:ℝ) := lit_of (r111 E) (by norm_num)
theorem n115 (E : Eqs s u f) : f 115 = (3/25:ℝ) := lit_of (r115 E) (by norm_num)
theorem n122 (E : Eqs s u f) : f 122 = (1/2000:ℝ) := lit_of (r122 E) (by norm_num)
theorem n126 (E : Eqs s u f) : f 126 = (1/50:ℝ) := lit_of (r126 E) (by norm_num)
theorem n130 (E : Eqs s u f) : f 130 = (1/5:ℝ) := lit_of (r130 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (1/100:ℝ) := lit_of (r137 E) (by norm_num)
theorem n141 (E : Eqs s u f) : f 141 = (1/5000:ℝ) := lit_of (r141 E) (by norm_num)
theorem n151 (E : Eqs s u f) : f 151 = (500:ℝ) := lit_of (r151 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (1/100000:ℝ) := lit_of (r155 E) (by norm_num)
theorem n162 (E : Eqs s u f) : f 162 = (15:ℝ) := lit_of (r162 E) (by norm_num)
theorem n163 (E : Eqs s u f) : f 163 = (-15:ℝ) := lit_of (r163 E) (by norm_num)
theorem n233 (E : Eqs s u f) : f 233 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r233 E) (by norm_num)
theorem n242 (E : Eqs s u f) : f 242 = (3/20:ℝ) := lit_of (r242 E) (by norm_num)
theorem n254 (E : Eqs s u f) : f 254 = (-5404319552844595/9007199254740992:ℝ) := lit_of (r254 E) (by norm_num)
theorem n255 (E : Eqs s u f) : f 255 = (5404319552844595/9007199254740992:ℝ) := lit_of (r255 E) (by norm_num)
theorem n256 (E : Eqs s u f) : f 256 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r256 E) (by norm_num)
theorem n257 (E : Eqs s u f) : f 257 = (3458764513820541/1152921504606846976:ℝ) := lit_of (r257 E) (by norm_num)
theorem n258 (E : Eqs s u f) : f 258 = (3602879701896397/144115188075855872:ℝ) := lit_of (r258 E) (by norm_num)
theorem n259 (E : Eqs s u f) : f 259 = (1080863910568919/72057594037927936:ℝ) := lit_of (r259 E) (by norm_num)
theorem n260 (E : Eqs s u f) : f 260 = (1080863910568919/9007199254740992:ℝ) := lit_of (r260 E) (by norm_num)
theorem n261 (E : Eqs s u f) : f 261 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r261 E) (by norm_num)
theorem n262 (E : Eqs s u f) : f 262 = (5764607523034235/288230376151711744:ℝ) := lit_of (r262 E) (by norm_num)
theorem n263 (E : Eqs s u f) : f 263 = (3602879701896397/18014398509481984:ℝ) := lit_of (r263 E) (by norm_num)
theorem n264 (E : Eqs s u f) : f 264 = (5764607523034235/576460752303423488:ℝ) := lit_of (r264 E) (by norm_num)
theorem n265 (E : Eqs s u f) : f 265 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r265 E) (by norm_num)
theorem n266 (E : Eqs s u f) : f 266 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r266 E) (by norm_num)
def P69 (f : ℕ → ℝ) : Prop := (f 49 < f 68)
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_if (r69 E) (n21 E) (n49 E) Iff.rfl
def P70 (f : ℕ → ℝ) : Prop := ¬P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_not (r70 E) (n21 E) (b69 E)
def P72 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 71) ∧ P70 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and_not (r72 E) Iff.rfl (n49 E) (b70 E)
def P76 (f : ℕ → ℝ) : Prop := (f 49 < f 75)
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_if (r76 E) (n21 E) (n49 E) Iff.rfl
def P77 (f : ℕ → ℝ) : Prop := ¬P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_not (r77 E) (n21 E) (b76 E)
def P79 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 78) ∧ P77 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and_not (r79 E) Iff.rfl (n49 E) (b77 E)
def P80 (f : ℕ → ℝ) : Prop := P72 f ∧ P79 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and (r80 E) ((gt_zero (n49 E) rfl).trans (says_pos (b72 E))) (b79 E) (n49 E)
def P82 (f : ℕ → ℝ) : Prop := (f 49 < f 81)
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_if (r82 E) (n21 E) (n49 E) Iff.rfl
def P83 (f : ℕ → ℝ) : Prop := ¬P82 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_not (r83 E) (n21 E) (b82 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 84) ∧ P83 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n49 E) (b83 E)
def P86 (f : ℕ → ℝ) : Prop := P80 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n49 E) rfl).trans (says_pos (b80 E))) (b85 E) (n49 E)
def P89 (f : ℕ → ℝ) : Prop := (f 49 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n21 E) (n49 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n21 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 92) ∧ P90 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n49 E) (b90 E)
def P94 (f : ℕ → ℝ) : Prop := P86 f ∧ P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and (r94 E) ((gt_zero (n49 E) rfl).trans (says_pos (b86 E))) (b93 E) (n49 E)
def P97 (f : ℕ → ℝ) : Prop := (f 49 < f 96)
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_if (r97 E) (n21 E) (n49 E) Iff.rfl
def P98 (f : ℕ → ℝ) : Prop := ¬P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_not (r98 E) (n21 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 100) ∧ P98 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and_not (r101 E) Iff.rfl (n49 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := P94 f ∧ P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and (r102 E) ((gt_zero (n49 E) rfl).trans (says_pos (b94 E))) (b101 E) (n49 E)
def P105 (f : ℕ → ℝ) : Prop := (f 49 < f 104)
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_if (r105 E) (n21 E) (n49 E) Iff.rfl
def P106 (f : ℕ → ℝ) : Prop := ¬P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_not (r106 E) (n21 E) (b105 E)
def P109 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 108) ∧ P106 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and_not (r109 E) Iff.rfl (n49 E) (b106 E)
def P110 (f : ℕ → ℝ) : Prop := P102 f ∧ P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_and (r110 E) ((gt_zero (n49 E) rfl).trans (says_pos (b102 E))) (b109 E) (n49 E)
def P113 (f : ℕ → ℝ) : Prop := (f 49 < f 112)
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_if (r113 E) (n21 E) (n49 E) Iff.rfl
def P114 (f : ℕ → ℝ) : Prop := ¬P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_not (r114 E) (n21 E) (b113 E)
def P117 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 116) ∧ P114 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_and_not (r117 E) Iff.rfl (n49 E) (b114 E)
def P118 (f : ℕ → ℝ) : Prop := P110 f ∧ P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and (r118 E) ((gt_zero (n49 E) rfl).trans (says_pos (b110 E))) (b117 E) (n49 E)
def P120 (f : ℕ → ℝ) : Prop := (f 49 < f 119)
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_if (r120 E) (n21 E) (n49 E) Iff.rfl
def P121 (f : ℕ → ℝ) : Prop := ¬P120 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_not (r121 E) (n21 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 123) ∧ P121 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and_not (r124 E) Iff.rfl (n49 E) (b121 E)
def P125 (f : ℕ → ℝ) : Prop := P118 f ∧ P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and (r125 E) ((gt_zero (n49 E) rfl).trans (says_pos (b118 E))) (b124 E) (n49 E)
def P128 (f : ℕ → ℝ) : Prop := (f 49 < f 127)
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_if (r128 E) (n21 E) (n49 E) Iff.rfl
def P129 (f : ℕ → ℝ) : Prop := ¬P128 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_not (r129 E) (n21 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 131) ∧ P129 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and_not (r132 E) Iff.rfl (n49 E) (b129 E)
def P133 (f : ℕ → ℝ) : Prop := P125 f ∧ P132 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and (r133 E) ((gt_zero (n49 E) rfl).trans (says_pos (b125 E))) (b132 E) (n49 E)
def P135 (f : ℕ → ℝ) : Prop := (f 49 < f 134)
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_if (r135 E) (n21 E) (n49 E) Iff.rfl
def P136 (f : ℕ → ℝ) : Prop := ¬P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_not (r136 E) (n21 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 138) ∧ P136 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and_not (r139 E) Iff.rfl (n49 E) (b136 E)
def P140 (f : ℕ → ℝ) : Prop := P133 f ∧ P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and (r140 E) ((gt_zero (n49 E) rfl).trans (says_pos (b133 E))) (b139 E) (n49 E)
def P143 (f : ℕ → ℝ) : Prop := (f 49 < f 142)
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_if (r143 E) (n21 E) (n49 E) Iff.rfl
def P144 (f : ℕ → ℝ) : Prop := ¬P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_not (r144 E) (n21 E) (b143 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 145) ∧ P144 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n49 E) (b144 E)
def P147 (f : ℕ → ℝ) : Prop := P140 f ∧ P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and (r147 E) ((gt_zero (n49 E) rfl).trans (says_pos (b140 E))) (b146 E) (n49 E)
def P149 (f : ℕ → ℝ) : Prop := (f 49 < f 148)
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_if (r149 E) (n21 E) (n49 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_not (r150 E) (n21 E) (b149 E)
def P153 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 152) ∧ P150 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and_not (r153 E) Iff.rfl (n49 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := P147 f ∧ P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and (r154 E) ((gt_zero (n49 E) rfl).trans (says_pos (b147 E))) (b153 E) (n49 E)
def P157 (f : ℕ → ℝ) : Prop := (f 49 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n21 E) (n49 E) Iff.rfl
def P158 (f : ℕ → ℝ) : Prop := ¬P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_not (r158 E) (n21 E) (b157 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 159) ∧ P158 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n49 E) (b158 E)
def P161 (f : ℕ → ℝ) : Prop := P154 f ∧ P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n49 E) rfl).trans (says_pos (b154 E))) (b160 E) (n49 E)
def P165 (f : ℕ → ℝ) : Prop := (f 49 < f 164)
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_if (r165 E) (n21 E) (n49 E) Iff.rfl
def P166 (f : ℕ → ℝ) : Prop := ¬P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_not (r166 E) (n21 E) (b165 E)
def P168 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 167) ∧ P166 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and_not (r168 E) Iff.rfl (n49 E) (b166 E)
def P169 (f : ℕ → ℝ) : Prop := P161 f ∧ P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and (r169 E) ((gt_zero (n49 E) rfl).trans (says_pos (b161 E))) (b168 E) (n49 E)
def P172 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 171) ∧ P169 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_and_not (r172 E) Iff.rfl (n49 E) (b169 E)
def P175 (f : ℕ → ℝ) : Prop := (f 49 < f 174)
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_if (r175 E) (n21 E) (n49 E) Iff.rfl
def P176 (f : ℕ → ℝ) : Prop := ¬P175 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_not (r176 E) (n21 E) (b175 E)
def P177 (f : ℕ → ℝ) : Prop := P172 f ∧ P176 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_and (r177 E) ((gt_zero (n49 E) rfl).trans (says_pos (b172 E))) (b176 E) (n49 E)
def P186 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 185) ∧ P177 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_and_not (r186 E) Iff.rfl (n49 E) (b177 E)
def P188 (f : ℕ → ℝ) : Prop := (f 49 < f 187)
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_if (r188 E) (n21 E) (n49 E) Iff.rfl
def P189 (f : ℕ → ℝ) : Prop := ¬P188 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_not (r189 E) (n21 E) (b188 E)
def P190 (f : ℕ → ℝ) : Prop := P186 f ∧ P189 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_and (r190 E) ((gt_zero (n49 E) rfl).trans (says_pos (b186 E))) (b189 E) (n49 E)
def P193 (f : ℕ → ℝ) : Prop := (f 49 < f 192)
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_if (r193 E) (n21 E) (n49 E) Iff.rfl
def P194 (f : ℕ → ℝ) : Prop := ¬P193 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_not (r194 E) (n21 E) (b193 E)
def P195 (f : ℕ → ℝ) : Prop := P190 f ∧ P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and (r195 E) ((gt_zero (n49 E) rfl).trans (says_pos (b190 E))) (b194 E) (n49 E)
def P197 (f : ℕ → ℝ) : Prop := (f 49 < f 196)
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_if (r197 E) (n21 E) (n49 E) Iff.rfl
def P198 (f : ℕ → ℝ) : Prop := ¬P197 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_not (r198 E) (n21 E) (b197 E)
def P199 (f : ℕ → ℝ) : Prop := P195 f ∧ P198 f
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_and (r199 E) ((gt_zero (n49 E) rfl).trans (says_pos (b195 E))) (b198 E) (n49 E)
def P202 (f : ℕ → ℝ) : Prop := (f 49 < f 201)
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_if (r202 E) (n21 E) (n49 E) Iff.rfl
def P203 (f : ℕ → ℝ) : Prop := ¬P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_not (r203 E) (n21 E) (b202 E)
def P204 (f : ℕ → ℝ) : Prop := P199 f ∧ P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and (r204 E) ((gt_zero (n49 E) rfl).trans (says_pos (b199 E))) (b203 E) (n49 E)
def P235 (f : ℕ → ℝ) : Prop := (f 49 < f 234)
theorem b235 (E : Eqs s u f) : Says (f 235) (P235 f) := says_if (r235 E) (n21 E) (n49 E) Iff.rfl
def P237 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 236) ∧ P235 f
theorem b237 (E : Eqs s u f) : Says (f 237) (P237 f) := says_and_not (r237 E) Iff.rfl (n49 E) (b235 E)
def P238 (f : ℕ → ℝ) : Prop := ¬(f 49 < f 6) ∧ P237 f
theorem b238 (E : Eqs s u f) : Says (f 238) (P238 f) := says_and_not (r238 E) Iff.rfl (n49 E) (b237 E)
def P239 (f : ℕ → ℝ) : Prop := P238 f ∧ P204 f
theorem b239 (E : Eqs s u f) : Says (f 239) (P239 f) := says_and (r239 E) ((gt_zero (n49 E) rfl).trans (says_pos (b238 E))) (b204 E) (n49 E)
def P253 (f : ℕ → ℝ) : Prop := ¬P239 f
theorem b253 (E : Eqs s u f) : Says (f 253) (P253 f) := says_unless (r253 E) (n49 E) (n21 E) ((gt_zero (n49 E) rfl).trans (says_pos (b239 E)))
noncomputable def p68 (s u : ℕ → ℝ) : ℝ := ((-3/5:ℝ) - (s 0))
theorem t68 (E : Eqs s u f) : f 68 = (p68 s u) := (sub_of (r68 E) (n67 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 49 < f 68) ↔ ((-3/5:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (t68 E)))
theorem g1 (E : Eqs s u f) : ¬(f 49 < f 71) ↔ ((s 0) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r71 E) (l0 E) (n66 E))))
noncomputable def p75 (s u : ℕ → ℝ) : ℝ := ((-40:ℝ) - (s 1))
theorem t75 (E : Eqs s u f) : f 75 = (p75 s u) := (sub_of (r75 E) (n74 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 49 < f 75) ↔ ((-40:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (t75 E)))
theorem g3 (E : Eqs s u f) : ¬(f 49 < f 78) ↔ ((s 1) ≤ (40:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r78 E) (l1 E) (n73 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 49 < f 81) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff ((neg_of (r81 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 49 < f 84) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r84 E) (l2 E) (n21 E))))
theorem g6 (E : Eqs s u f) : ¬(f 49 < f 88) ↔ ((1/1000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 49 < f 92) ↔ ((u 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r92 E) (l7 E) (n91 E))))
theorem g8 (E : Eqs s u f) : ¬(f 49 < f 96) ↔ ((5:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r96 E) (n95 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 49 < f 100) ↔ ((u 1) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r100 E) (l8 E) (n99 E))))
theorem g10 (E : Eqs s u f) : ¬(f 49 < f 104) ↔ ((3/1000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r104 E) (n103 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 49 < f 108) ↔ ((u 2) ≤ (1/40:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r108 E) (l9 E) (n107 E))))
theorem g12 (E : Eqs s u f) : ¬(f 49 < f 112) ↔ ((3/200:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r112 E) (n111 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 49 < f 116) ↔ ((u 3) ≤ (3/25:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r116 E) (l10 E) (n115 E))))
theorem g14 (E : Eqs s u f) : ¬(f 49 < f 119) ↔ ((0:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff ((neg_of (r119 E) (l11 E)).trans (e0 (u 4)))))
theorem g15 (E : Eqs s u f) : ¬(f 49 < f 123) ↔ ((u 4) ≤ (1/2000:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r123 E) (l11 E) (n122 E))))
theorem g16 (E : Eqs s u f) : ¬(f 49 < f 127) ↔ ((1/50:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r127 E) (n126 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 49 < f 131) ↔ ((u 5) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r131 E) (l12 E) (n130 E))))
theorem g18 (E : Eqs s u f) : ¬(f 49 < f 134) ↔ ((1/2000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r134 E) (n122 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 49 < f 138) ↔ ((u 6) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r138 E) (l13 E) (n137 E))))
theorem g20 (E : Eqs s u f) : ¬(f 49 < f 142) ↔ ((1/5000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r142 E) (n141 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 49 < f 145) ↔ ((u 7) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r145 E) (l14 E) (n130 E))))
theorem g22 (E : Eqs s u f) : ¬(f 49 < f 148) ↔ ((1/2:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r148 E) (n18 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 49 < f 152) ↔ ((u 8) ≤ (500:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r152 E) (l15 E) (n151 E))))
theorem g24 (E : Eqs s u f) : ¬(f 49 < f 156) ↔ ((1/100000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r156 E) (n155 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 49 < f 159) ↔ ((u 9) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r159 E) (l16 E) (n126 E))))
theorem g26 (E : Eqs s u f) : ¬(f 49 < f 164) ↔ ((-15:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r164 E) (n163 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 49 < f 167) ↔ ((u 10) ≤ (15:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r167 E) (l17 E) (n162 E))))
theorem g28 (E : Eqs s u f) : ¬(f 49 < f 236) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff ((neg_of (r236 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 49 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 : ℝ) : (x0 - (x1 * (3/5:ℝ))) = (x0 - ((3/5:ℝ) * x1)) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 49 < f 171) ↔ ((u 2) ≤ ((3/5:ℝ) * (u 3))) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff ((sub_of (r171 E) (l9 E) (mul_of (r170 E) (l10 E) (n66 E))).trans (e2 (u 2) (u 3)))))
noncomputable def p24 (s u : ℕ → ℝ) : ℝ := ((1:ℝ) - ((u 2) * ((u 3)⁻¹)))
theorem t24 (E : Eqs s u f) : f 24 = (p24 s u) := (sub_of (r24 E) (n21 E) (mul_of (r23 E) (l9 E) (rcp_of (r22 E) (l10 E))))
noncomputable def p28 (s u : ℕ → ℝ) : ℝ := ((u 5) * (u 5))
theorem t28 (E : Eqs s u f) : f 28 = (p28 s u) := (mul_of (r28 E) (l12 E) (l12 E))
theorem t29 (E : Eqs s u f) : f 29 = (abs (s 0)) := (abs_of (r29 E) (l0 E))
theorem e3 (x0 x1 : ℝ) : ((x0 * x0) + (x1 * x1)) = ((x0 ^ 2) + (x1 ^ 2)) := by field_identity
theorem t32 (E : Eqs s u f) : f 32 = (c0 s u) := ((add_of (r32 E) (t28 E) (mul_of (r31 E) (l0 E) (l0 E))).trans (e3 (u 5) (s 0)))
theorem e4 (x0 x1 x2 : ℝ) : (((x0 * x0) * x1) * ((x2 * x2)⁻¹)) = (((x0 ^ 2) * x1) / (x2 ^ 2)) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c1 s u) := ((mul_of (r35 E) (mul_of (r30 E) (t28 E) (t29 E)) (rcp_of (r34 E) (mul_of (r33 E) (t32 E) (t32 E)))).trans (e4 (u 5) (abs (s 0)) (c0 s u)))
theorem e5 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 * (x1 * x2)) + ((x3 * (x1 * ((1/2:ℝ) * ((1:ℝ) - (x4 * (x0⁻¹)))))) * x5)) = (((x2 * x1) * x0) + (((((1/2:ℝ) * ((1:ℝ) - (x4 / x0))) * x1) * x3) * x5)) := by field_identity
theorem t37 (E : Eqs s u f) : f 37 = (c2 s u) := ((add_of (r37 E) (mul_of (r20 E) (l10 E) (mul_of (r19 E) (l8 E) (l13 E))) (mul_of (r36 E) (mul_of (r27 E) (l11 E) (mul_of (r26 E) (l8 E) (mul_of (r25 E) (n18 E) (t24 E)))) (t35 E))).trans (e5 (u 3) (u 1) (u 6) (u 4) (u 2) (c1 s u)))
noncomputable def p38 (s u : ℕ → ℝ) : ℝ := (-(c2 s u))
theorem t38 (E : Eqs s u f) : f 38 = (p38 s u) := (neg_of (r38 E) (t37 E))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x2 * x3)) := by field_identity
theorem t41 (E : Eqs s u f) : f 41 = (c3 s u) := ((add_of (r41 E) (mul_of (r39 E) (l1 E) (l7 E)) (mul_of (r40 E) (l16 E) (l17 E))).trans (e6 (s 1) (u 0) (u 9) (u 10)))
theorem e7 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) * ((x2 + (x3 * (x4 + x0)))⁻¹)) = ((x0 * x1) / (x2 + (x3 * (x4 + x0)))) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c4 s u) := ((mul_of (r47 E) (mul_of (r42 E) (l15 E) (t41 E)) (rcp_of (r46 E) (add_of (r45 E) (l7 E) (mul_of (r44 E) (l16 E) (add_of (r43 E) (l14 E) (l15 E)))))).trans (e7 (u 8) (c3 s u) (u 0) (u 9) (u 7)))
theorem t50 (E : Eqs s u f) : f 50 = (max (-(c2 s u)) (c4 s u)) := ((max_sel (r50 E) (n49 E) (sub_of (r48 E) (t38 E) (t47 E)) (t38 E) (t47 E)))
theorem t52 (E : Eqs s u f) : f 52 = (c5 s u) := ((min_sel (r52 E) (n49 E) (sub_of (r51 E) (t37 E) (t50 E)) (t50 E) (t37 E)))
theorem e8 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 - x1) - (x2 * x3)) * ((x4 + (x3 * x5))⁻¹)) = (((x0 - x1) - (x3 * x2)) / (x4 + (x5 * x3))) := by field_identity
theorem t59 (E : Eqs s u f) : f 59 = (c6 s u) := ((mul_of (r59 E) (sub_of (r55 E) (sub_of (r53 E) (l17 E) (t52 E)) (mul_of (r54 E) (l1 E) (l14 E))) (rcp_of (r58 E) (add_of (r57 E) (l7 E) (mul_of (r56 E) (l14 E) (l16 E))))).trans (e8 (u 10) (c5 s u) (s 1) (u 7) (u 0) (u 9)))
noncomputable def p60 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c6 s u))
theorem t60 (E : Eqs s u f) : f 60 = (p60 s u) := (mul_of (r60 E) (l16 E) (t59 E))
theorem t61 (E : Eqs s u f) : f 61 = (c7 s u) := (add_of (r61 E) (l1 E) (t60 E))
theorem e9 (x0 x1 : ℝ) : (-(x0 * x1)) = ((0:ℝ) - (x0 * x1)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 49 < f 174) ↔ ((0:ℝ) ≤ ((s 1) * (c7 s u))) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff ((neg_of (r174 E) (mul_of (r173 E) (l1 E) (t61 E))).trans (e9 (s 1) (c7 s u)))))
theorem e10 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((x0 * (x1 * (x2 * ((2:ℝ) * (x3 * x3))))) - (x4 * (x5 * x6))) = ((((((2:ℝ) * (x3 ^ 2)) * x2) * x1) * x0) - ((x5 * x6) * x4)) := by field_identity
theorem g32 (E : Eqs s u f) : ¬(f 49 < f 185) ↔ ((((((2:ℝ) * ((u 9) ^ 2)) * (u 1)) * (u 4)) * (u 3)) ≤ (((u 0) * (u 2)) * (u 5))) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff ((sub_of (r185 E) (mul_of (r182 E) (l10 E) (mul_of (r181 E) (l11 E) (mul_of (r180 E) (l8 E) (mul_of (r179 E) (n91 E) (mul_of (r178 E) (l16 E) (l16 E)))))) (mul_of (r184 E) (l12 E) (mul_of (r183 E) (l7 E) (l9 E)))).trans (e10 (u 3) (u 4) (u 1) (u 9) (u 5) (u 0) (u 2)))))
theorem e11 (x0 x1 x2 : ℝ) : (((1:ℝ) - (x0 * (x1⁻¹))) * ((1/2:ℝ) * x2)) = (((1/2:ℝ) * x2) * ((1:ℝ) - (x0 / x1))) := by field_identity
theorem t63 (E : Eqs s u f) : f 63 = (c8 s u) := ((mul_of (r63 E) (t24 E) (mul_of (r62 E) (n18 E) (t61 E))).trans (e11 (u 2) (u 3) (c7 s u)))
noncomputable def p64 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c8 s u))
theorem t64 (E : Eqs s u f) : f 64 = (p64 s u) := (mul_of (r64 E) (l16 E) (t63 E))
theorem g33 (E : Eqs s u f) : ¬(f 49 < f 187) ↔ (((-3/5:ℝ) - (s 0)) ≤ ((u 9) * (c8 s u))) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r187 E) (t68 E) (t64 E))))
theorem g34 (E : Eqs s u f) : ¬(f 49 < f 192) ↔ (((u 9) * (c8 s u)) ≤ ((3/5:ℝ) - (s 0))) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r192 E) (t64 E) (sub_of (r191 E) (n66 E) (l0 E)))))
theorem g35 (E : Eqs s u f) : ¬(f 49 < f 196) ↔ (((-40:ℝ) - (s 1)) ≤ ((u 9) * (c6 s u))) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r196 E) (t75 E) (t60 E))))
theorem g36 (E : Eqs s u f) : ¬(f 49 < f 201) ↔ (((u 9) * (c6 s u)) ≤ ((40:ℝ) - (s 1))) := ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r201 E) (t60 E) (sub_of (r200 E) (n73 E) (l1 E)))))
theorem m29 (E : Eqs s u f) (h : Valid s u) : f 29 ≤ (3/5:ℝ) := abs_le_of (r29 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (40:ℝ) := abs_le_of (r205 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (203/5:ℝ) := add_bound (r206 E) (m29 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (1:ℝ) := abs_le_of (r207 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (208/5:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (0:ℝ) := abs_le_of (r209 E) (l6 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (208/5:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (2:ℝ) := abs_le_of (r211 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (218/5:ℝ) := add_bound (r212 E) (m210 E h) (m211 E h) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (2000:ℝ) := abs_le_of (r213 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (10218/5:ℝ) := add_bound (r214 E) (m212 E h) (m213 E h) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (1/40:ℝ) := abs_le_of (r215 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (16349/8:ℝ) := add_bound (r216 E) (m214 E h) (m215 E h) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (3/25:ℝ) := abs_le_of (r217 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (408749/200:ℝ) := add_bound (r218 E) (m216 E h) (m217 E h) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (1/2000:ℝ) := abs_le_of (r219 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (4087491/2000:ℝ) := add_bound (r220 E) (m218 E h) (m219 E h) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (1/5:ℝ) := abs_le_of (r221 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (4087891/2000:ℝ) := add_bound (r222 E) (m220 E h) (m221 E h) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (1/100:ℝ) := abs_le_of (r223 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (4087911/2000:ℝ) := add_bound (r224 E) (m222 E h) (m223 E h) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (1/5:ℝ) := abs_le_of (r225 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (4088311/2000:ℝ) := add_bound (r226 E) (m224 E h) (m225 E h) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (500:ℝ) := abs_le_of (r227 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (5088311/2000:ℝ) := add_bound (r228 E) (m226 E h) (m227 E h) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (1/50:ℝ) := abs_le_of (r229 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (5088351/2000:ℝ) := add_bound (r230 E) (m228 E h) (m229 E h) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (15:ℝ) := abs_le_of (r231 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (5118351/2000:ℝ) := add_bound (r232 E) (m230 E h) (m231 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P239 f) : Valid s u := by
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
  have q16 := q15.1
  have q17 := q15.2
  have q18 := q16.1
  have q19 := q16.2
  have q20 := q19.1
  have q21 := q19.2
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q49) (And.intro ((g3 E).1 q48) (And.intro ((g4 E).1 q51) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q53) ((g7 E).1 q52)))))))) (And.intro (And.intro ((g8 E).1 q55) (And.intro ((g9 E).1 q54) (And.intro ((g10 E).1 q57) (And.intro ((g11 E).1 q56) (And.intro ((g12 E).1 q59) (And.intro ((g13 E).1 q58) (And.intro ((g14 E).1 q61) ((g15 E).1 q60)))))))) (And.intro (And.intro ((g16 E).1 q63) (And.intro ((g17 E).1 q62) (And.intro ((g18 E).1 q65) (And.intro ((g19 E).1 q64) (And.intro ((g20 E).1 q67) (And.intro ((g21 E).1 q66) (And.intro ((g22 E).1 q69) ((g23 E).1 q68)))))))) (And.intro ((g24 E).1 q71) (And.intro ((g25 E).1 q70) (And.intro ((g26 E).1 q73) ((g27 E).1 q72))))))) (And.intro (And.intro ((g28 E).1 q4) (And.intro ((g29 E).1 q2) (And.intro ((g30 E).1 q18) (And.intro ((g31 E).1 q17) (And.intro ((g32 E).1 q14) (And.intro ((g33 E).1 q13) (And.intro ((g34 E).1 q11) ((g35 E).1 q9)))))))) ((g36 E).1 q7)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P239 f := by
  have v72 : P72 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v79 : P79 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v80 : P80 f := And.intro v72 v79
  have v85 : P85 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v86 : P86 f := And.intro v80 v85
  have v93 : P93 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v94 : P94 f := And.intro v86 v93
  have v101 : P101 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v102 : P102 f := And.intro v94 v101
  have v109 : P109 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v110 : P110 f := And.intro v102 v109
  have v117 : P117 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v118 : P118 f := And.intro v110 v117
  have v124 : P124 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v125 : P125 f := And.intro v118 v124
  have v132 : P132 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v133 : P133 f := And.intro v125 v132
  have v139 : P139 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v140 : P140 f := And.intro v133 v139
  have v146 : P146 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v147 : P147 f := And.intro v140 v146
  have v153 : P153 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v154 : P154 f := And.intro v147 v153
  have v160 : P160 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v161 : P161 f := And.intro v154 v160
  have v168 : P168 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v169 : P169 f := And.intro v161 v168
  have v172 : P172 f := And.intro ((g30 E).2 h.2.1.2.2.1) v169
  have v177 : P177 f := And.intro v172 ((g31 E).2 h.2.1.2.2.2.1)
  have v186 : P186 f := And.intro ((g32 E).2 h.2.1.2.2.2.2.1) v177
  have v190 : P190 f := And.intro v186 ((g33 E).2 h.2.1.2.2.2.2.2.1)
  have v195 : P195 f := And.intro v190 ((g34 E).2 h.2.1.2.2.2.2.2.2.1)
  have v199 : P199 f := And.intro v195 ((g35 E).2 h.2.1.2.2.2.2.2.2.2)
  have v204 : P204 f := And.intro v199 ((g36 E).2 h.2.2)
  have v237 : P237 f := And.intro ((g28 E).2 h.2.1.1) ((gt_zero (n49 E) rfl).2 (fits (r234 E) (n233 E) (m232 E h) (by norm_num)))
  have v238 : P238 f := And.intro ((g29 E).2 h.2.1.2.1) v237
  have v239 : P239 f := And.intro v238 v204
  exact v239
theorem valid (E : Eqs s u f) : f 49 < f 239 ↔ Valid s u :=
  ((gt_zero (n49 E) rfl).trans (says_pos (b239 E))).trans ⟨back E, forth E⟩
theorem t65 (E : Eqs s u f) : f 65 = (c9 s u) := (add_of (r65 E) (l0 E) (t64 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 240 = (c9 s u) := (pick_yes (r240 E) (valid E) h).trans (t65 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 240 = (s 0) := (pick_no (r240 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 241 = (c10 s u) := (pick_yes (r241 E) (valid E) h).trans (t61 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 241 = (s 1) := (pick_no (r241 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t244 (E : Eqs s u f) : f 244 = (c14 s u) := (unless_of (r244 E) ((not_congr (gt_zero (n49 E) rfl)).trans (le_iff (sub_of (r243 E) (n242 E) (t37 E)))) (l2 E) (n21 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 245 = (c14 s u) := (pick_yes (r245 E) (valid E) h).trans (t244 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 245 = (s 2) := (pick_no (r245 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 246 = (c11 s u) := (pick_yes (r246 E) (valid E) h).trans (t37 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 246 = (s 3) := (pick_no (r246 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 247 = (c12 s u) := (pick_yes (r247 E) (valid E) h).trans (t52 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 247 = (s 4) := (pick_no (r247 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e12 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t251 (E : Eqs s u f) : f 251 = (c13 s u) := ((add_of (r251 E) (mul_of (r248 E) (t52 E) (t61 E)) (mul_of (r250 E) (l14 E) (mul_of (r249 E) (t61 E) (t61 E)))).trans (e12 (c5 s u) (c7 s u) (u 7)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 252 = (c13 s u) := (pick_yes (r252 E) (valid E) h).trans (t251 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 252 = (s 5) := (pick_no (r252 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 253 = (0:ℝ) := (pick_yes (r253 E) (valid E) h).trans (n49 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 253 = (1:ℝ) := (pick_no (r253 E) (valid E) h).trans (n21 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 237113258686526030631535124563781763061677502405426131088926510209371781398790144 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 6834164446562790586828194732873608819220707713114894130088159762894691237888 k = true → prog.defR s u k := closed_sound (C := 6834164446562790586828194732873608819220707713114894130088159762894691237888) (K := []) (N := [10, 33, 45, 57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/200:ℝ)) h.1.2.1.2.2.2.2.1))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t32 (eqs s u)) (t32 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.2.1.1) 2) (Even.pow_nonneg (by decide) (s 0)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.2.1.1) 2) (Even.pow_nonneg (by decide) (s 0))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l16 (eqs s u)) (add_of (r43 (eqs s u)) (l14 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1)))))) (And.intro (ne_of (add_of (r57 (eqs s u)) (l7 (eqs s u)) (mul_of (r56 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1))))) trivial)))) trivial
theorem d177 (s u : ℕ → ℝ) : prog.defR s u 177 := (defR_ite (k := 159) (c := .gt) (a := 172) (b := 49) (x := 176) (y := 49) wf (by decide +kernel) (by decide +kernel) (dU s u 172 (by decide +kernel) (by decide +kernel)) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 179589321195221350588868792244176862067007009308016640) (K := []) (N := [10, 33, 45, 57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/200:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t32 (eqs s u)) (t32 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l16 (eqs s u)) (add_of (r43 (eqs s u)) (l14 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.2.2))))))) (And.intro (ne_of (add_of (r57 (eqs s u)) (l7 (eqs s u)) (mul_of (r56 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b172 (eqs s u)))).1 t0).2.1.2.2)))))) trivial)))) trivial 176 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 49 (by decide +kernel) (by decide +kernel))))
theorem d186 (s u : ℕ → ℝ) : prog.defR s u 186 := (defR_ite (k := 168) (c := .gt) (a := 185) (b := 49) (x := 49) (y := 177) wf (by decide +kernel) (by decide +kernel) (dU s u 185 (by decide +kernel) (by decide +kernel)) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 49 (by decide +kernel) (by decide +kernel))) (fun t0 => (d177 s u)))
theorem d190 (s u : ℕ → ℝ) : prog.defR s u 190 := (defR_ite (k := 172) (c := .gt) (a := 186) (b := 49) (x := 189) (y := 49) wf (by decide +kernel) (by decide +kernel) (d186 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1373116004615836417089078936326677029002005599392955629568) (K := []) (N := [10, 33, 45, 57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/200:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t32 (eqs s u)) (t32 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l16 (eqs s u)) (add_of (r43 (eqs s u)) (l14 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.2.2))))))) (And.intro (ne_of (add_of (r57 (eqs s u)) (l7 (eqs s u)) (mul_of (r56 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b186 (eqs s u)))).1 t0).2.1.2.1.2.2)))))) trivial)))) trivial 189 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 49 (by decide +kernel) (by decide +kernel))))
theorem d195 (s u : ℕ → ℝ) : prog.defR s u 195 := (defR_ite (k := 177) (c := .gt) (a := 190) (b := 49) (x := 194) (y := 49) wf (by decide +kernel) (by decide +kernel) (d190 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 47078263015400105728768420674057498120878346297922515894272) (K := []) (N := [10, 33, 45, 57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/200:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t32 (eqs s u)) (t32 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l16 (eqs s u)) (add_of (r43 (eqs s u)) (l14 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.2.2))))))) (And.intro (ne_of (add_of (r57 (eqs s u)) (l7 (eqs s u)) (mul_of (r56 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b190 (eqs s u)))).1 t0).1.2.1.2.1.2.2)))))) trivial)))) trivial 194 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 49 (by decide +kernel) (by decide +kernel))))
theorem d199 (s u : ℕ → ℝ) : prog.defR s u 199 := (defR_ite (k := 181) (c := .gt) (a := 195) (b := 49) (x := 198) (y := 49) wf (by decide +kernel) (by decide +kernel) (d195 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 703035394363308245549608415399258638660134513417416821440512) (K := []) (N := [10, 33, 45, 57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/200:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t32 (eqs s u)) (t32 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l16 (eqs s u)) (add_of (r43 (eqs s u)) (l14 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.2.2))))))) (And.intro (ne_of (add_of (r57 (eqs s u)) (l7 (eqs s u)) (mul_of (r56 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b195 (eqs s u)))).1 t0).1.1.2.1.2.1.2.2)))))) trivial)))) trivial 198 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 49 (by decide +kernel) (by decide +kernel))))
theorem d204 (s u : ℕ → ℝ) : prog.defR s u 204 := (defR_ite (k := 186) (c := .gt) (a := 199) (b := 49) (x := 203) (y := 49) wf (by decide +kernel) (by decide +kernel) (d199 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 24104070663884854133129431385117439037842491945550641033379840) (K := []) (N := [10, 33, 45, 57]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/200:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r33 (eqs s u)) (t32 (eqs s u)) (t32 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.1.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (s 0))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l16 (eqs s u)) (add_of (r43 (eqs s u)) (l14 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.2.2))))))) (And.intro (ne_of (add_of (r57 (eqs s u)) (l7 (eqs s u)) (mul_of (r56 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n49 (eqs s u)) rfl).trans (says_pos (b199 (eqs s u)))).1 t0).1.1.1.2.1.2.1.2.2)))))) trivial)))) trivial 203 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 49 (by decide +kernel) (by decide +kernel))))
theorem d239 (s u : ℕ → ℝ) : prog.defR s u 239 := (defR_ite (k := 221) (c := .gt) (a := 238) (b := 49) (x := 204) (y := 49) wf (by decide +kernel) (by decide +kernel) (dU s u 238 (by decide +kernel) (by decide +kernel)) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t0 => (d204 s u)) (fun t0 => (dU s u 49 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 65 := dV h 65 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 222) (c := .gt) (a := 239) (b := 49) (x := 65) (y := 0) wf (by decide +kernel) (by decide +kernel) (d239 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 61 := dV h 61 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 223) (c := .gt) (a := 239) (b := 49) (x := 61) (y := 1) wf (by decide +kernel) (by decide +kernel) (d239 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 244 := dV h 244 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 227) (c := .gt) (a := 239) (b := 49) (x := 244) (y := 2) wf (by decide +kernel) (by decide +kernel) (d239 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 37 := dV h 37 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 228) (c := .gt) (a := 239) (b := 49) (x := 37) (y := 3) wf (by decide +kernel) (by decide +kernel) (d239 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 229) (c := .gt) (a := 239) (b := 49) (x := 52) (y := 4) wf (by decide +kernel) (by decide +kernel) (d239 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 251 := dV h 251 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 234) (c := .gt) (a := 239) (b := 49) (x := 251) (y := 5) wf (by decide +kernel) (by decide +kernel) (d239 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 49 := dV h 49 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 235) (c := .gt) (a := 239) (b := 49) (x := 49) (y := 21) wf (by decide +kernel) (by decide +kernel) (d239 s u) (dU s u 49 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 21 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 11 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 11 6 Valid next := judged

#print axioms verdict
