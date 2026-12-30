import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract caster_wheel_shimmy_align, SHA-256 55e03cf84c787e38e8921f18e8127e7956eb05b9c7a21d6af671805e1a9e37ef. `s j` are the states, `u k` the inputs:
(s 0) gamma_sw
(s 1) omega_sw
(s 2) caster_aligned
(s 3) gamma_err
(s 4) F_perp
(s 5) F_par
(s 6) tau_align
(s 7) P_diss
(s 8) invalid
(u 0) I_sw
(u 1) l_trail
(u 2) d_lat
(u 3) beta_sw
(u 4) gam_tol
(u 5) dt
(u 6) F_tow
(u 7) F_lat
-/

/-- K_sw -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 1) * (u 6)) - ((u 2) * (u 7)))
/-- tau_0 -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 1) * (u 7)) + ((u 2) * (u 6)))
/-- r_om -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((((c1 s u) - ((c0 s u) * (s 0))) - (((u 3) + ((u 5) * (c0 s u))) * (s 1))) / (((u 0) + ((u 5) * (u 3))) + (((u 5) ^ 2) * (c0 s u))))
/-- om_next -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c2 s u)))
/-- r_gam -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- gam_next -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (c4 s u)))
/-- Fp_w -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((u 7) - ((u 6) * (c5 s u)))
/-- Fl_w -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((u 6) + ((u 7) * (c5 s u)))
/-- tau_a -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (((u 1) * (c6 s u)) + ((u 2) * (c7 s u)))
/-- g_err_n -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((c5 s u) - ((c1 s u) / (c0 s u)))
/-- next.gamma_sw -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (c4 s u)))
/-- next.omega_sw -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c2 s u)))
/-- next.gamma_err -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.F_perp -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.F_par -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.tau_align -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.P_diss -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((u 3) * ((c3 s u) ^ 2))
/-- next.caster_aligned -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (sel ((abs (c12 s u)) ≤ (u 4)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-7/20:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (7/20:ℝ)) ∧ ((-15:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (15:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/20:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/100:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/20:ℝ)) ∧ ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (3/200:ℝ)) ∧ ((1/2000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (2:ℝ)) ∧ ((1/100:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (3/25:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/100:ℝ)) ∧ ((1/2:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (50:ℝ)) ∧ ((-15:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (15:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 8)) ∧ ((s 8) ≤ (0:ℝ)) ∧ ((u 2) ≤ ((3/10:ℝ) * (u 1))) ∧ ((((1/5:ℝ) * (u 1)) * (u 6)) ≤ (c0 s u)) ∧ ((c0 s u) ≤ (((9/5:ℝ) * (u 1)) * (u 6))) ∧ ((((4:ℝ) * ((u 5) ^ 2)) * (((u 1) * (u 6)) + ((u 2) * (u 7)))) ≤ (u 0)) ∧ ((((4:ℝ) * ((u 5) ^ 2)) * (((u 1) * (u 6)) - ((u 2) * (u 7)))) ≤ (u 0)) ∧ ((-7/20:ℝ) ≤ (((4:ℝ) * (u 5)) * (c4 s u)))
def Requires1 (s u : ℕ → ℝ) : Prop := ((((4:ℝ) * (u 5)) * (c4 s u)) ≤ (7/20:ℝ)) ∧ (((-(u 5)) * (c4 s u)) ≤ ((s 0) - (-7/20:ℝ))) ∧ (((u 5) * (c4 s u)) ≤ ((7/20:ℝ) - (s 0))) ∧ ((-15:ℝ) ≤ (((4:ℝ) * (u 5)) * (c2 s u))) ∧ ((((4:ℝ) * (u 5)) * (c2 s u)) ≤ (15:ℝ)) ∧ (((-(u 5)) * (c2 s u)) ≤ ((s 1) - (-15:ℝ))) ∧ (((u 5) * (c2 s u)) ≤ ((15:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c10 s u), (c11 s u), (c17 s u), (c12 s u), (c13 s u), (c14 s u), (c15 s u), (c16 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨9, 8, [
    .bin .mul 10 16,
    .bin .mul 11 15,
    .bin .add 17 18,
    .bin .mul 10 15,
    .bin .mul 11 16,
    .bin .sub 20 21,
    .bin .mul 0 22,
    .bin .sub 19 23,
    .bin .mul 14 22,
    .bin .add 12 25,
    .bin .mul 1 26,
    .bin .sub 24 27,
    .bin .mul 12 14,
    .bin .add 9 29,
    .bin .mul 14 14,
    .bin .mul 22 31,
    .bin .add 30 32,
    .una .rcp 33,
    .bin .mul 28 34,
    .bin .mul 14 35,
    .bin .add 1 36,
    .bin .mul 14 37,
    .bin .add 0 38,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fd6666666666666 (7) 20,
    .lit 0xbfd6666666666666 (-7) 20,
    .bin .sub 42 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 43 44 40 44,
    .bin .sub 40 45,
    .bin .sub 0 41,
    .ite .gt 47 44 44 46,
    .lit 0x402e000000000000 (15) 1,
    .lit 0xc02e000000000000 (-15) 1,
    .bin .sub 50 1,
    .ite .gt 51 44 40 44,
    .bin .sub 40 52,
    .bin .sub 1 49,
    .ite .gt 54 44 44 53,
    .ite .gt 48 44 55 44,
    .una .neg 2,
    .ite .gt 57 44 40 44,
    .bin .sub 40 58,
    .bin .sub 2 40,
    .ite .gt 60 44 44 59,
    .ite .gt 56 44 61 44,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 63 9,
    .ite .gt 64 44 40 44,
    .bin .sub 40 65,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 9 67,
    .ite .gt 68 44 44 66,
    .ite .gt 62 44 69 44,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 71 10,
    .ite .gt 72 44 40 44,
    .bin .sub 40 73,
    .bin .sub 10 67,
    .ite .gt 75 44 44 74,
    .ite .gt 70 44 76 44,
    .una .neg 11,
    .ite .gt 78 44 40 44,
    .bin .sub 40 79,
    .lit 0x3f8eb851eb851eb8 (3) 200,
    .bin .sub 11 81,
    .ite .gt 82 44 44 80,
    .ite .gt 77 44 83 44,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 85 12,
    .ite .gt 86 44 40 44,
    .bin .sub 40 87,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 12 89,
    .ite .gt 90 44 44 88,
    .ite .gt 84 44 91 44,
    .bin .sub 71 13,
    .ite .gt 93 44 40 44,
    .bin .sub 40 94,
    .lit 0x3fbeb851eb851eb8 (3) 25,
    .bin .sub 13 96,
    .ite .gt 97 44 44 95,
    .ite .gt 92 44 98 44,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 100 14,
    .ite .gt 101 44 40 44,
    .bin .sub 40 102,
    .bin .sub 14 71,
    .ite .gt 104 44 44 103,
    .ite .gt 99 44 105 44,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 107 15,
    .ite .gt 108 44 40 44,
    .bin .sub 40 109,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 15 111,
    .ite .gt 112 44 44 110,
    .ite .gt 106 44 113 44,
    .bin .sub 50 16,
    .ite .gt 115 44 40 44,
    .bin .sub 40 116,
    .bin .sub 16 49,
    .ite .gt 118 44 44 117,
    .ite .gt 114 44 119 44,
    .lit 0x3fd3333333333333 (3) 10,
    .bin .mul 10 121,
    .bin .sub 11 122,
    .ite .gt 123 44 44 120,
    .lit 0x3fc999999999999a (1) 5,
    .bin .mul 10 125,
    .bin .mul 15 126,
    .bin .sub 127 22,
    .ite .gt 128 44 40 44,
    .bin .sub 40 129,
    .lit 0x3ffccccccccccccd (9) 5,
    .bin .mul 10 131,
    .bin .mul 15 132,
    .bin .sub 22 133,
    .ite .gt 134 44 44 130,
    .ite .gt 124 44 135 44,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 31 137,
    .bin .add 20 21,
    .bin .mul 138 139,
    .bin .sub 140 9,
    .ite .gt 141 44 40 44,
    .bin .sub 40 142,
    .bin .mul 22 138,
    .bin .sub 144 9,
    .ite .gt 145 44 44 143,
    .ite .gt 136 44 146 44,
    .bin .mul 14 137,
    .bin .mul 37 148,
    .bin .sub 42 149,
    .bin .sub 149 41,
    .ite .gt 151 44 40 44,
    .bin .sub 40 152,
    .ite .gt 150 44 44 153,
    .una .neg 14,
    .bin .mul 37 155,
    .bin .sub 0 42,
    .bin .sub 156 157,
    .ite .gt 158 44 40 44,
    .bin .sub 40 159,
    .ite .gt 154 44 160 44,
    .bin .sub 41 0,
    .bin .sub 38 162,
    .ite .gt 163 44 40 44,
    .bin .sub 40 164,
    .ite .gt 161 44 165 44,
    .ite .gt 147 44 166 44,
    .bin .mul 35 148,
    .bin .sub 50 168,
    .bin .sub 168 49,
    .ite .gt 170 44 40 44,
    .bin .sub 40 171,
    .ite .gt 169 44 44 172,
    .bin .mul 35 155,
    .bin .sub 1 50,
    .bin .sub 174 175,
    .ite .gt 176 44 40 44,
    .bin .sub 40 177,
    .ite .gt 173 44 178 44,
    .bin .sub 49 1,
    .bin .sub 36 180,
    .ite .gt 181 44 40 44,
    .bin .sub 40 182,
    .ite .gt 179 44 183 44,
    .ite .gt 167 44 184 44,
    .una .abs 0,
    .una .abs 1,
    .bin .add 186 187,
    .una .abs 2,
    .bin .add 188 189,
    .una .abs 8,
    .bin .add 190 191,
    .una .abs 9,
    .bin .add 192 193,
    .una .abs 10,
    .bin .add 194 195,
    .una .abs 11,
    .bin .add 196 197,
    .una .abs 12,
    .bin .add 198 199,
    .una .abs 13,
    .bin .add 200 201,
    .una .abs 14,
    .bin .add 202 203,
    .una .abs 15,
    .bin .add 204 205,
    .una .abs 16,
    .bin .add 206 207,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 209 208,
    .ite .gt 210 44 40 44,
    .una .neg 8,
    .ite .gt 212 44 44 211,
    .ite .gt 8 44 44 213,
    .ite .gt 214 44 185 44,
    .ite .gt 215 44 39 0,
    .ite .gt 215 44 37 1,
    .una .rcp 22,
    .bin .mul 19 218,
    .bin .sub 39 219,
    .una .abs 220,
    .bin .sub 221 13,
    .ite .gt 222 44 2 40,
    .ite .gt 215 44 223 2,
    .ite .gt 215 44 220 3,
    .bin .mul 15 39,
    .bin .sub 16 226,
    .ite .gt 215 44 227 4,
    .bin .mul 16 39,
    .bin .add 15 229,
    .ite .gt 215 44 230 5,
    .bin .mul 10 227,
    .bin .mul 11 230,
    .bin .add 232 233,
    .ite .gt 215 44 234 6,
    .bin .mul 37 37,
    .bin .mul 12 236,
    .ite .gt 215 44 237 7,
    .ite .gt 215 44 44 40,
    .lit 0xbfd6666666666666 (-3152519739159347) 9007199254740992,
    .lit 0x3fd6666666666666 (3152519739159347) 9007199254740992,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [216, 217, 224, 225, 228, 231, 235, 238, 239], [⟨.ge, 0, 240⟩, ⟨.le, 0, 241⟩, ⟨.ge, 1, 50⟩, ⟨.le, 1, 49⟩, ⟨.ge, 2, 44⟩, ⟨.le, 2, 40⟩, ⟨.ge, 8, 44⟩, ⟨.le, 8, 44⟩, ⟨.ge, 9, 242⟩, ⟨.le, 9, 243⟩, ⟨.ge, 10, 244⟩, ⟨.le, 10, 243⟩, ⟨.ge, 11, 44⟩, ⟨.le, 11, 245⟩, ⟨.ge, 12, 246⟩, ⟨.le, 12, 89⟩, ⟨.ge, 13, 244⟩, ⟨.le, 13, 247⟩, ⟨.ge, 14, 248⟩, ⟨.le, 14, 244⟩, ⟨.ge, 15, 107⟩, ⟨.le, 15, 111⟩, ⟨.ge, 16, 50⟩, ⟨.le, 16, 49⟩]⟩

def B0 : List Node := [.bin .mul 10 16, .bin .mul 11 15, .bin .add 17 18, .bin .mul 10 15, .bin .mul 11 16, .bin .sub 20 21, .bin .mul 0 22, .bin .sub 19 23, .bin .mul 14 22, .bin .add 12 25, .bin .mul 1 26, .bin .sub 24 27, .bin .mul 12 14, .bin .add 9 29, .bin .mul 14 14, .bin .mul 22 31, .bin .add 30 32, .una .rcp 33, .bin .mul 28 34, .bin .mul 14 35, .bin .add 1 36, .bin .mul 14 37, .bin .add 0 38, .lit 0x3ff0000000000000 (1) 1, .lit 0x3fd6666666666666 (7) 20]
def B1 : List Node := [.lit 0xbfd6666666666666 (-7) 20, .bin .sub 42 0, .lit 0x0000000000000000 (0) 1, .ite .gt 43 44 40 44, .bin .sub 40 45, .bin .sub 0 41, .ite .gt 47 44 44 46, .lit 0x402e000000000000 (15) 1, .lit 0xc02e000000000000 (-15) 1, .bin .sub 50 1, .ite .gt 51 44 40 44, .bin .sub 40 52, .bin .sub 1 49, .ite .gt 54 44 44 53, .ite .gt 48 44 55 44, .una .neg 2, .ite .gt 57 44 40 44, .bin .sub 40 58, .bin .sub 2 40, .ite .gt 60 44 44 59, .ite .gt 56 44 61 44, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 63 9, .ite .gt 64 44 40 44, .bin .sub 40 65]
def B2 : List Node := [.lit 0x3fa999999999999a (1) 20, .bin .sub 9 67, .ite .gt 68 44 44 66, .ite .gt 62 44 69 44, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 71 10, .ite .gt 72 44 40 44, .bin .sub 40 73, .bin .sub 10 67, .ite .gt 75 44 44 74, .ite .gt 70 44 76 44, .una .neg 11, .ite .gt 78 44 40 44, .bin .sub 40 79, .lit 0x3f8eb851eb851eb8 (3) 200, .bin .sub 11 81, .ite .gt 82 44 44 80, .ite .gt 77 44 83 44, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 85 12, .ite .gt 86 44 40 44, .bin .sub 40 87, .lit 0x4000000000000000 (2) 1, .bin .sub 12 89, .ite .gt 90 44 44 88]
def B3 : List Node := [.ite .gt 84 44 91 44, .bin .sub 71 13, .ite .gt 93 44 40 44, .bin .sub 40 94, .lit 0x3fbeb851eb851eb8 (3) 25, .bin .sub 13 96, .ite .gt 97 44 44 95, .ite .gt 92 44 98 44, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 100 14, .ite .gt 101 44 40 44, .bin .sub 40 102, .bin .sub 14 71, .ite .gt 104 44 44 103, .ite .gt 99 44 105 44, .lit 0x3fe0000000000000 (1) 2, .bin .sub 107 15, .ite .gt 108 44 40 44, .bin .sub 40 109, .lit 0x4049000000000000 (50) 1, .bin .sub 15 111, .ite .gt 112 44 44 110, .ite .gt 106 44 113 44, .bin .sub 50 16, .ite .gt 115 44 40 44]
def B4 : List Node := [.bin .sub 40 116, .bin .sub 16 49, .ite .gt 118 44 44 117, .ite .gt 114 44 119 44, .lit 0x3fd3333333333333 (3) 10, .bin .mul 10 121, .bin .sub 11 122, .ite .gt 123 44 44 120, .lit 0x3fc999999999999a (1) 5, .bin .mul 10 125, .bin .mul 15 126, .bin .sub 127 22, .ite .gt 128 44 40 44, .bin .sub 40 129, .lit 0x3ffccccccccccccd (9) 5, .bin .mul 10 131, .bin .mul 15 132, .bin .sub 22 133, .ite .gt 134 44 44 130, .ite .gt 124 44 135 44, .lit 0x4010000000000000 (4) 1, .bin .mul 31 137, .bin .add 20 21, .bin .mul 138 139, .bin .sub 140 9]
def B5 : List Node := [.ite .gt 141 44 40 44, .bin .sub 40 142, .bin .mul 22 138, .bin .sub 144 9, .ite .gt 145 44 44 143, .ite .gt 136 44 146 44, .bin .mul 14 137, .bin .mul 37 148, .bin .sub 42 149, .bin .sub 149 41, .ite .gt 151 44 40 44, .bin .sub 40 152, .ite .gt 150 44 44 153, .una .neg 14, .bin .mul 37 155, .bin .sub 0 42, .bin .sub 156 157, .ite .gt 158 44 40 44, .bin .sub 40 159, .ite .gt 154 44 160 44, .bin .sub 41 0, .bin .sub 38 162, .ite .gt 163 44 40 44, .bin .sub 40 164, .ite .gt 161 44 165 44]
def B6 : List Node := [.ite .gt 147 44 166 44, .bin .mul 35 148, .bin .sub 50 168, .bin .sub 168 49, .ite .gt 170 44 40 44, .bin .sub 40 171, .ite .gt 169 44 44 172, .bin .mul 35 155, .bin .sub 1 50, .bin .sub 174 175, .ite .gt 176 44 40 44, .bin .sub 40 177, .ite .gt 173 44 178 44, .bin .sub 49 1, .bin .sub 36 180, .ite .gt 181 44 40 44, .bin .sub 40 182, .ite .gt 179 44 183 44, .ite .gt 167 44 184 44, .una .abs 0, .una .abs 1, .bin .add 186 187, .una .abs 2, .bin .add 188 189, .una .abs 8]
def B7 : List Node := [.bin .add 190 191, .una .abs 9, .bin .add 192 193, .una .abs 10, .bin .add 194 195, .una .abs 11, .bin .add 196 197, .una .abs 12, .bin .add 198 199, .una .abs 13, .bin .add 200 201, .una .abs 14, .bin .add 202 203, .una .abs 15, .bin .add 204 205, .una .abs 16, .bin .add 206 207, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 209 208, .ite .gt 210 44 40 44, .una .neg 8, .ite .gt 212 44 44 211, .ite .gt 8 44 44 213, .ite .gt 214 44 185 44, .ite .gt 215 44 39 0]
def B8 : List Node := [.ite .gt 215 44 37 1, .una .rcp 22, .bin .mul 19 218, .bin .sub 39 219, .una .abs 220, .bin .sub 221 13, .ite .gt 222 44 2 40, .ite .gt 215 44 223 2, .ite .gt 215 44 220 3, .bin .mul 15 39, .bin .sub 16 226, .ite .gt 215 44 227 4, .bin .mul 16 39, .bin .add 15 229, .ite .gt 215 44 230 5, .bin .mul 10 227, .bin .mul 11 230, .bin .add 232 233, .ite .gt 215 44 234 6, .bin .mul 37 37, .bin .mul 12 236, .ite .gt 215 44 237 7, .ite .gt 215 44 44 40, .lit 0xbfd6666666666666 (-3152519739159347) 9007199254740992, .lit 0x3fd6666666666666 (3152519739159347) 9007199254740992]
def B9 : List Node := [.lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
  state : ∀ k < 9, f k = s k
  input : ∀ k < 8, f (9 + k) = u k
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
theorem k8 (E : Eqs s u f) : Rows f B8 217 ∧ Rows f T9 242 := rows_append B8 T9 217 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 242 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 17 = f 10 * f 16 ∧ f 18 = f 11 * f 15 ∧ f 19 = f 17 + f 18 ∧ f 20 = f 10 * f 15 ∧ f 21 = f 11 * f 16 ∧ f 22 = f 20 - f 21 ∧ f 23 = f 0 * f 22 ∧ f 24 = f 19 - f 23 ∧ f 25 = f 14 * f 22 ∧ f 26 = f 12 + f 25 ∧ f 27 = f 1 * f 26 ∧ f 28 = f 24 - f 27 ∧ f 29 = f 12 * f 14 ∧ f 30 = f 9 + f 29 ∧ f 31 = f 14 * f 14 ∧ f 32 = f 22 * f 31 ∧ f 33 = f 30 + f 32 ∧ f 34 = (f 33)⁻¹ ∧ f 35 = f 28 * f 34 ∧ f 36 = f 14 * f 35 ∧ f 37 = f 1 + f 36 ∧ f 38 = f 14 * f 37 ∧ f 39 = f 0 + f 38 ∧ f 40 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 41 = (((7) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 10 * f 16 := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 11 * f 15 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = f 17 + f 18 := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 10 * f 15 := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 11 * f 16 := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 20 - f 21 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 0 * f 22 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 19 - f 23 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 14 * f 22 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 12 + f 25 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 1 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 24 - f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 12 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 9 + f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 14 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 22 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 30 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 33)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 28 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 14 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 1 + f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 14 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 0 + f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (((7) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = (((-7) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 43 = f 42 - f 0 ∧ f 44 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = sel (f 44 < f 43) (f 40) (f 44) ∧ f 46 = f 40 - f 45 ∧ f 47 = f 0 - f 41 ∧ f 48 = sel (f 44 < f 47) (f 44) (f 46) ∧ f 49 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = (((-15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = f 50 - f 1 ∧ f 52 = sel (f 44 < f 51) (f 40) (f 44) ∧ f 53 = f 40 - f 52 ∧ f 54 = f 1 - f 49 ∧ f 55 = sel (f 44 < f 54) (f 44) (f 53) ∧ f 56 = sel (f 44 < f 48) (f 55) (f 44) ∧ f 57 = -f 2 ∧ f 58 = sel (f 44 < f 57) (f 40) (f 44) ∧ f 59 = f 40 - f 58 ∧ f 60 = f 2 - f 40 ∧ f 61 = sel (f 44 < f 60) (f 44) (f 59) ∧ f 62 = sel (f 44 < f 56) (f 61) (f 44) ∧ f 63 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 64 = f 63 - f 9 ∧ f 65 = sel (f 44 < f 64) (f 40) (f 44) ∧ f 66 = f 40 - f 65 ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = (((-7) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 42 - f 0 := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 44 < f 43) (f 40) (f 44) := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 40 - f 45 := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 0 - f 41 := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 44 < f 47) (f 44) (f 46) := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((-15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 50 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 44 < f 51) (f 40) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 40 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 44 < f 54) (f 44) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 44 < f 48) (f 55) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 44 < f 57) (f 40) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 40 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 2 - f 40 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 44 < f 60) (f 44) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 44 < f 56) (f 61) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 63 - f 9 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 44 < f 64) (f 40) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 40 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 68 = f 9 - f 67 ∧ f 69 = sel (f 44 < f 68) (f 44) (f 66) ∧ f 70 = sel (f 44 < f 62) (f 69) (f 44) ∧ f 71 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 72 = f 71 - f 10 ∧ f 73 = sel (f 44 < f 72) (f 40) (f 44) ∧ f 74 = f 40 - f 73 ∧ f 75 = f 10 - f 67 ∧ f 76 = sel (f 44 < f 75) (f 44) (f 74) ∧ f 77 = sel (f 44 < f 70) (f 76) (f 44) ∧ f 78 = -f 11 ∧ f 79 = sel (f 44 < f 78) (f 40) (f 44) ∧ f 80 = f 40 - f 79 ∧ f 81 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 82 = f 11 - f 81 ∧ f 83 = sel (f 44 < f 82) (f 44) (f 80) ∧ f 84 = sel (f 44 < f 77) (f 83) (f 44) ∧ f 85 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 86 = f 85 - f 12 ∧ f 87 = sel (f 44 < f 86) (f 40) (f 44) ∧ f 88 = f 40 - f 87 ∧ f 89 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 90 = f 12 - f 89 ∧ f 91 = sel (f 44 < f 90) (f 44) (f 88) ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = f 9 - f 67 := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 44 < f 68) (f 44) (f 66) := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 44 < f 62) (f 69) (f 44) := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 71 - f 10 := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 44 < f 72) (f 40) (f 44) := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 40 - f 73 := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 10 - f 67 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 44 < f 75) (f 44) (f 74) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 44 < f 70) (f 76) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = -f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 44 < f 78) (f 40) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 40 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 11 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 44 < f 82) (f 44) (f 80) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 44 < f 77) (f 83) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 85 - f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 44 < f 86) (f 40) (f 44) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 40 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 12 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 44 < f 90) (f 44) (f 88) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = sel (f 44 < f 84) (f 91) (f 44) ∧ f 93 = f 71 - f 13 ∧ f 94 = sel (f 44 < f 93) (f 40) (f 44) ∧ f 95 = f 40 - f 94 ∧ f 96 = (((3) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 97 = f 13 - f 96 ∧ f 98 = sel (f 44 < f 97) (f 44) (f 95) ∧ f 99 = sel (f 44 < f 92) (f 98) (f 44) ∧ f 100 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 101 = f 100 - f 14 ∧ f 102 = sel (f 44 < f 101) (f 40) (f 44) ∧ f 103 = f 40 - f 102 ∧ f 104 = f 14 - f 71 ∧ f 105 = sel (f 44 < f 104) (f 44) (f 103) ∧ f 106 = sel (f 44 < f 99) (f 105) (f 44) ∧ f 107 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 108 = f 107 - f 15 ∧ f 109 = sel (f 44 < f 108) (f 40) (f 44) ∧ f 110 = f 40 - f 109 ∧ f 111 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 112 = f 15 - f 111 ∧ f 113 = sel (f 44 < f 112) (f 44) (f 110) ∧ f 114 = sel (f 44 < f 106) (f 113) (f 44) ∧ f 115 = f 50 - f 16 ∧ f 116 = sel (f 44 < f 115) (f 40) (f 44) ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 44 < f 84) (f 91) (f 44) := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = f 71 - f 13 := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 44 < f 93) (f 40) (f 44) := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 40 - f 94 := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((3) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 13 - f 96 := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 44 < f 97) (f 44) (f 95) := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 44 < f 92) (f 98) (f 44) := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 100 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 44 < f 101) (f 40) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 40 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 14 - f 71 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 44 < f 104) (f 44) (f 103) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 44 < f 99) (f 105) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 107 - f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 44 < f 108) (f 40) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 40 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 15 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 44 < f 112) (f 44) (f 110) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 44 < f 106) (f 113) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 50 - f 16 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 44 < f 115) (f 40) (f 44) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = f 40 - f 116 ∧ f 118 = f 16 - f 49 ∧ f 119 = sel (f 44 < f 118) (f 44) (f 117) ∧ f 120 = sel (f 44 < f 114) (f 119) (f 44) ∧ f 121 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 122 = f 10 * f 121 ∧ f 123 = f 11 - f 122 ∧ f 124 = sel (f 44 < f 123) (f 44) (f 120) ∧ f 125 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 126 = f 10 * f 125 ∧ f 127 = f 15 * f 126 ∧ f 128 = f 127 - f 22 ∧ f 129 = sel (f 44 < f 128) (f 40) (f 44) ∧ f 130 = f 40 - f 129 ∧ f 131 = (((9) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 132 = f 10 * f 131 ∧ f 133 = f 15 * f 132 ∧ f 134 = f 22 - f 133 ∧ f 135 = sel (f 44 < f 134) (f 44) (f 130) ∧ f 136 = sel (f 44 < f 124) (f 135) (f 44) ∧ f 137 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 138 = f 31 * f 137 ∧ f 139 = f 20 + f 21 ∧ f 140 = f 138 * f 139 ∧ f 141 = f 140 - f 9 ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = f 40 - f 116 := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = f 16 - f 49 := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 44 < f 118) (f 44) (f 117) := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 44 < f 114) (f 119) (f 44) := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 10 * f 121 := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 11 - f 122 := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 44 < f 123) (f 44) (f 120) := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 10 * f 125 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 15 * f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 127 - f 22 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 44 < f 128) (f 40) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 40 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((9) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 10 * f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 15 * f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 22 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 44 < f 134) (f 44) (f 130) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 44 < f 124) (f 135) (f 44) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 31 * f 137 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 20 + f 21 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 138 * f 139 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 140 - f 9 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = sel (f 44 < f 141) (f 40) (f 44) ∧ f 143 = f 40 - f 142 ∧ f 144 = f 22 * f 138 ∧ f 145 = f 144 - f 9 ∧ f 146 = sel (f 44 < f 145) (f 44) (f 143) ∧ f 147 = sel (f 44 < f 136) (f 146) (f 44) ∧ f 148 = f 14 * f 137 ∧ f 149 = f 37 * f 148 ∧ f 150 = f 42 - f 149 ∧ f 151 = f 149 - f 41 ∧ f 152 = sel (f 44 < f 151) (f 40) (f 44) ∧ f 153 = f 40 - f 152 ∧ f 154 = sel (f 44 < f 150) (f 44) (f 153) ∧ f 155 = -f 14 ∧ f 156 = f 37 * f 155 ∧ f 157 = f 0 - f 42 ∧ f 158 = f 156 - f 157 ∧ f 159 = sel (f 44 < f 158) (f 40) (f 44) ∧ f 160 = f 40 - f 159 ∧ f 161 = sel (f 44 < f 154) (f 160) (f 44) ∧ f 162 = f 41 - f 0 ∧ f 163 = f 38 - f 162 ∧ f 164 = sel (f 44 < f 163) (f 40) (f 44) ∧ f 165 = f 40 - f 164 ∧ f 166 = sel (f 44 < f 161) (f 165) (f 44) ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 44 < f 141) (f 40) (f 44) := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = f 40 - f 142 := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = f 22 * f 138 := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 144 - f 9 := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 44 < f 145) (f 44) (f 143) := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 44 < f 136) (f 146) (f 44) := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 14 * f 137 := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 37 * f 148 := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 42 - f 149 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 149 - f 41 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 44 < f 151) (f 40) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 40 - f 152 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 44 < f 150) (f 44) (f 153) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = -f 14 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 37 * f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 0 - f 42 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 156 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 44 < f 158) (f 40) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 40 - f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 44 < f 154) (f 160) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 41 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 38 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 44 < f 163) (f 40) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 40 - f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 44 < f 161) (f 165) (f 44) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = sel (f 44 < f 147) (f 166) (f 44) ∧ f 168 = f 35 * f 148 ∧ f 169 = f 50 - f 168 ∧ f 170 = f 168 - f 49 ∧ f 171 = sel (f 44 < f 170) (f 40) (f 44) ∧ f 172 = f 40 - f 171 ∧ f 173 = sel (f 44 < f 169) (f 44) (f 172) ∧ f 174 = f 35 * f 155 ∧ f 175 = f 1 - f 50 ∧ f 176 = f 174 - f 175 ∧ f 177 = sel (f 44 < f 176) (f 40) (f 44) ∧ f 178 = f 40 - f 177 ∧ f 179 = sel (f 44 < f 173) (f 178) (f 44) ∧ f 180 = f 49 - f 1 ∧ f 181 = f 36 - f 180 ∧ f 182 = sel (f 44 < f 181) (f 40) (f 44) ∧ f 183 = f 40 - f 182 ∧ f 184 = sel (f 44 < f 179) (f 183) (f 44) ∧ f 185 = sel (f 44 < f 167) (f 184) (f 44) ∧ f 186 = |f 0| ∧ f 187 = |f 1| ∧ f 188 = f 186 + f 187 ∧ f 189 = |f 2| ∧ f 190 = f 188 + f 189 ∧ f 191 = |f 8| ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 44 < f 147) (f 166) (f 44) := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 35 * f 148 := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = f 50 - f 168 := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 168 - f 49 := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 44 < f 170) (f 40) (f 44) := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 40 - f 171 := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 44 < f 169) (f 44) (f 172) := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 35 * f 155 := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 1 - f 50 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 - f 175 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 44 < f 176) (f 40) (f 44) := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 40 - f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 44 < f 173) (f 178) (f 44) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 49 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 36 - f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 44 < f 181) (f 40) (f 44) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 40 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 44 < f 179) (f 183) (f 44) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 44 < f 167) (f 184) (f 44) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = |f 0| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = |f 1| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 186 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 2| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = f 190 + f 191 ∧ f 193 = |f 9| ∧ f 194 = f 192 + f 193 ∧ f 195 = |f 10| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 11| ∧ f 198 = f 196 + f 197 ∧ f 199 = |f 12| ∧ f 200 = f 198 + f 199 ∧ f 201 = |f 13| ∧ f 202 = f 200 + f 201 ∧ f 203 = |f 14| ∧ f 204 = f 202 + f 203 ∧ f 205 = |f 15| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 16| ∧ f 208 = f 206 + f 207 ∧ f 209 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 210 = f 209 - f 208 ∧ f 211 = sel (f 44 < f 210) (f 40) (f 44) ∧ f 212 = -f 8 ∧ f 213 = sel (f 44 < f 212) (f 44) (f 211) ∧ f 214 = sel (f 44 < f 8) (f 44) (f 213) ∧ f 215 = sel (f 44 < f 214) (f 185) (f 44) ∧ f 216 = sel (f 44 < f 215) (f 39) (f 0) ∧ True := (k7 E).1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = |f 9| := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 10| := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 11| := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 12| := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 13| := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 14| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 15| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 16| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 209 - f 208 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 44 < f 210) (f 40) (f 44) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = -f 8 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = sel (f 44 < f 212) (f 44) (f 211) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = sel (f 44 < f 8) (f 44) (f 213) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 44 < f 214) (f 185) (f 44) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = sel (f 44 < f 215) (f 39) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 217 = sel (f 44 < f 215) (f 37) (f 1) ∧ f 218 = (f 22)⁻¹ ∧ f 219 = f 19 * f 218 ∧ f 220 = f 39 - f 219 ∧ f 221 = |f 220| ∧ f 222 = f 221 - f 13 ∧ f 223 = sel (f 44 < f 222) (f 2) (f 40) ∧ f 224 = sel (f 44 < f 215) (f 223) (f 2) ∧ f 225 = sel (f 44 < f 215) (f 220) (f 3) ∧ f 226 = f 15 * f 39 ∧ f 227 = f 16 - f 226 ∧ f 228 = sel (f 44 < f 215) (f 227) (f 4) ∧ f 229 = f 16 * f 39 ∧ f 230 = f 15 + f 229 ∧ f 231 = sel (f 44 < f 215) (f 230) (f 5) ∧ f 232 = f 10 * f 227 ∧ f 233 = f 11 * f 230 ∧ f 234 = f 232 + f 233 ∧ f 235 = sel (f 44 < f 215) (f 234) (f 6) ∧ f 236 = f 37 * f 37 ∧ f 237 = f 12 * f 236 ∧ f 238 = sel (f 44 < f 215) (f 237) (f 7) ∧ f 239 = sel (f 44 < f 215) (f 44) (f 40) ∧ f 240 = (((-3152519739159347) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 241 = (((3152519739159347) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ True := (k8 E).1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 44 < f 215) (f 37) (f 1) := (S8 E).1
theorem r218 (E : Eqs s u f) : f 218 = (f 22)⁻¹ := (S8 E).2.1
theorem r219 (E : Eqs s u f) : f 219 = f 19 * f 218 := (S8 E).2.2.1
theorem r220 (E : Eqs s u f) : f 220 = f 39 - f 219 := (S8 E).2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = |f 220| := (S8 E).2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = f 221 - f 13 := (S8 E).2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 44 < f 222) (f 2) (f 40) := (S8 E).2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 44 < f 215) (f 223) (f 2) := (S8 E).2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 44 < f 215) (f 220) (f 3) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 15 * f 39 := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 16 - f 226 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = sel (f 44 < f 215) (f 227) (f 4) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 16 * f 39 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 15 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = sel (f 44 < f 215) (f 230) (f 5) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = f 10 * f 227 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 11 * f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = f 232 + f 233 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = sel (f 44 < f 215) (f 234) (f 6) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = f 37 * f 37 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 12 * f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = sel (f 44 < f 215) (f 237) (f 7) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = sel (f 44 < f 215) (f 44) (f 40) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = (((-3152519739159347) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = (((3152519739159347) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 242 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 243 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 244 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 245 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 246 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 247 = (((1080863910568919) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 248 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a9 E
theorem r242 (E : Eqs s u f) : f 242 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S9 E).1
theorem r243 (E : Eqs s u f) : f 243 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.1
theorem r244 (E : Eqs s u f) : f 244 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S9 E).2.2.1
theorem r245 (E : Eqs s u f) : f 245 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.1
theorem r246 (E : Eqs s u f) : f 246 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S9 E).2.2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = (((1080863910568919) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.1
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
theorem n40 (E : Eqs s u f) : f 40 = (1:ℝ) := lit_of (r40 E) (by norm_num)
theorem n41 (E : Eqs s u f) : f 41 = (7/20:ℝ) := lit_of (r41 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (-7/20:ℝ) := lit_of (r42 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (0:ℝ) := lit_of (r44 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (15:ℝ) := lit_of (r49 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (-15:ℝ) := lit_of (r50 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (1/10000:ℝ) := lit_of (r63 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (1/20:ℝ) := lit_of (r67 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (1/100:ℝ) := lit_of (r71 E) (by norm_num)
theorem n81 (E : Eqs s u f) : f 81 = (3/200:ℝ) := lit_of (r81 E) (by norm_num)
theorem n85 (E : Eqs s u f) : f 85 = (1/2000:ℝ) := lit_of (r85 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (2:ℝ) := lit_of (r89 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (3/25:ℝ) := lit_of (r96 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (1/100000:ℝ) := lit_of (r100 E) (by norm_num)
theorem n107 (E : Eqs s u f) : f 107 = (1/2:ℝ) := lit_of (r107 E) (by norm_num)
theorem n111 (E : Eqs s u f) : f 111 = (50:ℝ) := lit_of (r111 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (3/10:ℝ) := lit_of (r121 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (1/5:ℝ) := lit_of (r125 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (9/5:ℝ) := lit_of (r131 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (4:ℝ) := lit_of (r137 E) (by norm_num)
theorem n209 (E : Eqs s u f) : f 209 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r209 E) (by norm_num)
theorem n240 (E : Eqs s u f) : f 240 = (-3152519739159347/9007199254740992:ℝ) := lit_of (r240 E) (by norm_num)
theorem n241 (E : Eqs s u f) : f 241 = (3152519739159347/9007199254740992:ℝ) := lit_of (r241 E) (by norm_num)
theorem n242 (E : Eqs s u f) : f 242 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r242 E) (by norm_num)
theorem n243 (E : Eqs s u f) : f 243 = (3602879701896397/72057594037927936:ℝ) := lit_of (r243 E) (by norm_num)
theorem n244 (E : Eqs s u f) : f 244 = (5764607523034235/576460752303423488:ℝ) := lit_of (r244 E) (by norm_num)
theorem n245 (E : Eqs s u f) : f 245 = (1080863910568919/72057594037927936:ℝ) := lit_of (r245 E) (by norm_num)
theorem n246 (E : Eqs s u f) : f 246 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r246 E) (by norm_num)
theorem n247 (E : Eqs s u f) : f 247 = (1080863910568919/9007199254740992:ℝ) := lit_of (r247 E) (by norm_num)
theorem n248 (E : Eqs s u f) : f 248 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r248 E) (by norm_num)
def P45 (f : ℕ → ℝ) : Prop := (f 44 < f 43)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n40 E) (n44 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n40 E) (b45 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n44 E) (b46 E)
def P52 (f : ℕ → ℝ) : Prop := (f 44 < f 51)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n40 E) (n44 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n40 E) (b52 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 54) ∧ P53 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n44 E) (b53 E)
def P56 (f : ℕ → ℝ) : Prop := P48 f ∧ P55 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and (r56 E) ((gt_zero (n44 E) rfl).trans (says_pos (b48 E))) (b55 E) (n44 E)
def P58 (f : ℕ → ℝ) : Prop := (f 44 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n40 E) (n44 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n40 E) (b58 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 60) ∧ P59 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n44 E) (b59 E)
def P62 (f : ℕ → ℝ) : Prop := P56 f ∧ P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and (r62 E) ((gt_zero (n44 E) rfl).trans (says_pos (b56 E))) (b61 E) (n44 E)
def P65 (f : ℕ → ℝ) : Prop := (f 44 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n40 E) (n44 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n40 E) (b65 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 68) ∧ P66 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n44 E) (b66 E)
def P70 (f : ℕ → ℝ) : Prop := P62 f ∧ P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and (r70 E) ((gt_zero (n44 E) rfl).trans (says_pos (b62 E))) (b69 E) (n44 E)
def P73 (f : ℕ → ℝ) : Prop := (f 44 < f 72)
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_if (r73 E) (n40 E) (n44 E) Iff.rfl
def P74 (f : ℕ → ℝ) : Prop := ¬P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_not (r74 E) (n40 E) (b73 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 75) ∧ P74 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n44 E) (b74 E)
def P77 (f : ℕ → ℝ) : Prop := P70 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n44 E) rfl).trans (says_pos (b70 E))) (b76 E) (n44 E)
def P79 (f : ℕ → ℝ) : Prop := (f 44 < f 78)
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_if (r79 E) (n40 E) (n44 E) Iff.rfl
def P80 (f : ℕ → ℝ) : Prop := ¬P79 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_not (r80 E) (n40 E) (b79 E)
def P83 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 82) ∧ P80 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_and_not (r83 E) Iff.rfl (n44 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := P77 f ∧ P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and (r84 E) ((gt_zero (n44 E) rfl).trans (says_pos (b77 E))) (b83 E) (n44 E)
def P87 (f : ℕ → ℝ) : Prop := (f 44 < f 86)
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_if (r87 E) (n40 E) (n44 E) Iff.rfl
def P88 (f : ℕ → ℝ) : Prop := ¬P87 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_not (r88 E) (n40 E) (b87 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 90) ∧ P88 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n44 E) (b88 E)
def P92 (f : ℕ → ℝ) : Prop := P84 f ∧ P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and (r92 E) ((gt_zero (n44 E) rfl).trans (says_pos (b84 E))) (b91 E) (n44 E)
def P94 (f : ℕ → ℝ) : Prop := (f 44 < f 93)
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_if (r94 E) (n40 E) (n44 E) Iff.rfl
def P95 (f : ℕ → ℝ) : Prop := ¬P94 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_not (r95 E) (n40 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 97) ∧ P95 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and_not (r98 E) Iff.rfl (n44 E) (b95 E)
def P99 (f : ℕ → ℝ) : Prop := P92 f ∧ P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and (r99 E) ((gt_zero (n44 E) rfl).trans (says_pos (b92 E))) (b98 E) (n44 E)
def P102 (f : ℕ → ℝ) : Prop := (f 44 < f 101)
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_if (r102 E) (n40 E) (n44 E) Iff.rfl
def P103 (f : ℕ → ℝ) : Prop := ¬P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_not (r103 E) (n40 E) (b102 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 104) ∧ P103 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n44 E) (b103 E)
def P106 (f : ℕ → ℝ) : Prop := P99 f ∧ P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and (r106 E) ((gt_zero (n44 E) rfl).trans (says_pos (b99 E))) (b105 E) (n44 E)
def P109 (f : ℕ → ℝ) : Prop := (f 44 < f 108)
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_if (r109 E) (n40 E) (n44 E) Iff.rfl
def P110 (f : ℕ → ℝ) : Prop := ¬P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_not (r110 E) (n40 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 112) ∧ P110 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and_not (r113 E) Iff.rfl (n44 E) (b110 E)
def P114 (f : ℕ → ℝ) : Prop := P106 f ∧ P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and (r114 E) ((gt_zero (n44 E) rfl).trans (says_pos (b106 E))) (b113 E) (n44 E)
def P116 (f : ℕ → ℝ) : Prop := (f 44 < f 115)
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_if (r116 E) (n40 E) (n44 E) Iff.rfl
def P117 (f : ℕ → ℝ) : Prop := ¬P116 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_not (r117 E) (n40 E) (b116 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 118) ∧ P117 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n44 E) (b117 E)
def P120 (f : ℕ → ℝ) : Prop := P114 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n44 E) rfl).trans (says_pos (b114 E))) (b119 E) (n44 E)
def P124 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 123) ∧ P120 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and_not (r124 E) Iff.rfl (n44 E) (b120 E)
def P129 (f : ℕ → ℝ) : Prop := (f 44 < f 128)
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_if (r129 E) (n40 E) (n44 E) Iff.rfl
def P130 (f : ℕ → ℝ) : Prop := ¬P129 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_not (r130 E) (n40 E) (b129 E)
def P135 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 134) ∧ P130 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n44 E) (b130 E)
def P136 (f : ℕ → ℝ) : Prop := P124 f ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and (r136 E) ((gt_zero (n44 E) rfl).trans (says_pos (b124 E))) (b135 E) (n44 E)
def P142 (f : ℕ → ℝ) : Prop := (f 44 < f 141)
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_if (r142 E) (n40 E) (n44 E) Iff.rfl
def P143 (f : ℕ → ℝ) : Prop := ¬P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_not (r143 E) (n40 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 145) ∧ P143 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n44 E) (b143 E)
def P147 (f : ℕ → ℝ) : Prop := P136 f ∧ P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and (r147 E) ((gt_zero (n44 E) rfl).trans (says_pos (b136 E))) (b146 E) (n44 E)
def P152 (f : ℕ → ℝ) : Prop := (f 44 < f 151)
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_if (r152 E) (n40 E) (n44 E) Iff.rfl
def P153 (f : ℕ → ℝ) : Prop := ¬P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_not (r153 E) (n40 E) (b152 E)
def P154 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 150) ∧ P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and_not (r154 E) Iff.rfl (n44 E) (b153 E)
def P159 (f : ℕ → ℝ) : Prop := (f 44 < f 158)
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_if (r159 E) (n40 E) (n44 E) Iff.rfl
def P160 (f : ℕ → ℝ) : Prop := ¬P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_not (r160 E) (n40 E) (b159 E)
def P161 (f : ℕ → ℝ) : Prop := P154 f ∧ P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n44 E) rfl).trans (says_pos (b154 E))) (b160 E) (n44 E)
def P164 (f : ℕ → ℝ) : Prop := (f 44 < f 163)
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_if (r164 E) (n40 E) (n44 E) Iff.rfl
def P165 (f : ℕ → ℝ) : Prop := ¬P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_not (r165 E) (n40 E) (b164 E)
def P166 (f : ℕ → ℝ) : Prop := P161 f ∧ P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_and (r166 E) ((gt_zero (n44 E) rfl).trans (says_pos (b161 E))) (b165 E) (n44 E)
def P167 (f : ℕ → ℝ) : Prop := P147 f ∧ P166 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_and (r167 E) ((gt_zero (n44 E) rfl).trans (says_pos (b147 E))) (b166 E) (n44 E)
def P171 (f : ℕ → ℝ) : Prop := (f 44 < f 170)
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_if (r171 E) (n40 E) (n44 E) Iff.rfl
def P172 (f : ℕ → ℝ) : Prop := ¬P171 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_not (r172 E) (n40 E) (b171 E)
def P173 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 169) ∧ P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_and_not (r173 E) Iff.rfl (n44 E) (b172 E)
def P177 (f : ℕ → ℝ) : Prop := (f 44 < f 176)
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_if (r177 E) (n40 E) (n44 E) Iff.rfl
def P178 (f : ℕ → ℝ) : Prop := ¬P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_not (r178 E) (n40 E) (b177 E)
def P179 (f : ℕ → ℝ) : Prop := P173 f ∧ P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_and (r179 E) ((gt_zero (n44 E) rfl).trans (says_pos (b173 E))) (b178 E) (n44 E)
def P182 (f : ℕ → ℝ) : Prop := (f 44 < f 181)
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_if (r182 E) (n40 E) (n44 E) Iff.rfl
def P183 (f : ℕ → ℝ) : Prop := ¬P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_not (r183 E) (n40 E) (b182 E)
def P184 (f : ℕ → ℝ) : Prop := P179 f ∧ P183 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_and (r184 E) ((gt_zero (n44 E) rfl).trans (says_pos (b179 E))) (b183 E) (n44 E)
def P185 (f : ℕ → ℝ) : Prop := P167 f ∧ P184 f
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_and (r185 E) ((gt_zero (n44 E) rfl).trans (says_pos (b167 E))) (b184 E) (n44 E)
def P211 (f : ℕ → ℝ) : Prop := (f 44 < f 210)
theorem b211 (E : Eqs s u f) : Says (f 211) (P211 f) := says_if (r211 E) (n40 E) (n44 E) Iff.rfl
def P213 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 212) ∧ P211 f
theorem b213 (E : Eqs s u f) : Says (f 213) (P213 f) := says_and_not (r213 E) Iff.rfl (n44 E) (b211 E)
def P214 (f : ℕ → ℝ) : Prop := ¬(f 44 < f 8) ∧ P213 f
theorem b214 (E : Eqs s u f) : Says (f 214) (P214 f) := says_and_not (r214 E) Iff.rfl (n44 E) (b213 E)
def P215 (f : ℕ → ℝ) : Prop := P214 f ∧ P185 f
theorem b215 (E : Eqs s u f) : Says (f 215) (P215 f) := says_and (r215 E) ((gt_zero (n44 E) rfl).trans (says_pos (b214 E))) (b185 E) (n44 E)
def P239 (f : ℕ → ℝ) : Prop := ¬P215 f
theorem b239 (E : Eqs s u f) : Says (f 239) (P239 f) := says_unless (r239 E) (n44 E) (n40 E) ((gt_zero (n44 E) rfl).trans (says_pos (b215 E)))
theorem g0 (E : Eqs s u f) : ¬(f 44 < f 43) ↔ ((-7/20:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r43 E) (n42 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 44 < f 47) ↔ ((s 0) ≤ (7/20:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r47 E) (l0 E) (n41 E))))
theorem g2 (E : Eqs s u f) : ¬(f 44 < f 51) ↔ ((-15:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r51 E) (n50 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 44 < f 54) ↔ ((s 1) ≤ (15:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r54 E) (l1 E) (n49 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 44 < f 57) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r57 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 44 < f 60) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r60 E) (l2 E) (n40 E))))
theorem g6 (E : Eqs s u f) : ¬(f 44 < f 64) ↔ ((1/10000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r64 E) (n63 E) (l9 E))))
theorem g7 (E : Eqs s u f) : ¬(f 44 < f 68) ↔ ((u 0) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r68 E) (l9 E) (n67 E))))
theorem g8 (E : Eqs s u f) : ¬(f 44 < f 72) ↔ ((1/100:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r72 E) (n71 E) (l10 E))))
theorem g9 (E : Eqs s u f) : ¬(f 44 < f 75) ↔ ((u 1) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r75 E) (l10 E) (n67 E))))
theorem g10 (E : Eqs s u f) : ¬(f 44 < f 78) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r78 E) (l11 E)).trans (e0 (u 2)))))
theorem g11 (E : Eqs s u f) : ¬(f 44 < f 82) ↔ ((u 2) ≤ (3/200:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r82 E) (l11 E) (n81 E))))
theorem g12 (E : Eqs s u f) : ¬(f 44 < f 86) ↔ ((1/2000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r86 E) (n85 E) (l12 E))))
theorem g13 (E : Eqs s u f) : ¬(f 44 < f 90) ↔ ((u 3) ≤ (2:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r90 E) (l12 E) (n89 E))))
theorem g14 (E : Eqs s u f) : ¬(f 44 < f 93) ↔ ((1/100:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r93 E) (n71 E) (l13 E))))
theorem g15 (E : Eqs s u f) : ¬(f 44 < f 97) ↔ ((u 4) ≤ (3/25:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r97 E) (l13 E) (n96 E))))
theorem g16 (E : Eqs s u f) : ¬(f 44 < f 101) ↔ ((1/100000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r101 E) (n100 E) (l14 E))))
theorem g17 (E : Eqs s u f) : ¬(f 44 < f 104) ↔ ((u 5) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r104 E) (l14 E) (n71 E))))
theorem g18 (E : Eqs s u f) : ¬(f 44 < f 108) ↔ ((1/2:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r108 E) (n107 E) (l15 E))))
theorem g19 (E : Eqs s u f) : ¬(f 44 < f 112) ↔ ((u 6) ≤ (50:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r112 E) (l15 E) (n111 E))))
theorem g20 (E : Eqs s u f) : ¬(f 44 < f 115) ↔ ((-15:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r115 E) (n50 E) (l16 E))))
theorem g21 (E : Eqs s u f) : ¬(f 44 < f 118) ↔ ((u 7) ≤ (15:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r118 E) (l16 E) (n49 E))))
theorem g22 (E : Eqs s u f) : ¬(f 44 < f 212) ↔ ((0:ℝ) ≤ (s 8)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((neg_of (r212 E) (l8 E)).trans (e0 (s 8)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g23 (E : Eqs s u f) : ¬(f 44 < f 8) ↔ ((s 8) ≤ (0:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((l8 E).trans (e1 (s 8)))))
theorem e2 (x0 x1 : ℝ) : (x0 - (x1 * (3/10:ℝ))) = (x0 - ((3/10:ℝ) * x1)) := by field_identity
theorem g24 (E : Eqs s u f) : ¬(f 44 < f 123) ↔ ((u 2) ≤ ((3/10:ℝ) * (u 1))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r123 E) (l11 E) (mul_of (r122 E) (l10 E) (n121 E))).trans (e2 (u 2) (u 1)))))
noncomputable def p20 (s u : ℕ → ℝ) : ℝ := ((u 1) * (u 6))
theorem t20 (E : Eqs s u f) : f 20 = (p20 s u) := (mul_of (r20 E) (l10 E) (l15 E))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((u 2) * (u 7))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (l11 E) (l16 E))
theorem t22 (E : Eqs s u f) : f 22 = (c0 s u) := (sub_of (r22 E) (t20 E) (t21 E))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * (x1 * (1/5:ℝ))) - x2) = ((((1/5:ℝ) * x1) * x0) - x2) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 44 < f 128) ↔ ((((1/5:ℝ) * (u 1)) * (u 6)) ≤ (c0 s u)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r128 E) (mul_of (r127 E) (l15 E) (mul_of (r126 E) (l10 E) (n125 E))) (t22 E)).trans (e3 (u 6) (u 1) (c0 s u)))))
theorem e4 (x0 x1 x2 : ℝ) : (x0 - (x1 * (x2 * (9/5:ℝ)))) = (x0 - (((9/5:ℝ) * x2) * x1)) := by field_identity
theorem g26 (E : Eqs s u f) : ¬(f 44 < f 134) ↔ ((c0 s u) ≤ (((9/5:ℝ) * (u 1)) * (u 6))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r134 E) (t22 E) (mul_of (r133 E) (l15 E) (mul_of (r132 E) (l10 E) (n131 E)))).trans (e4 (c0 s u) (u 6) (u 1)))))
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := ((u 5) * (u 5))
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (mul_of (r31 E) (l14 E) (l14 E))
noncomputable def p138 (s u : ℕ → ℝ) : ℝ := ((p31 s u) * (4:ℝ))
theorem t138 (E : Eqs s u f) : f 138 = (p138 s u) := (mul_of (r138 E) (t31 E) (n137 E))
theorem e5 (x0 x1 x2 x3 x4 x5 : ℝ) : ((((x0 * x0) * (4:ℝ)) * ((x1 * x2) + (x3 * x4))) - x5) = ((((4:ℝ) * (x0 ^ 2)) * ((x1 * x2) + (x3 * x4))) - x5) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 44 < f 141) ↔ ((((4:ℝ) * ((u 5) ^ 2)) * (((u 1) * (u 6)) + ((u 2) * (u 7)))) ≤ (u 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r141 E) (mul_of (r140 E) (t138 E) (add_of (r139 E) (t20 E) (t21 E))) (l9 E)).trans (e5 (u 5) (u 1) (u 6) (u 2) (u 7) (u 0)))))
theorem e6 (x0 x1 x2 x3 x4 x5 : ℝ) : ((((x0 * x1) - (x2 * x3)) * ((x4 * x4) * (4:ℝ))) - x5) = ((((4:ℝ) * (x4 ^ 2)) * ((x0 * x1) - (x2 * x3))) - x5) := by field_identity
theorem g28 (E : Eqs s u f) : ¬(f 44 < f 145) ↔ ((((4:ℝ) * ((u 5) ^ 2)) * (((u 1) * (u 6)) - ((u 2) * (u 7)))) ≤ (u 0)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r145 E) (mul_of (r144 E) (t22 E) (t138 E)) (l9 E)).trans (e6 (u 1) (u 6) (u 2) (u 7) (u 5) (u 0)))))
theorem t19 (E : Eqs s u f) : f 19 = (c1 s u) := (add_of (r19 E) (mul_of (r17 E) (l10 E) (l16 E)) (mul_of (r18 E) (l11 E) (l15 E)))
theorem e7 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : (((x0 - (x1 * x2)) - (x3 * (x4 + (x5 * x2)))) * (((x6 + (x4 * x5)) + (x2 * (x5 * x5)))⁻¹)) = (((x0 - (x2 * x1)) - ((x4 + (x5 * x2)) * x3)) / ((x6 + (x5 * x4)) + ((x5 ^ 2) * x2))) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c2 s u) := ((mul_of (r35 E) (sub_of (r28 E) (sub_of (r24 E) (t19 E) (mul_of (r23 E) (l0 E) (t22 E))) (mul_of (r27 E) (l1 E) (add_of (r26 E) (l12 E) (mul_of (r25 E) (l14 E) (t22 E))))) (rcp_of (r34 E) (add_of (r33 E) (add_of (r30 E) (l9 E) (mul_of (r29 E) (l12 E) (l14 E))) (mul_of (r32 E) (t22 E) (t31 E))))).trans (e7 (c1 s u) (s 0) (c0 s u) (s 1) (u 3) (u 5) (u 0)))
noncomputable def p36 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c2 s u))
theorem t36 (E : Eqs s u f) : f 36 = (p36 s u) := (mul_of (r36 E) (l14 E) (t35 E))
theorem t37 (E : Eqs s u f) : f 37 = (c3 s u) := (add_of (r37 E) (l1 E) (t36 E))
noncomputable def p148 (s u : ℕ → ℝ) : ℝ := ((u 5) * (4:ℝ))
theorem t148 (E : Eqs s u f) : f 148 = (p148 s u) := (mul_of (r148 E) (l14 E) (n137 E))
noncomputable def p149 (s u : ℕ → ℝ) : ℝ := ((c3 s u) * (p148 s u))
theorem t149 (E : Eqs s u f) : f 149 = (p149 s u) := (mul_of (r149 E) (t37 E) (t148 E))
theorem e8 (x0 x1 : ℝ) : ((-7/20:ℝ) - (x0 * (x1 * (4:ℝ)))) = ((-7/20:ℝ) - (((4:ℝ) * x1) * x0)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 44 < f 150) ↔ ((-7/20:ℝ) ≤ (((4:ℝ) * (u 5)) * (c4 s u))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r150 E) (n42 E) (t149 E)).trans (e8 (c3 s u) (u 5)))))
theorem e9 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (7/20:ℝ)) = ((((4:ℝ) * x1) * x0) - (7/20:ℝ)) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 44 < f 151) ↔ ((((4:ℝ) * (u 5)) * (c4 s u)) ≤ (7/20:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r151 E) (t149 E) (n41 E)).trans (e9 (c3 s u) (u 5)))))
noncomputable def p155 (s u : ℕ → ℝ) : ℝ := (-(u 5))
theorem t155 (E : Eqs s u f) : f 155 = (p155 s u) := (neg_of (r155 E) (l14 E))
theorem e10 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - (x2 - (-7/20:ℝ))) = (((-x1) * x0) - (x2 - (-7/20:ℝ))) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 44 < f 158) ↔ (((-(u 5)) * (c4 s u)) ≤ ((s 0) - (-7/20:ℝ))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r158 E) (mul_of (r156 E) (t37 E) (t155 E)) (sub_of (r157 E) (l0 E) (n42 E))).trans (e10 (c3 s u) (u 5) (s 0)))))
noncomputable def p38 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c3 s u))
theorem t38 (E : Eqs s u f) : f 38 = (p38 s u) := (mul_of (r38 E) (l14 E) (t37 E))
theorem g32 (E : Eqs s u f) : ¬(f 44 < f 163) ↔ (((u 5) * (c4 s u)) ≤ ((7/20:ℝ) - (s 0))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r163 E) (t38 E) (sub_of (r162 E) (n41 E) (l0 E)))))
noncomputable def p168 (s u : ℕ → ℝ) : ℝ := ((c2 s u) * (p148 s u))
theorem t168 (E : Eqs s u f) : f 168 = (p168 s u) := (mul_of (r168 E) (t35 E) (t148 E))
theorem e11 (x0 x1 : ℝ) : ((-15:ℝ) - (x0 * (x1 * (4:ℝ)))) = ((-15:ℝ) - (((4:ℝ) * x1) * x0)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 44 < f 169) ↔ ((-15:ℝ) ≤ (((4:ℝ) * (u 5)) * (c2 s u))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r169 E) (n50 E) (t168 E)).trans (e11 (c2 s u) (u 5)))))
theorem e12 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (15:ℝ)) = ((((4:ℝ) * x1) * x0) - (15:ℝ)) := by field_identity
theorem g34 (E : Eqs s u f) : ¬(f 44 < f 170) ↔ ((((4:ℝ) * (u 5)) * (c2 s u)) ≤ (15:ℝ)) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r170 E) (t168 E) (n49 E)).trans (e12 (c2 s u) (u 5)))))
theorem e13 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - (x2 - (-15:ℝ))) = (((-x1) * x0) - (x2 - (-15:ℝ))) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 44 < f 176) ↔ (((-(u 5)) * (c2 s u)) ≤ ((s 1) - (-15:ℝ))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff ((sub_of (r176 E) (mul_of (r174 E) (t35 E) (t155 E)) (sub_of (r175 E) (l1 E) (n50 E))).trans (e13 (c2 s u) (u 5) (s 1)))))
theorem g36 (E : Eqs s u f) : ¬(f 44 < f 181) ↔ (((u 5) * (c2 s u)) ≤ ((15:ℝ) - (s 1))) := ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r181 E) (t36 E) (sub_of (r180 E) (n49 E) (l1 E)))))
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (7/20:ℝ) := abs_le_of (r186 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (15:ℝ) := abs_le_of (r187 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (307/20:ℝ) := add_bound (r188 E) (m186 E h) (m187 E h) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (1:ℝ) := abs_le_of (r189 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (327/20:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (0:ℝ) := abs_le_of (r191 E) (l8 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (327/20:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (1/20:ℝ) := abs_le_of (r193 E) (l9 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (82/5:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (1/20:ℝ) := abs_le_of (r195 E) (l10 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (329/20:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (3/200:ℝ) := abs_le_of (r197 E) (l11 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (3293/200:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (2:ℝ) := abs_le_of (r199 E) (l12 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (3693/200:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (3/25:ℝ) := abs_le_of (r201 E) (l13 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (3717/200:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (1/100:ℝ) := abs_le_of (r203 E) (l14 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (3719/200:ℝ) := add_bound (r204 E) (m202 E h) (m203 E h) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (50:ℝ) := abs_le_of (r205 E) (l15 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (13719/200:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (15:ℝ) := abs_le_of (r207 E) (l16 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (16719/200:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P215 f) : Valid s u := by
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
  have q38 := q35.1
  have q39 := q35.2
  have q40 := q33.1
  have q41 := q33.2
  have q42 := q31.1
  have q43 := q31.2
  have q44 := q29.1
  have q45 := q29.2
  have q46 := q27.1
  have q47 := q27.2
  have q48 := q25.1
  have q49 := q25.2
  have q50 := q23.1
  have q51 := q23.2
  have q52 := q21.1
  have q53 := q21.2
  have q54 := q19.1
  have q55 := q19.2
  have q56 := q17.1
  have q57 := q17.2
  have q58 := q13.1
  have q59 := q13.2
  have q60 := q11.1
  have q61 := q11.2
  have q62 := q9.1
  have q63 := q9.2
  have q64 := q62.1
  have q65 := q62.2
  have q66 := q64.1
  have q67 := q64.2
  have q68 := q7.1
  have q69 := q7.2
  have q70 := q68.1
  have q71 := q68.2
  have q72 := q70.1
  have q73 := q70.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q37) (And.intro ((g1 E).1 q36) (And.intro ((g2 E).1 q39) (And.intro ((g3 E).1 q38) (And.intro ((g4 E).1 q41) (And.intro ((g5 E).1 q40) (And.intro ((g6 E).1 q43) ((g7 E).1 q42)))))))) (And.intro (And.intro ((g8 E).1 q45) (And.intro ((g9 E).1 q44) (And.intro ((g10 E).1 q47) (And.intro ((g11 E).1 q46) (And.intro ((g12 E).1 q49) (And.intro ((g13 E).1 q48) (And.intro ((g14 E).1 q51) ((g15 E).1 q50)))))))) (And.intro ((g16 E).1 q53) (And.intro ((g17 E).1 q52) (And.intro ((g18 E).1 q55) (And.intro ((g19 E).1 q54) (And.intro ((g20 E).1 q57) ((g21 E).1 q56)))))))) (And.intro (And.intro ((g22 E).1 q4) (And.intro ((g23 E).1 q2) (And.intro ((g24 E).1 q14) (And.intro ((g25 E).1 q59) (And.intro ((g26 E).1 q58) (And.intro ((g27 E).1 q61) (And.intro ((g28 E).1 q60) ((g29 E).1 q66)))))))) (And.intro ((g30 E).1 q67) (And.intro ((g31 E).1 q65) (And.intro ((g32 E).1 q63) (And.intro ((g33 E).1 q72) (And.intro ((g34 E).1 q73) (And.intro ((g35 E).1 q71) ((g36 E).1 q69)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P215 f := by
  have v48 : P48 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v55 : P55 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v56 : P56 f := And.intro v48 v55
  have v61 : P61 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v62 : P62 f := And.intro v56 v61
  have v69 : P69 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v70 : P70 f := And.intro v62 v69
  have v76 : P76 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v77 : P77 f := And.intro v70 v76
  have v83 : P83 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v84 : P84 f := And.intro v77 v83
  have v91 : P91 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v92 : P92 f := And.intro v84 v91
  have v98 : P98 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v99 : P99 f := And.intro v92 v98
  have v105 : P105 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v106 : P106 f := And.intro v99 v105
  have v113 : P113 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v114 : P114 f := And.intro v106 v113
  have v119 : P119 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v120 : P120 f := And.intro v114 v119
  have v124 : P124 f := And.intro ((g24 E).2 h.2.1.2.2.1) v120
  have v135 : P135 f := And.intro ((g26 E).2 h.2.1.2.2.2.2.1) ((g25 E).2 h.2.1.2.2.2.1)
  have v136 : P136 f := And.intro v124 v135
  have v146 : P146 f := And.intro ((g28 E).2 h.2.1.2.2.2.2.2.2.1) ((g27 E).2 h.2.1.2.2.2.2.2.1)
  have v147 : P147 f := And.intro v136 v146
  have v154 : P154 f := And.intro ((g29 E).2 h.2.1.2.2.2.2.2.2.2) ((g30 E).2 h.2.2.1)
  have v161 : P161 f := And.intro v154 ((g31 E).2 h.2.2.2.1)
  have v166 : P166 f := And.intro v161 ((g32 E).2 h.2.2.2.2.1)
  have v167 : P167 f := And.intro v147 v166
  have v173 : P173 f := And.intro ((g33 E).2 h.2.2.2.2.2.1) ((g34 E).2 h.2.2.2.2.2.2.1)
  have v179 : P179 f := And.intro v173 ((g35 E).2 h.2.2.2.2.2.2.2.1)
  have v184 : P184 f := And.intro v179 ((g36 E).2 h.2.2.2.2.2.2.2.2)
  have v185 : P185 f := And.intro v167 v184
  have v213 : P213 f := And.intro ((g22 E).2 h.2.1.1) ((gt_zero (n44 E) rfl).2 (fits (r210 E) (n209 E) (m208 E h) (by norm_num)))
  have v214 : P214 f := And.intro ((g23 E).2 h.2.1.2.1) v213
  have v215 : P215 f := And.intro v214 v185
  exact v215
theorem valid (E : Eqs s u f) : f 44 < f 215 ↔ Valid s u :=
  ((gt_zero (n44 E) rfl).trans (says_pos (b215 E))).trans ⟨back E, forth E⟩
theorem t39 (E : Eqs s u f) : f 39 = (c5 s u) := (add_of (r39 E) (l0 E) (t38 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 216 = (c10 s u) := (pick_yes (r216 E) (valid E) h).trans (t39 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 216 = (s 0) := (pick_no (r216 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 8 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 217 = (c11 s u) := (pick_yes (r217 E) (valid E) h).trans (t37 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 217 = (s 1) := (pick_no (r217 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 8 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e14 (x0 x1 x2 : ℝ) : (x0 - (x1 * (x2⁻¹))) = (x0 - (x1 / x2)) := by field_identity
theorem t220 (E : Eqs s u f) : f 220 = (c9 s u) := ((sub_of (r220 E) (t39 E) (mul_of (r219 E) (t19 E) (rcp_of (r218 E) (t22 E)))).trans (e14 (c5 s u) (c1 s u) (c0 s u)))
theorem t221 (E : Eqs s u f) : f 221 = (abs (c12 s u)) := (abs_of (r221 E) (t220 E))
theorem t223 (E : Eqs s u f) : f 223 = (c17 s u) := (unless_of (r223 E) ((not_congr (gt_zero (n44 E) rfl)).trans (le_iff (sub_of (r222 E) (t221 E) (l13 E)))) (l2 E) (n40 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 224 = (c17 s u) := (pick_yes (r224 E) (valid E) h).trans (t223 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 224 = (s 2) := (pick_no (r224 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 8 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 225 = (c12 s u) := (pick_yes (r225 E) (valid E) h).trans (t220 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 225 = (s 3) := (pick_no (r225 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 8 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t227 (E : Eqs s u f) : f 227 = (c6 s u) := (sub_of (r227 E) (l16 E) (mul_of (r226 E) (l15 E) (t39 E)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 228 = (c13 s u) := (pick_yes (r228 E) (valid E) h).trans (t227 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 228 = (s 4) := (pick_no (r228 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 8 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t230 (E : Eqs s u f) : f 230 = (c7 s u) := (add_of (r230 E) (l15 E) (mul_of (r229 E) (l16 E) (t39 E)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 231 = (c14 s u) := (pick_yes (r231 E) (valid E) h).trans (t230 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 231 = (s 5) := (pick_no (r231 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 8 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t234 (E : Eqs s u f) : f 234 = (c8 s u) := (add_of (r234 E) (mul_of (r232 E) (l10 E) (t227 E)) (mul_of (r233 E) (l11 E) (t230 E)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 235 = (c15 s u) := (pick_yes (r235 E) (valid E) h).trans (t234 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 235 = (s 6) := (pick_no (r235 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 8 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e15 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t237 (E : Eqs s u f) : f 237 = (c16 s u) := ((mul_of (r237 E) (l12 E) (mul_of (r236 E) (t37 E) (t37 E))).trans (e15 (u 3) (c3 s u)))
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 238 = (c16 s u) := (pick_yes (r238 E) (valid E) h).trans (t237 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 238 = (s 7) := (pick_no (r238 E) (valid E) h).trans (l7 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 8 then 1 else s 7 := (w7 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y8 (E : Eqs s u f) (h : Valid s u) : f 239 = (0:ℝ) := (pick_yes (r239 E) (valid E) h).trans (n44 E)
theorem w8 (E : Eqs s u f) (h : ¬Valid s u) : f 239 = (1:ℝ) := (pick_no (r239 E) (valid E) h).trans (n40 E)
theorem Y8 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 8 = next s u 8 := y8 (eqs s u) h
theorem W8 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 8 = if 8 = 8 then 1 else s 8 := (w8 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 902858850154410538154844293714771240382845556821612032856198892318514610176 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 382534262011033753817783485397610804946508166631046580737953899791384576 k = true → prog.defR s u k := closed_sound (C := 382534262011033753817783485397610804946508166631046580737953899791384576) (K := []) (N := [22, 33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/5:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.2.1)) h.2.1.2.2.2.1))) (And.intro (ne_of (add_of (r33 (eqs s u)) (add_of (r30 (eqs s u)) (l9 (eqs s u)) (mul_of (r29 (eqs s u)) (l12 (eqs s u)) (l14 (eqs s u)))) (mul_of (r32 (eqs s u)) (t22 (eqs s u)) (t31 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1))) (mul_pos (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/5:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.2.2.1)) h.2.1.2.2.2.1) (show (0:ℝ) < (p31 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1))))))) trivial)) trivial
theorem d167 (s u : ℕ → ℝ) : prog.defR s u 167 := (defR_ite (k := 150) (c := .gt) (a := 147) (b := 44) (x := 166) (y := 44) wf (by decide +kernel) (by decide +kernel) (dU s u 147 (by decide +kernel) (by decide +kernel)) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 187071852940656968903621887309439663173079117201408) (K := []) (N := [33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r33 (eqs s u)) (add_of (r30 (eqs s u)) (l9 (eqs s u)) (mul_of (r29 (eqs s u)) (l12 (eqs s u)) (l14 (eqs s u)))) (mul_of (r32 (eqs s u)) (t22 (eqs s u)) (t31 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.1.2.1.1.2.2)))) (mul_pos (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/5:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.1.2.1.2.2))) ((g25 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.2.2)) (show (0:ℝ) < (p31 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).1.1.2.1.1.2.2)))))))) trivial) trivial 166 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem d185 (s u : ℕ → ℝ) : prog.defR s u 185 := (defR_ite (k := 168) (c := .gt) (a := 167) (b := 44) (x := 184) (y := 44) wf (by decide +kernel) (by decide +kernel) (d167 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 49039483209318199070659114410115734269893550883808870400) (K := []) (N := [33]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r33 (eqs s u)) (add_of (r30 (eqs s u)) (l9 (eqs s u)) (mul_of (r29 (eqs s u)) (l12 (eqs s u)) (l14 (eqs s u)))) (mul_of (r32 (eqs s u)) (t22 (eqs s u)) (t31 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)))) (mul_pos (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/5:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.2.1.2.2))) ((g25 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.2.2)) (show (0:ℝ) < (p31 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n44 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)))))))) trivial) trivial 184 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem d215 (s u : ℕ → ℝ) : prog.defR s u 215 := (defR_ite (k := 198) (c := .gt) (a := 214) (b := 44) (x := 185) (y := 44) wf (by decide +kernel) (by decide +kernel) (dU s u 214 (by decide +kernel) (by decide +kernel)) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t0 => (d185 s u)) (fun t0 => (dU s u 44 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 39 := dV h 39 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 199) (c := .gt) (a := 215) (b := 44) (x := 39) (y := 0) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 37 := dV h 37 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 200) (c := .gt) (a := 215) (b := 44) (x := 37) (y := 1) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 223 := dV h 223 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 207) (c := .gt) (a := 215) (b := 44) (x := 223) (y := 2) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 220 := dV h 220 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 208) (c := .gt) (a := 215) (b := 44) (x := 220) (y := 3) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 227 := dV h 227 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 211) (c := .gt) (a := 215) (b := 44) (x := 227) (y := 4) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 230 := dV h 230 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 214) (c := .gt) (a := 215) (b := 44) (x := 230) (y := 5) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 234 := dV h 234 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 218) (c := .gt) (a := 215) (b := 44) (x := 234) (y := 6) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 237 := dV h 237 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 221) (c := .gt) (a := 215) (b := 44) (x := 237) (y := 7) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 7) (by decide)))
theorem V8 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D8 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 8 0) := defR_ite (k := 222) (c := .gt) (a := 215) (b := 44) (x := 44) (y := 40) wf (by decide +kernel) (by decide +kernel) (d215 s u) (dU s u 44 (by decide +kernel) (by decide +kernel)) (fun t => V8 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 40 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 9 8 8 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h)) (Y8 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 8 then 1 else s j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h)) (W8 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u)) (D8 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 9 8 8 Valid next := judged

#print axioms verdict
