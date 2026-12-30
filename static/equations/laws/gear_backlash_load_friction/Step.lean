import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract gear_backlash_load_friction, SHA-256 e7f2398e0c606c628ba5f095ecb576e3652a994b42b7690117a63c1069327a2c. `s j` are the states, `u k` the inputs:
(s 0) theta_out
(s 1) omega_out
(s 2) in_play_gap
(s 3) tau_mesh
(s 4) tau_fric
(s 5) P_diss
(s 6) invalid
(u 0) I_out
(u 1) k_mesh
(u 2) b_half
(u 3) tau_f0
(u 4) alpha_load
(u 5) c_out
(u 6) c_stick
(u 7) dt
(u 8) theta_in
(u 9) tau_ext
-/

/-- A_base -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) + ((u 7) * (u 5)))
/-- A_st -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((c0 s u) + ((u 7) * (u 6)))
/-- d0 -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 8) - (s 0))
/-- g0 -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((max (0:ℝ) ((c2 s u) - (u 2))) + (min (0:ℝ) ((c2 s u) + (u 2))))
/-- t_lim -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 3) + (((u 4) * (u 1)) * (abs (c3 s u))))
/-- R_free -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + ((u 7) * (u 9)))
/-- d_st -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((c2 s u) - (((u 7) * (c5 s u)) / (c1 s u)))
/-- g_st -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((max (0:ℝ) ((c6 s u) - (u 2))) + (min (0:ℝ) ((c6 s u) + (u 2))))
/-- tm_st -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((((u 1) * (c1 s u)) * (c7 s u)) / ((c1 s u) + (((u 7) ^ 2) * (u 1))))
/-- om_st -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((c5 s u) + ((u 7) * (c8 s u))) / (c1 s u))
/-- t_st -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c9 s u))
/-- tf_val -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (min (c4 s u) (max (-(c4 s u)) (c10 s u)))
/-- R_net -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((c5 s u) - ((u 7) * (c11 s u)))
/-- d_net -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((c2 s u) - (((u 7) * (c12 s u)) / (c0 s u)))
/-- g_net -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((max (0:ℝ) ((c13 s u) - (u 2))) + (min (0:ℝ) ((c13 s u) + (u 2))))
/-- A_eff -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := ((c0 s u) + (((u 7) ^ 2) * (u 1)))
/-- tm_val -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((((u 1) * (c0 s u)) * (c14 s u)) / (c15 s u))
/-- r_om -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (((((c16 s u) + (u 9)) - (c11 s u)) - ((u 5) * (s 1))) / (c0 s u))
/-- om_next -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (c17 s u)))
/-- r_th -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (c18 s u)
/-- next.theta_out -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * (c19 s u)))
/-- next.omega_out -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (c17 s u)))
/-- next.tau_mesh -/
noncomputable def c22 (s u : ℕ → ℝ) : ℝ := (c16 s u)
/-- next.tau_fric -/
noncomputable def c23 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.P_diss -/
noncomputable def c24 (s u : ℕ → ℝ) : ℝ := (((c11 s u) * (c18 s u)) + ((u 5) * ((c18 s u) ^ 2)))
/-- next.in_play_gap -/
noncomputable def c25 (s u : ℕ → ℝ) : ℝ := (sel ((abs ((u 8) - (c20 s u))) ≤ (u 2)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-3:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3:ℝ)) ∧ ((-4:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (4:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/100:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (5:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (50000:ℝ)) ∧ ((1/5000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/50:ℝ)) ∧ ((1/20:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (10:ℝ)) ∧ ((1/50:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (7/20:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (25:ℝ)) ∧ ((50:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (5000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/50:ℝ)) ∧ ((-3:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (3:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((-80:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (80:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((-3:ℝ) - (s 0)) ≤ ((u 7) * (c19 s u))) ∧ (((u 7) * (c19 s u)) ≤ ((3:ℝ) - (s 0))) ∧ (((-4:ℝ) - (s 1)) ≤ ((u 7) * (c17 s u))) ∧ (((u 7) * (c17 s u)) ≤ ((4:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c20 s u), (c21 s u), (c25 s u), (c22 s u), (c23 s u), (c24 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 10, [
    .bin .mul 12 14,
    .bin .add 7 17,
    .bin .mul 8 18,
    .lit 0x0000000000000000 (0) 1,
    .bin .sub 15 0,
    .bin .mul 1 7,
    .bin .mul 14 16,
    .bin .add 22 23,
    .bin .mul 8 11,
    .bin .sub 21 9,
    .bin .max 26 20,
    .bin .add 9 21,
    .una .neg 28,
    .ite .gt 29 20 28 20,
    .bin .add 27 30,
    .una .abs 31,
    .bin .mul 25 32,
    .bin .add 10 33,
    .una .neg 34,
    .bin .mul 13 14,
    .bin .add 18 36,
    .bin .mul 8 37,
    .bin .mul 14 24,
    .una .rcp 37,
    .bin .mul 39 40,
    .bin .sub 21 41,
    .bin .sub 42 9,
    .bin .max 43 20,
    .bin .add 9 42,
    .una .neg 45,
    .ite .gt 46 20 45 20,
    .bin .add 44 47,
    .bin .mul 38 48,
    .bin .mul 14 14,
    .bin .mul 8 50,
    .bin .add 37 51,
    .una .rcp 52,
    .bin .mul 49 53,
    .bin .mul 14 54,
    .bin .add 24 55,
    .bin .mul 40 56,
    .bin .mul 13 57,
    .bin .sub 35 58,
    .ite .gt 59 20 35 58,
    .bin .sub 34 60,
    .ite .gt 61 20 60 34,
    .bin .mul 14 62,
    .bin .sub 24 63,
    .bin .mul 14 64,
    .una .rcp 18,
    .bin .mul 65 66,
    .bin .sub 21 67,
    .bin .sub 68 9,
    .bin .max 69 20,
    .bin .add 9 68,
    .una .neg 71,
    .ite .gt 72 20 71 20,
    .bin .add 70 73,
    .bin .mul 19 74,
    .bin .add 18 51,
    .una .rcp 76,
    .bin .mul 75 77,
    .bin .add 16 78,
    .bin .sub 79 62,
    .bin .mul 1 12,
    .bin .sub 80 81,
    .bin .mul 66 82,
    .bin .mul 14 83,
    .bin .add 1 84,
    .bin .mul 14 85,
    .bin .add 0 86,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4008000000000000 (3) 1,
    .lit 0xc008000000000000 (-3) 1,
    .bin .sub 90 0,
    .ite .gt 91 20 88 20,
    .bin .sub 88 92,
    .bin .sub 0 89,
    .ite .gt 94 20 20 93,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .bin .sub 97 1,
    .ite .gt 98 20 88 20,
    .bin .sub 88 99,
    .bin .sub 1 96,
    .ite .gt 101 20 20 100,
    .ite .gt 95 20 102 20,
    .una .neg 2,
    .ite .gt 104 20 88 20,
    .bin .sub 88 105,
    .bin .sub 2 88,
    .ite .gt 107 20 20 106,
    .ite .gt 103 20 108 20,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 110 7,
    .ite .gt 111 20 88 20,
    .bin .sub 88 112,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 7 114,
    .ite .gt 115 20 20 113,
    .ite .gt 109 20 116 20,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 118 8,
    .ite .gt 119 20 88 20,
    .bin .sub 88 120,
    .lit 0x40e86a0000000000 (50000) 1,
    .bin .sub 8 122,
    .ite .gt 123 20 20 121,
    .ite .gt 117 20 124 20,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .sub 126 9,
    .ite .gt 127 20 88 20,
    .bin .sub 88 128,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 9 130,
    .ite .gt 131 20 20 129,
    .ite .gt 125 20 132 20,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 134 10,
    .ite .gt 135 20 88 20,
    .bin .sub 88 136,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 10 138,
    .ite .gt 139 20 20 137,
    .ite .gt 133 20 140 20,
    .bin .sub 130 11,
    .ite .gt 142 20 88 20,
    .bin .sub 88 143,
    .lit 0x3fd6666666666666 (7) 20,
    .bin .sub 11 145,
    .ite .gt 146 20 20 144,
    .ite .gt 141 20 147 20,
    .bin .sub 134 12,
    .ite .gt 149 20 88 20,
    .bin .sub 88 150,
    .lit 0x4039000000000000 (25) 1,
    .bin .sub 12 152,
    .ite .gt 153 20 20 151,
    .ite .gt 148 20 154 20,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 156 13,
    .ite .gt 157 20 88 20,
    .bin .sub 88 158,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 13 160,
    .ite .gt 161 20 20 159,
    .ite .gt 155 20 162 20,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 164 14,
    .ite .gt 165 20 88 20,
    .bin .sub 88 166,
    .bin .sub 14 130,
    .ite .gt 168 20 20 167,
    .ite .gt 163 20 169 20,
    .bin .sub 90 15,
    .ite .gt 171 20 88 20,
    .bin .sub 88 172,
    .bin .sub 15 89,
    .ite .gt 174 20 20 173,
    .ite .gt 170 20 175 20,
    .lit 0x4054000000000000 (80) 1,
    .lit 0xc054000000000000 (-80) 1,
    .bin .sub 178 16,
    .ite .gt 179 20 88 20,
    .bin .sub 88 180,
    .bin .sub 16 177,
    .ite .gt 182 20 20 181,
    .ite .gt 176 20 183 20,
    .bin .sub 91 86,
    .ite .gt 185 20 88 20,
    .bin .sub 88 186,
    .ite .gt 184 20 187 20,
    .bin .sub 89 0,
    .bin .sub 86 189,
    .ite .gt 190 20 88 20,
    .bin .sub 88 191,
    .ite .gt 188 20 192 20,
    .bin .sub 98 84,
    .ite .gt 194 20 88 20,
    .bin .sub 88 195,
    .ite .gt 193 20 196 20,
    .bin .sub 96 1,
    .bin .sub 84 198,
    .ite .gt 199 20 88 20,
    .bin .sub 88 200,
    .ite .gt 197 20 201 20,
    .una .abs 0,
    .una .abs 1,
    .bin .add 203 204,
    .una .abs 2,
    .bin .add 205 206,
    .una .abs 6,
    .bin .add 207 208,
    .una .abs 7,
    .bin .add 209 210,
    .una .abs 8,
    .bin .add 211 212,
    .una .abs 9,
    .bin .add 213 214,
    .una .abs 10,
    .bin .add 215 216,
    .una .abs 11,
    .bin .add 217 218,
    .una .abs 12,
    .bin .add 219 220,
    .una .abs 13,
    .bin .add 221 222,
    .una .abs 14,
    .bin .add 223 224,
    .una .abs 15,
    .bin .add 225 226,
    .una .abs 16,
    .bin .add 227 228,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 230 229,
    .ite .gt 231 20 88 20,
    .una .neg 6,
    .ite .gt 233 20 20 232,
    .ite .gt 6 20 20 234,
    .ite .gt 235 20 202 20,
    .ite .gt 236 20 87 0,
    .ite .gt 236 20 85 1,
    .bin .sub 15 87,
    .una .abs 239,
    .bin .sub 240 9,
    .ite .gt 241 20 2 88,
    .ite .gt 236 20 242 2,
    .ite .gt 236 20 78 3,
    .ite .gt 236 20 62 4,
    .bin .mul 62 85,
    .bin .mul 85 85,
    .bin .mul 12 247,
    .bin .add 246 248,
    .ite .gt 236 20 249 5,
    .ite .gt 236 20 20 88,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fd6666666666666 (3152519739159347) 9007199254740992,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [237, 238, 243, 244, 245, 250, 251], [⟨.ge, 0, 90⟩, ⟨.le, 0, 89⟩, ⟨.ge, 1, 97⟩, ⟨.le, 1, 96⟩, ⟨.ge, 2, 20⟩, ⟨.le, 2, 88⟩, ⟨.ge, 6, 20⟩, ⟨.le, 6, 20⟩, ⟨.ge, 7, 252⟩, ⟨.le, 7, 114⟩, ⟨.ge, 8, 118⟩, ⟨.le, 8, 122⟩, ⟨.ge, 9, 253⟩, ⟨.le, 9, 254⟩, ⟨.ge, 10, 255⟩, ⟨.le, 10, 138⟩, ⟨.ge, 11, 254⟩, ⟨.le, 11, 256⟩, ⟨.ge, 12, 255⟩, ⟨.le, 12, 152⟩, ⟨.ge, 13, 156⟩, ⟨.le, 13, 160⟩, ⟨.ge, 14, 257⟩, ⟨.le, 14, 254⟩, ⟨.ge, 15, 90⟩, ⟨.le, 15, 89⟩, ⟨.ge, 16, 178⟩, ⟨.le, 16, 177⟩]⟩

def B0 : List Node := [.bin .mul 12 14, .bin .add 7 17, .bin .mul 8 18, .lit 0x0000000000000000 (0) 1, .bin .sub 15 0, .bin .mul 1 7, .bin .mul 14 16, .bin .add 22 23, .bin .mul 8 11, .bin .sub 21 9, .bin .max 26 20, .bin .add 9 21, .una .neg 28, .ite .gt 29 20 28 20, .bin .add 27 30, .una .abs 31, .bin .mul 25 32, .bin .add 10 33, .una .neg 34, .bin .mul 13 14, .bin .add 18 36, .bin .mul 8 37, .bin .mul 14 24, .una .rcp 37, .bin .mul 39 40]
def B1 : List Node := [.bin .sub 21 41, .bin .sub 42 9, .bin .max 43 20, .bin .add 9 42, .una .neg 45, .ite .gt 46 20 45 20, .bin .add 44 47, .bin .mul 38 48, .bin .mul 14 14, .bin .mul 8 50, .bin .add 37 51, .una .rcp 52, .bin .mul 49 53, .bin .mul 14 54, .bin .add 24 55, .bin .mul 40 56, .bin .mul 13 57, .bin .sub 35 58, .ite .gt 59 20 35 58, .bin .sub 34 60, .ite .gt 61 20 60 34, .bin .mul 14 62, .bin .sub 24 63, .bin .mul 14 64, .una .rcp 18]
def B2 : List Node := [.bin .mul 65 66, .bin .sub 21 67, .bin .sub 68 9, .bin .max 69 20, .bin .add 9 68, .una .neg 71, .ite .gt 72 20 71 20, .bin .add 70 73, .bin .mul 19 74, .bin .add 18 51, .una .rcp 76, .bin .mul 75 77, .bin .add 16 78, .bin .sub 79 62, .bin .mul 1 12, .bin .sub 80 81, .bin .mul 66 82, .bin .mul 14 83, .bin .add 1 84, .bin .mul 14 85, .bin .add 0 86, .lit 0x3ff0000000000000 (1) 1, .lit 0x4008000000000000 (3) 1, .lit 0xc008000000000000 (-3) 1, .bin .sub 90 0]
def B3 : List Node := [.ite .gt 91 20 88 20, .bin .sub 88 92, .bin .sub 0 89, .ite .gt 94 20 20 93, .lit 0x4010000000000000 (4) 1, .lit 0xc010000000000000 (-4) 1, .bin .sub 97 1, .ite .gt 98 20 88 20, .bin .sub 88 99, .bin .sub 1 96, .ite .gt 101 20 20 100, .ite .gt 95 20 102 20, .una .neg 2, .ite .gt 104 20 88 20, .bin .sub 88 105, .bin .sub 2 88, .ite .gt 107 20 20 106, .ite .gt 103 20 108 20, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 110 7, .ite .gt 111 20 88 20, .bin .sub 88 112, .lit 0x4014000000000000 (5) 1, .bin .sub 7 114, .ite .gt 115 20 20 113]
def B4 : List Node := [.ite .gt 109 20 116 20, .lit 0x408f400000000000 (1000) 1, .bin .sub 118 8, .ite .gt 119 20 88 20, .bin .sub 88 120, .lit 0x40e86a0000000000 (50000) 1, .bin .sub 8 122, .ite .gt 123 20 20 121, .ite .gt 117 20 124 20, .lit 0x3f2a36e2eb1c432d (1) 5000, .bin .sub 126 9, .ite .gt 127 20 88 20, .bin .sub 88 128, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 9 130, .ite .gt 131 20 20 129, .ite .gt 125 20 132 20, .lit 0x3fa999999999999a (1) 20, .bin .sub 134 10, .ite .gt 135 20 88 20, .bin .sub 88 136, .lit 0x4024000000000000 (10) 1, .bin .sub 10 138, .ite .gt 139 20 20 137, .ite .gt 133 20 140 20]
def B5 : List Node := [.bin .sub 130 11, .ite .gt 142 20 88 20, .bin .sub 88 143, .lit 0x3fd6666666666666 (7) 20, .bin .sub 11 145, .ite .gt 146 20 20 144, .ite .gt 141 20 147 20, .bin .sub 134 12, .ite .gt 149 20 88 20, .bin .sub 88 150, .lit 0x4039000000000000 (25) 1, .bin .sub 12 152, .ite .gt 153 20 20 151, .ite .gt 148 20 154 20, .lit 0x4049000000000000 (50) 1, .bin .sub 156 13, .ite .gt 157 20 88 20, .bin .sub 88 158, .lit 0x40b3880000000000 (5000) 1, .bin .sub 13 160, .ite .gt 161 20 20 159, .ite .gt 155 20 162 20, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 164 14, .ite .gt 165 20 88 20]
def B6 : List Node := [.bin .sub 88 166, .bin .sub 14 130, .ite .gt 168 20 20 167, .ite .gt 163 20 169 20, .bin .sub 90 15, .ite .gt 171 20 88 20, .bin .sub 88 172, .bin .sub 15 89, .ite .gt 174 20 20 173, .ite .gt 170 20 175 20, .lit 0x4054000000000000 (80) 1, .lit 0xc054000000000000 (-80) 1, .bin .sub 178 16, .ite .gt 179 20 88 20, .bin .sub 88 180, .bin .sub 16 177, .ite .gt 182 20 20 181, .ite .gt 176 20 183 20, .bin .sub 91 86, .ite .gt 185 20 88 20, .bin .sub 88 186, .ite .gt 184 20 187 20, .bin .sub 89 0, .bin .sub 86 189, .ite .gt 190 20 88 20]
def B7 : List Node := [.bin .sub 88 191, .ite .gt 188 20 192 20, .bin .sub 98 84, .ite .gt 194 20 88 20, .bin .sub 88 195, .ite .gt 193 20 196 20, .bin .sub 96 1, .bin .sub 84 198, .ite .gt 199 20 88 20, .bin .sub 88 200, .ite .gt 197 20 201 20, .una .abs 0, .una .abs 1, .bin .add 203 204, .una .abs 2, .bin .add 205 206, .una .abs 6, .bin .add 207 208, .una .abs 7, .bin .add 209 210, .una .abs 8, .bin .add 211 212, .una .abs 9, .bin .add 213 214, .una .abs 10]
def B8 : List Node := [.bin .add 215 216, .una .abs 11, .bin .add 217 218, .una .abs 12, .bin .add 219 220, .una .abs 13, .bin .add 221 222, .una .abs 14, .bin .add 223 224, .una .abs 15, .bin .add 225 226, .una .abs 16, .bin .add 227 228, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 230 229, .ite .gt 231 20 88 20, .una .neg 6, .ite .gt 233 20 20 232, .ite .gt 6 20 20 234, .ite .gt 235 20 202 20, .ite .gt 236 20 87 0, .ite .gt 236 20 85 1, .bin .sub 15 87, .una .abs 239, .bin .sub 240 9]
def B9 : List Node := [.ite .gt 241 20 2 88, .ite .gt 236 20 242 2, .ite .gt 236 20 78 3, .ite .gt 236 20 62 4, .bin .mul 62 85, .bin .mul 85 85, .bin .mul 12 247, .bin .add 246 248, .ite .gt 236 20 249 5, .ite .gt 236 20 20 88, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f2a36e2eb1c432d (7378697629483821) 36893488147419103232, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fd6666666666666 (3152519739159347) 9007199254740992, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
theorem k8 (E : Eqs s u f) : Rows f B8 217 ∧ Rows f T9 242 := rows_append B8 T9 217 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 242 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 17 = f 12 * f 14 ∧ f 18 = f 7 + f 17 ∧ f 19 = f 8 * f 18 ∧ f 20 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 21 = f 15 - f 0 ∧ f 22 = f 1 * f 7 ∧ f 23 = f 14 * f 16 ∧ f 24 = f 22 + f 23 ∧ f 25 = f 8 * f 11 ∧ f 26 = f 21 - f 9 ∧ f 27 = max (f 26) (f 20) ∧ f 28 = f 9 + f 21 ∧ f 29 = -f 28 ∧ f 30 = sel (f 20 < f 29) (f 28) (f 20) ∧ f 31 = f 27 + f 30 ∧ f 32 = |f 31| ∧ f 33 = f 25 * f 32 ∧ f 34 = f 10 + f 33 ∧ f 35 = -f 34 ∧ f 36 = f 13 * f 14 ∧ f 37 = f 18 + f 36 ∧ f 38 = f 8 * f 37 ∧ f 39 = f 14 * f 24 ∧ f 40 = (f 37)⁻¹ ∧ f 41 = f 39 * f 40 ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 12 * f 14 := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 7 + f 17 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = f 8 * f 18 := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 15 - f 0 := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 1 * f 7 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 14 * f 16 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 22 + f 23 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 8 * f 11 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 21 - f 9 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = max (f 26) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 9 + f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = -f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 20 < f 29) (f 28) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 27 + f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = |f 31| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 25 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 10 + f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = -f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 13 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 18 + f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 8 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 14 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (f 37)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 39 * f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = f 21 - f 41 ∧ f 43 = f 42 - f 9 ∧ f 44 = max (f 43) (f 20) ∧ f 45 = f 9 + f 42 ∧ f 46 = -f 45 ∧ f 47 = sel (f 20 < f 46) (f 45) (f 20) ∧ f 48 = f 44 + f 47 ∧ f 49 = f 38 * f 48 ∧ f 50 = f 14 * f 14 ∧ f 51 = f 8 * f 50 ∧ f 52 = f 37 + f 51 ∧ f 53 = (f 52)⁻¹ ∧ f 54 = f 49 * f 53 ∧ f 55 = f 14 * f 54 ∧ f 56 = f 24 + f 55 ∧ f 57 = f 40 * f 56 ∧ f 58 = f 13 * f 57 ∧ f 59 = f 35 - f 58 ∧ f 60 = sel (f 20 < f 59) (f 35) (f 58) ∧ f 61 = f 34 - f 60 ∧ f 62 = sel (f 20 < f 61) (f 60) (f 34) ∧ f 63 = f 14 * f 62 ∧ f 64 = f 24 - f 63 ∧ f 65 = f 14 * f 64 ∧ f 66 = (f 18)⁻¹ ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = f 21 - f 41 := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 42 - f 9 := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = max (f 43) (f 20) := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 9 + f 42 := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = -f 45 := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 20 < f 46) (f 45) (f 20) := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 44 + f 47 := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 38 * f 48 := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 14 * f 14 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 8 * f 50 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 37 + f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (f 52)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 49 * f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 14 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 24 + f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 40 * f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 13 * f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 35 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 20 < f 59) (f 35) (f 58) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 34 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 20 < f 61) (f 60) (f 34) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 14 * f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 24 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 14 * f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = (f 18)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = f 65 * f 66 ∧ f 68 = f 21 - f 67 ∧ f 69 = f 68 - f 9 ∧ f 70 = max (f 69) (f 20) ∧ f 71 = f 9 + f 68 ∧ f 72 = -f 71 ∧ f 73 = sel (f 20 < f 72) (f 71) (f 20) ∧ f 74 = f 70 + f 73 ∧ f 75 = f 19 * f 74 ∧ f 76 = f 18 + f 51 ∧ f 77 = (f 76)⁻¹ ∧ f 78 = f 75 * f 77 ∧ f 79 = f 16 + f 78 ∧ f 80 = f 79 - f 62 ∧ f 81 = f 1 * f 12 ∧ f 82 = f 80 - f 81 ∧ f 83 = f 66 * f 82 ∧ f 84 = f 14 * f 83 ∧ f 85 = f 1 + f 84 ∧ f 86 = f 14 * f 85 ∧ f 87 = f 0 + f 86 ∧ f 88 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 89 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 90 = (((-3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 91 = f 90 - f 0 ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = f 65 * f 66 := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = f 21 - f 67 := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = f 68 - f 9 := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = max (f 69) (f 20) := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 9 + f 68 := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = -f 71 := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 20 < f 72) (f 71) (f 20) := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 70 + f 73 := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 19 * f 74 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 18 + f 51 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = (f 76)⁻¹ := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 75 * f 77 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 16 + f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 79 - f 62 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 1 * f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 80 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 66 * f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 14 * f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 1 + f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 14 * f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 0 + f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = (((-3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 90 - f 0 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = sel (f 20 < f 91) (f 88) (f 20) ∧ f 93 = f 88 - f 92 ∧ f 94 = f 0 - f 89 ∧ f 95 = sel (f 20 < f 94) (f 20) (f 93) ∧ f 96 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 97 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 98 = f 97 - f 1 ∧ f 99 = sel (f 20 < f 98) (f 88) (f 20) ∧ f 100 = f 88 - f 99 ∧ f 101 = f 1 - f 96 ∧ f 102 = sel (f 20 < f 101) (f 20) (f 100) ∧ f 103 = sel (f 20 < f 95) (f 102) (f 20) ∧ f 104 = -f 2 ∧ f 105 = sel (f 20 < f 104) (f 88) (f 20) ∧ f 106 = f 88 - f 105 ∧ f 107 = f 2 - f 88 ∧ f 108 = sel (f 20 < f 107) (f 20) (f 106) ∧ f 109 = sel (f 20 < f 103) (f 108) (f 20) ∧ f 110 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 111 = f 110 - f 7 ∧ f 112 = sel (f 20 < f 111) (f 88) (f 20) ∧ f 113 = f 88 - f 112 ∧ f 114 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 115 = f 7 - f 114 ∧ f 116 = sel (f 20 < f 115) (f 20) (f 113) ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 20 < f 91) (f 88) (f 20) := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = f 88 - f 92 := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = f 0 - f 89 := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 20 < f 94) (f 20) (f 93) := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 97 - f 1 := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 20 < f 98) (f 88) (f 20) := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 88 - f 99 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 1 - f 96 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 20 < f 101) (f 20) (f 100) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 20 < f 95) (f 102) (f 20) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = -f 2 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 20 < f 104) (f 88) (f 20) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 88 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 2 - f 88 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 20 < f 107) (f 20) (f 106) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 20 < f 103) (f 108) (f 20) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 110 - f 7 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 20 < f 111) (f 88) (f 20) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 88 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 7 - f 114 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 20 < f 115) (f 20) (f 113) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = sel (f 20 < f 109) (f 116) (f 20) ∧ f 118 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 119 = f 118 - f 8 ∧ f 120 = sel (f 20 < f 119) (f 88) (f 20) ∧ f 121 = f 88 - f 120 ∧ f 122 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 123 = f 8 - f 122 ∧ f 124 = sel (f 20 < f 123) (f 20) (f 121) ∧ f 125 = sel (f 20 < f 117) (f 124) (f 20) ∧ f 126 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 127 = f 126 - f 9 ∧ f 128 = sel (f 20 < f 127) (f 88) (f 20) ∧ f 129 = f 88 - f 128 ∧ f 130 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 131 = f 9 - f 130 ∧ f 132 = sel (f 20 < f 131) (f 20) (f 129) ∧ f 133 = sel (f 20 < f 125) (f 132) (f 20) ∧ f 134 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 135 = f 134 - f 10 ∧ f 136 = sel (f 20 < f 135) (f 88) (f 20) ∧ f 137 = f 88 - f 136 ∧ f 138 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 139 = f 10 - f 138 ∧ f 140 = sel (f 20 < f 139) (f 20) (f 137) ∧ f 141 = sel (f 20 < f 133) (f 140) (f 20) ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 20 < f 109) (f 116) (f 20) := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = f 118 - f 8 := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 20 < f 119) (f 88) (f 20) := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 88 - f 120 := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 8 - f 122 := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 20 < f 123) (f 20) (f 121) := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 20 < f 117) (f 124) (f 20) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = (((1) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 126 - f 9 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 20 < f 127) (f 88) (f 20) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 88 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 9 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 20 < f 131) (f 20) (f 129) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 20 < f 125) (f 132) (f 20) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 134 - f 10 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 20 < f 135) (f 88) (f 20) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 88 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 10 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 20 < f 139) (f 20) (f 137) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 20 < f 133) (f 140) (f 20) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = f 130 - f 11 ∧ f 143 = sel (f 20 < f 142) (f 88) (f 20) ∧ f 144 = f 88 - f 143 ∧ f 145 = (((7) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 146 = f 11 - f 145 ∧ f 147 = sel (f 20 < f 146) (f 20) (f 144) ∧ f 148 = sel (f 20 < f 141) (f 147) (f 20) ∧ f 149 = f 134 - f 12 ∧ f 150 = sel (f 20 < f 149) (f 88) (f 20) ∧ f 151 = f 88 - f 150 ∧ f 152 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 153 = f 12 - f 152 ∧ f 154 = sel (f 20 < f 153) (f 20) (f 151) ∧ f 155 = sel (f 20 < f 148) (f 154) (f 20) ∧ f 156 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 157 = f 156 - f 13 ∧ f 158 = sel (f 20 < f 157) (f 88) (f 20) ∧ f 159 = f 88 - f 158 ∧ f 160 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 161 = f 13 - f 160 ∧ f 162 = sel (f 20 < f 161) (f 20) (f 159) ∧ f 163 = sel (f 20 < f 155) (f 162) (f 20) ∧ f 164 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 165 = f 164 - f 14 ∧ f 166 = sel (f 20 < f 165) (f 88) (f 20) ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = f 130 - f 11 := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 20 < f 142) (f 88) (f 20) := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = f 88 - f 143 := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = (((7) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 11 - f 145 := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 20 < f 146) (f 20) (f 144) := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 20 < f 141) (f 147) (f 20) := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 134 - f 12 := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 20 < f 149) (f 88) (f 20) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 88 - f 150 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 12 - f 152 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 20 < f 153) (f 20) (f 151) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 20 < f 148) (f 154) (f 20) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 156 - f 13 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 20 < f 157) (f 88) (f 20) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 88 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 13 - f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 20 < f 161) (f 20) (f 159) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 20 < f 155) (f 162) (f 20) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 164 - f 14 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 20 < f 165) (f 88) (f 20) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = f 88 - f 166 ∧ f 168 = f 14 - f 130 ∧ f 169 = sel (f 20 < f 168) (f 20) (f 167) ∧ f 170 = sel (f 20 < f 163) (f 169) (f 20) ∧ f 171 = f 90 - f 15 ∧ f 172 = sel (f 20 < f 171) (f 88) (f 20) ∧ f 173 = f 88 - f 172 ∧ f 174 = f 15 - f 89 ∧ f 175 = sel (f 20 < f 174) (f 20) (f 173) ∧ f 176 = sel (f 20 < f 170) (f 175) (f 20) ∧ f 177 = (((80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 178 = (((-80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 179 = f 178 - f 16 ∧ f 180 = sel (f 20 < f 179) (f 88) (f 20) ∧ f 181 = f 88 - f 180 ∧ f 182 = f 16 - f 177 ∧ f 183 = sel (f 20 < f 182) (f 20) (f 181) ∧ f 184 = sel (f 20 < f 176) (f 183) (f 20) ∧ f 185 = f 91 - f 86 ∧ f 186 = sel (f 20 < f 185) (f 88) (f 20) ∧ f 187 = f 88 - f 186 ∧ f 188 = sel (f 20 < f 184) (f 187) (f 20) ∧ f 189 = f 89 - f 0 ∧ f 190 = f 86 - f 189 ∧ f 191 = sel (f 20 < f 190) (f 88) (f 20) ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = f 88 - f 166 := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 14 - f 130 := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 20 < f 168) (f 20) (f 167) := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 20 < f 163) (f 169) (f 20) := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 90 - f 15 := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 20 < f 171) (f 88) (f 20) := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 88 - f 172 := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 15 - f 89 := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 20 < f 174) (f 20) (f 173) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = sel (f 20 < f 170) (f 175) (f 20) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = (((80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = (((-80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 178 - f 16 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = sel (f 20 < f 179) (f 88) (f 20) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 88 - f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 16 - f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 20 < f 182) (f 20) (f 181) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 20 < f 176) (f 183) (f 20) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 91 - f 86 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 20 < f 185) (f 88) (f 20) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 88 - f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 20 < f 184) (f 187) (f 20) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 89 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 86 - f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 20 < f 190) (f 88) (f 20) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = f 88 - f 191 ∧ f 193 = sel (f 20 < f 188) (f 192) (f 20) ∧ f 194 = f 98 - f 84 ∧ f 195 = sel (f 20 < f 194) (f 88) (f 20) ∧ f 196 = f 88 - f 195 ∧ f 197 = sel (f 20 < f 193) (f 196) (f 20) ∧ f 198 = f 96 - f 1 ∧ f 199 = f 84 - f 198 ∧ f 200 = sel (f 20 < f 199) (f 88) (f 20) ∧ f 201 = f 88 - f 200 ∧ f 202 = sel (f 20 < f 197) (f 201) (f 20) ∧ f 203 = |f 0| ∧ f 204 = |f 1| ∧ f 205 = f 203 + f 204 ∧ f 206 = |f 2| ∧ f 207 = f 205 + f 206 ∧ f 208 = |f 6| ∧ f 209 = f 207 + f 208 ∧ f 210 = |f 7| ∧ f 211 = f 209 + f 210 ∧ f 212 = |f 8| ∧ f 213 = f 211 + f 212 ∧ f 214 = |f 9| ∧ f 215 = f 213 + f 214 ∧ f 216 = |f 10| ∧ True := (k7 E).1
theorem r192 (E : Eqs s u f) : f 192 = f 88 - f 191 := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 20 < f 188) (f 192) (f 20) := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = f 98 - f 84 := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 20 < f 194) (f 88) (f 20) := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 88 - f 195 := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 20 < f 193) (f 196) (f 20) := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 96 - f 1 := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 84 - f 198 := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 20 < f 199) (f 88) (f 20) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 88 - f 200 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 20 < f 197) (f 201) (f 20) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 203 + f 204 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 205 + f 206 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = |f 6| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 207 + f 208 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 209 + f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 211 + f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 213 + f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 217 = f 215 + f 216 ∧ f 218 = |f 11| ∧ f 219 = f 217 + f 218 ∧ f 220 = |f 12| ∧ f 221 = f 219 + f 220 ∧ f 222 = |f 13| ∧ f 223 = f 221 + f 222 ∧ f 224 = |f 14| ∧ f 225 = f 223 + f 224 ∧ f 226 = |f 15| ∧ f 227 = f 225 + f 226 ∧ f 228 = |f 16| ∧ f 229 = f 227 + f 228 ∧ f 230 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 231 = f 230 - f 229 ∧ f 232 = sel (f 20 < f 231) (f 88) (f 20) ∧ f 233 = -f 6 ∧ f 234 = sel (f 20 < f 233) (f 20) (f 232) ∧ f 235 = sel (f 20 < f 6) (f 20) (f 234) ∧ f 236 = sel (f 20 < f 235) (f 202) (f 20) ∧ f 237 = sel (f 20 < f 236) (f 87) (f 0) ∧ f 238 = sel (f 20 < f 236) (f 85) (f 1) ∧ f 239 = f 15 - f 87 ∧ f 240 = |f 239| ∧ f 241 = f 240 - f 9 ∧ True := (k8 E).1
theorem r217 (E : Eqs s u f) : f 217 = f 215 + f 216 := (S8 E).1
theorem r218 (E : Eqs s u f) : f 218 = |f 11| := (S8 E).2.1
theorem r219 (E : Eqs s u f) : f 219 = f 217 + f 218 := (S8 E).2.2.1
theorem r220 (E : Eqs s u f) : f 220 = |f 12| := (S8 E).2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = f 219 + f 220 := (S8 E).2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = |f 13| := (S8 E).2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = f 221 + f 222 := (S8 E).2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = |f 14| := (S8 E).2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 223 + f 224 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 225 + f 226 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 227 + f 228 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 230 - f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = sel (f 20 < f 231) (f 88) (f 20) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = -f 6 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = sel (f 20 < f 233) (f 20) (f 232) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = sel (f 20 < f 6) (f 20) (f 234) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = sel (f 20 < f 235) (f 202) (f 20) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = sel (f 20 < f 236) (f 87) (f 0) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = sel (f 20 < f 236) (f 85) (f 1) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 15 - f 87 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = |f 239| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 240 - f 9 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 242 = sel (f 20 < f 241) (f 2) (f 88) ∧ f 243 = sel (f 20 < f 236) (f 242) (f 2) ∧ f 244 = sel (f 20 < f 236) (f 78) (f 3) ∧ f 245 = sel (f 20 < f 236) (f 62) (f 4) ∧ f 246 = f 62 * f 85 ∧ f 247 = f 85 * f 85 ∧ f 248 = f 12 * f 247 ∧ f 249 = f 246 + f 248 ∧ f 250 = sel (f 20 < f 236) (f 249) (f 5) ∧ f 251 = sel (f 20 < f 236) (f 20) (f 88) ∧ f 252 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 253 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) ∧ f 254 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 255 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 256 = (((3152519739159347) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 257 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a9 E
theorem r242 (E : Eqs s u f) : f 242 = sel (f 20 < f 241) (f 2) (f 88) := (S9 E).1
theorem r243 (E : Eqs s u f) : f 243 = sel (f 20 < f 236) (f 242) (f 2) := (S9 E).2.1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 20 < f 236) (f 78) (f 3) := (S9 E).2.2.1
theorem r245 (E : Eqs s u f) : f 245 = sel (f 20 < f 236) (f 62) (f 4) := (S9 E).2.2.2.1
theorem r246 (E : Eqs s u f) : f 246 = f 62 * f 85 := (S9 E).2.2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = f 85 * f 85 := (S9 E).2.2.2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = f 12 * f 247 := (S9 E).2.2.2.2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = f 246 + f 248 := (S9 E).2.2.2.2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = sel (f 20 < f 236) (f 249) (f 5) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = sel (f 20 < f 236) (f 20) (f 88) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = (((7378697629483821) : ℤ) : ℝ) / ((36893488147419103232 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = (((3152519739159347) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n20 (E : Eqs s u f) : f 20 = (0:ℝ) := lit_of (r20 E) (by norm_num)
theorem n88 (E : Eqs s u f) : f 88 = (1:ℝ) := lit_of (r88 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (3:ℝ) := lit_of (r89 E) (by norm_num)
theorem n90 (E : Eqs s u f) : f 90 = (-3:ℝ) := lit_of (r90 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (4:ℝ) := lit_of (r96 E) (by norm_num)
theorem n97 (E : Eqs s u f) : f 97 = (-4:ℝ) := lit_of (r97 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (1/100:ℝ) := lit_of (r110 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (5:ℝ) := lit_of (r114 E) (by norm_num)
theorem n118 (E : Eqs s u f) : f 118 = (1000:ℝ) := lit_of (r118 E) (by norm_num)
theorem n122 (E : Eqs s u f) : f 122 = (50000:ℝ) := lit_of (r122 E) (by norm_num)
theorem n126 (E : Eqs s u f) : f 126 = (1/5000:ℝ) := lit_of (r126 E) (by norm_num)
theorem n130 (E : Eqs s u f) : f 130 = (1/50:ℝ) := lit_of (r130 E) (by norm_num)
theorem n134 (E : Eqs s u f) : f 134 = (1/20:ℝ) := lit_of (r134 E) (by norm_num)
theorem n138 (E : Eqs s u f) : f 138 = (10:ℝ) := lit_of (r138 E) (by norm_num)
theorem n145 (E : Eqs s u f) : f 145 = (7/20:ℝ) := lit_of (r145 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (25:ℝ) := lit_of (r152 E) (by norm_num)
theorem n156 (E : Eqs s u f) : f 156 = (50:ℝ) := lit_of (r156 E) (by norm_num)
theorem n160 (E : Eqs s u f) : f 160 = (5000:ℝ) := lit_of (r160 E) (by norm_num)
theorem n164 (E : Eqs s u f) : f 164 = (1/100000:ℝ) := lit_of (r164 E) (by norm_num)
theorem n177 (E : Eqs s u f) : f 177 = (80:ℝ) := lit_of (r177 E) (by norm_num)
theorem n178 (E : Eqs s u f) : f 178 = (-80:ℝ) := lit_of (r178 E) (by norm_num)
theorem n230 (E : Eqs s u f) : f 230 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r230 E) (by norm_num)
theorem n252 (E : Eqs s u f) : f 252 = (5764607523034235/576460752303423488:ℝ) := lit_of (r252 E) (by norm_num)
theorem n253 (E : Eqs s u f) : f 253 = (7378697629483821/36893488147419103232:ℝ) := lit_of (r253 E) (by norm_num)
theorem n254 (E : Eqs s u f) : f 254 = (5764607523034235/288230376151711744:ℝ) := lit_of (r254 E) (by norm_num)
theorem n255 (E : Eqs s u f) : f 255 = (3602879701896397/72057594037927936:ℝ) := lit_of (r255 E) (by norm_num)
theorem n256 (E : Eqs s u f) : f 256 = (3152519739159347/9007199254740992:ℝ) := lit_of (r256 E) (by norm_num)
theorem n257 (E : Eqs s u f) : f 257 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r257 E) (by norm_num)
def P92 (f : ℕ → ℝ) : Prop := (f 20 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n88 E) (n20 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n88 E) (b92 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 94) ∧ P93 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n20 E) (b93 E)
def P99 (f : ℕ → ℝ) : Prop := (f 20 < f 98)
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_if (r99 E) (n88 E) (n20 E) Iff.rfl
def P100 (f : ℕ → ℝ) : Prop := ¬P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_not (r100 E) (n88 E) (b99 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 101) ∧ P100 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n20 E) (b100 E)
def P103 (f : ℕ → ℝ) : Prop := P95 f ∧ P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and (r103 E) ((gt_zero (n20 E) rfl).trans (says_pos (b95 E))) (b102 E) (n20 E)
def P105 (f : ℕ → ℝ) : Prop := (f 20 < f 104)
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_if (r105 E) (n88 E) (n20 E) Iff.rfl
def P106 (f : ℕ → ℝ) : Prop := ¬P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_not (r106 E) (n88 E) (b105 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 107) ∧ P106 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n20 E) (b106 E)
def P109 (f : ℕ → ℝ) : Prop := P103 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n20 E) rfl).trans (says_pos (b103 E))) (b108 E) (n20 E)
def P112 (f : ℕ → ℝ) : Prop := (f 20 < f 111)
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_if (r112 E) (n88 E) (n20 E) Iff.rfl
def P113 (f : ℕ → ℝ) : Prop := ¬P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_not (r113 E) (n88 E) (b112 E)
def P116 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 115) ∧ P113 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and_not (r116 E) Iff.rfl (n20 E) (b113 E)
def P117 (f : ℕ → ℝ) : Prop := P109 f ∧ P116 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_and (r117 E) ((gt_zero (n20 E) rfl).trans (says_pos (b109 E))) (b116 E) (n20 E)
def P120 (f : ℕ → ℝ) : Prop := (f 20 < f 119)
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_if (r120 E) (n88 E) (n20 E) Iff.rfl
def P121 (f : ℕ → ℝ) : Prop := ¬P120 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_not (r121 E) (n88 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 123) ∧ P121 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and_not (r124 E) Iff.rfl (n20 E) (b121 E)
def P125 (f : ℕ → ℝ) : Prop := P117 f ∧ P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and (r125 E) ((gt_zero (n20 E) rfl).trans (says_pos (b117 E))) (b124 E) (n20 E)
def P128 (f : ℕ → ℝ) : Prop := (f 20 < f 127)
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_if (r128 E) (n88 E) (n20 E) Iff.rfl
def P129 (f : ℕ → ℝ) : Prop := ¬P128 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_not (r129 E) (n88 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 131) ∧ P129 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and_not (r132 E) Iff.rfl (n20 E) (b129 E)
def P133 (f : ℕ → ℝ) : Prop := P125 f ∧ P132 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and (r133 E) ((gt_zero (n20 E) rfl).trans (says_pos (b125 E))) (b132 E) (n20 E)
def P136 (f : ℕ → ℝ) : Prop := (f 20 < f 135)
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_if (r136 E) (n88 E) (n20 E) Iff.rfl
def P137 (f : ℕ → ℝ) : Prop := ¬P136 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_not (r137 E) (n88 E) (b136 E)
def P140 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 139) ∧ P137 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and_not (r140 E) Iff.rfl (n20 E) (b137 E)
def P141 (f : ℕ → ℝ) : Prop := P133 f ∧ P140 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and (r141 E) ((gt_zero (n20 E) rfl).trans (says_pos (b133 E))) (b140 E) (n20 E)
def P143 (f : ℕ → ℝ) : Prop := (f 20 < f 142)
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_if (r143 E) (n88 E) (n20 E) Iff.rfl
def P144 (f : ℕ → ℝ) : Prop := ¬P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_not (r144 E) (n88 E) (b143 E)
def P147 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 146) ∧ P144 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and_not (r147 E) Iff.rfl (n20 E) (b144 E)
def P148 (f : ℕ → ℝ) : Prop := P141 f ∧ P147 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and (r148 E) ((gt_zero (n20 E) rfl).trans (says_pos (b141 E))) (b147 E) (n20 E)
def P150 (f : ℕ → ℝ) : Prop := (f 20 < f 149)
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_if (r150 E) (n88 E) (n20 E) Iff.rfl
def P151 (f : ℕ → ℝ) : Prop := ¬P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_not (r151 E) (n88 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 153) ∧ P151 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and_not (r154 E) Iff.rfl (n20 E) (b151 E)
def P155 (f : ℕ → ℝ) : Prop := P148 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n20 E) rfl).trans (says_pos (b148 E))) (b154 E) (n20 E)
def P158 (f : ℕ → ℝ) : Prop := (f 20 < f 157)
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_if (r158 E) (n88 E) (n20 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_not (r159 E) (n88 E) (b158 E)
def P162 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 161) ∧ P159 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_and_not (r162 E) Iff.rfl (n20 E) (b159 E)
def P163 (f : ℕ → ℝ) : Prop := P155 f ∧ P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_and (r163 E) ((gt_zero (n20 E) rfl).trans (says_pos (b155 E))) (b162 E) (n20 E)
def P166 (f : ℕ → ℝ) : Prop := (f 20 < f 165)
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_if (r166 E) (n88 E) (n20 E) Iff.rfl
def P167 (f : ℕ → ℝ) : Prop := ¬P166 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_not (r167 E) (n88 E) (b166 E)
def P169 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 168) ∧ P167 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and_not (r169 E) Iff.rfl (n20 E) (b167 E)
def P170 (f : ℕ → ℝ) : Prop := P163 f ∧ P169 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_and (r170 E) ((gt_zero (n20 E) rfl).trans (says_pos (b163 E))) (b169 E) (n20 E)
def P172 (f : ℕ → ℝ) : Prop := (f 20 < f 171)
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_if (r172 E) (n88 E) (n20 E) Iff.rfl
def P173 (f : ℕ → ℝ) : Prop := ¬P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_not (r173 E) (n88 E) (b172 E)
def P175 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 174) ∧ P173 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and_not (r175 E) Iff.rfl (n20 E) (b173 E)
def P176 (f : ℕ → ℝ) : Prop := P170 f ∧ P175 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_and (r176 E) ((gt_zero (n20 E) rfl).trans (says_pos (b170 E))) (b175 E) (n20 E)
def P180 (f : ℕ → ℝ) : Prop := (f 20 < f 179)
theorem b180 (E : Eqs s u f) : Says (f 180) (P180 f) := says_if (r180 E) (n88 E) (n20 E) Iff.rfl
def P181 (f : ℕ → ℝ) : Prop := ¬P180 f
theorem b181 (E : Eqs s u f) : Says (f 181) (P181 f) := says_not (r181 E) (n88 E) (b180 E)
def P183 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 182) ∧ P181 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_and_not (r183 E) Iff.rfl (n20 E) (b181 E)
def P184 (f : ℕ → ℝ) : Prop := P176 f ∧ P183 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_and (r184 E) ((gt_zero (n20 E) rfl).trans (says_pos (b176 E))) (b183 E) (n20 E)
def P186 (f : ℕ → ℝ) : Prop := (f 20 < f 185)
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_if (r186 E) (n88 E) (n20 E) Iff.rfl
def P187 (f : ℕ → ℝ) : Prop := ¬P186 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_not (r187 E) (n88 E) (b186 E)
def P188 (f : ℕ → ℝ) : Prop := P184 f ∧ P187 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and (r188 E) ((gt_zero (n20 E) rfl).trans (says_pos (b184 E))) (b187 E) (n20 E)
def P191 (f : ℕ → ℝ) : Prop := (f 20 < f 190)
theorem b191 (E : Eqs s u f) : Says (f 191) (P191 f) := says_if (r191 E) (n88 E) (n20 E) Iff.rfl
def P192 (f : ℕ → ℝ) : Prop := ¬P191 f
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_not (r192 E) (n88 E) (b191 E)
def P193 (f : ℕ → ℝ) : Prop := P188 f ∧ P192 f
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_and (r193 E) ((gt_zero (n20 E) rfl).trans (says_pos (b188 E))) (b192 E) (n20 E)
def P195 (f : ℕ → ℝ) : Prop := (f 20 < f 194)
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_if (r195 E) (n88 E) (n20 E) Iff.rfl
def P196 (f : ℕ → ℝ) : Prop := ¬P195 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_not (r196 E) (n88 E) (b195 E)
def P197 (f : ℕ → ℝ) : Prop := P193 f ∧ P196 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_and (r197 E) ((gt_zero (n20 E) rfl).trans (says_pos (b193 E))) (b196 E) (n20 E)
def P200 (f : ℕ → ℝ) : Prop := (f 20 < f 199)
theorem b200 (E : Eqs s u f) : Says (f 200) (P200 f) := says_if (r200 E) (n88 E) (n20 E) Iff.rfl
def P201 (f : ℕ → ℝ) : Prop := ¬P200 f
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_not (r201 E) (n88 E) (b200 E)
def P202 (f : ℕ → ℝ) : Prop := P197 f ∧ P201 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_and (r202 E) ((gt_zero (n20 E) rfl).trans (says_pos (b197 E))) (b201 E) (n20 E)
def P232 (f : ℕ → ℝ) : Prop := (f 20 < f 231)
theorem b232 (E : Eqs s u f) : Says (f 232) (P232 f) := says_if (r232 E) (n88 E) (n20 E) Iff.rfl
def P234 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 233) ∧ P232 f
theorem b234 (E : Eqs s u f) : Says (f 234) (P234 f) := says_and_not (r234 E) Iff.rfl (n20 E) (b232 E)
def P235 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 6) ∧ P234 f
theorem b235 (E : Eqs s u f) : Says (f 235) (P235 f) := says_and_not (r235 E) Iff.rfl (n20 E) (b234 E)
def P236 (f : ℕ → ℝ) : Prop := P235 f ∧ P202 f
theorem b236 (E : Eqs s u f) : Says (f 236) (P236 f) := says_and (r236 E) ((gt_zero (n20 E) rfl).trans (says_pos (b235 E))) (b202 E) (n20 E)
def P251 (f : ℕ → ℝ) : Prop := ¬P236 f
theorem b251 (E : Eqs s u f) : Says (f 251) (P251 f) := says_unless (r251 E) (n20 E) (n88 E) ((gt_zero (n20 E) rfl).trans (says_pos (b236 E)))
noncomputable def p91 (s u : ℕ → ℝ) : ℝ := ((-3:ℝ) - (s 0))
theorem t91 (E : Eqs s u f) : f 91 = (p91 s u) := (sub_of (r91 E) (n90 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 20 < f 91) ↔ ((-3:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (t91 E)))
theorem g1 (E : Eqs s u f) : ¬(f 20 < f 94) ↔ ((s 0) ≤ (3:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r94 E) (l0 E) (n89 E))))
noncomputable def p98 (s u : ℕ → ℝ) : ℝ := ((-4:ℝ) - (s 1))
theorem t98 (E : Eqs s u f) : f 98 = (p98 s u) := (sub_of (r98 E) (n97 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 20 < f 98) ↔ ((-4:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (t98 E)))
theorem g3 (E : Eqs s u f) : ¬(f 20 < f 101) ↔ ((s 1) ≤ (4:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r101 E) (l1 E) (n96 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 20 < f 104) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((neg_of (r104 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 20 < f 107) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r107 E) (l2 E) (n88 E))))
theorem g6 (E : Eqs s u f) : ¬(f 20 < f 111) ↔ ((1/100:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r111 E) (n110 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 20 < f 115) ↔ ((u 0) ≤ (5:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r115 E) (l7 E) (n114 E))))
theorem g8 (E : Eqs s u f) : ¬(f 20 < f 119) ↔ ((1000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r119 E) (n118 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 20 < f 123) ↔ ((u 1) ≤ (50000:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r123 E) (l8 E) (n122 E))))
theorem g10 (E : Eqs s u f) : ¬(f 20 < f 127) ↔ ((1/5000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r127 E) (n126 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 20 < f 131) ↔ ((u 2) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r131 E) (l9 E) (n130 E))))
theorem g12 (E : Eqs s u f) : ¬(f 20 < f 135) ↔ ((1/20:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r135 E) (n134 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 20 < f 139) ↔ ((u 3) ≤ (10:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r139 E) (l10 E) (n138 E))))
theorem g14 (E : Eqs s u f) : ¬(f 20 < f 142) ↔ ((1/50:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r142 E) (n130 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 20 < f 146) ↔ ((u 4) ≤ (7/20:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r146 E) (l11 E) (n145 E))))
theorem g16 (E : Eqs s u f) : ¬(f 20 < f 149) ↔ ((1/20:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r149 E) (n134 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 20 < f 153) ↔ ((u 5) ≤ (25:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r153 E) (l12 E) (n152 E))))
theorem g18 (E : Eqs s u f) : ¬(f 20 < f 157) ↔ ((50:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r157 E) (n156 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 20 < f 161) ↔ ((u 6) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r161 E) (l13 E) (n160 E))))
theorem g20 (E : Eqs s u f) : ¬(f 20 < f 165) ↔ ((1/100000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r165 E) (n164 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 20 < f 168) ↔ ((u 7) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r168 E) (l14 E) (n130 E))))
theorem g22 (E : Eqs s u f) : ¬(f 20 < f 171) ↔ ((-3:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r171 E) (n90 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 20 < f 174) ↔ ((u 8) ≤ (3:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r174 E) (l15 E) (n89 E))))
theorem g24 (E : Eqs s u f) : ¬(f 20 < f 179) ↔ ((-80:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r179 E) (n178 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 20 < f 182) ↔ ((u 9) ≤ (80:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r182 E) (l16 E) (n177 E))))
theorem g26 (E : Eqs s u f) : ¬(f 20 < f 233) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((neg_of (r233 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 20 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 x2 : ℝ) : (x0 + (x1 * x2)) = (x0 + (x2 * x1)) := by field_identity
theorem t18 (E : Eqs s u f) : f 18 = (c0 s u) := ((add_of (r18 E) (l7 E) (mul_of (r17 E) (l12 E) (l14 E))).trans (e2 (u 0) (u 5) (u 7)))
noncomputable def p66 (s u : ℕ → ℝ) : ℝ := ((c0 s u)⁻¹)
theorem t66 (E : Eqs s u f) : f 66 = (p66 s u) := (rcp_of (r66 E) (t18 E))
theorem t21 (E : Eqs s u f) : f 21 = (c2 s u) := (sub_of (r21 E) (l15 E) (l0 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x2 * x3)) := by field_identity
theorem t24 (E : Eqs s u f) : f 24 = (c5 s u) := ((add_of (r24 E) (mul_of (r22 E) (l1 E) (l7 E)) (mul_of (r23 E) (l14 E) (l16 E))).trans (e3 (s 1) (u 0) (u 7) (u 9)))
theorem t27 (E : Eqs s u f) : f 27 = (max (0:ℝ) ((c2 s u) - (u 2))) := ((max_of (r27 E) (sub_of (r26 E) (t21 E) (l9 E)) (n20 E)).trans (max_comm _ _))
noncomputable def p28 (s u : ℕ → ℝ) : ℝ := ((u 2) + (c2 s u))
theorem t28 (E : Eqs s u f) : f 28 = (p28 s u) := (add_of (r28 E) (l9 E) (t21 E))
theorem e4 (x0 x1 : ℝ) : (-(x0 + x1)) = ((0:ℝ) - (x1 + x0)) := by field_identity
theorem e5 (x0 x1 : ℝ) : (x0 + x1) = (x1 + x0) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (min (0:ℝ) ((c2 s u) + (u 2))) := ((min_sel (r30 E) (n20 E) ((neg_of (r29 E) (t28 E)).trans (e4 (u 2) (c2 s u))) ((t28 E).trans (e5 (u 2) (c2 s u))) (n20 E)))
theorem t31 (E : Eqs s u f) : f 31 = (c3 s u) := (add_of (r31 E) (t27 E) (t30 E))
theorem t32 (E : Eqs s u f) : f 32 = (abs (c3 s u)) := (abs_of (r32 E) (t31 E))
theorem e6 (x0 x1 x2 x3 : ℝ) : (x0 + ((x1 * x2) * x3)) = (x0 + ((x2 * x1) * x3)) := by field_identity
theorem t34 (E : Eqs s u f) : f 34 = (c4 s u) := ((add_of (r34 E) (l10 E) (mul_of (r33 E) (mul_of (r25 E) (l8 E) (l11 E)) (t32 E))).trans (e6 (u 3) (u 1) (u 4) (abs (c3 s u))))
noncomputable def p35 (s u : ℕ → ℝ) : ℝ := (-(c4 s u))
theorem t35 (E : Eqs s u f) : f 35 = (p35 s u) := (neg_of (r35 E) (t34 E))
theorem t37 (E : Eqs s u f) : f 37 = (c1 s u) := ((add_of (r37 E) (t18 E) (mul_of (r36 E) (l13 E) (l14 E))).trans (e2 (c0 s u) (u 6) (u 7)))
noncomputable def p40 (s u : ℕ → ℝ) : ℝ := ((c1 s u)⁻¹)
theorem t40 (E : Eqs s u f) : f 40 = (p40 s u) := (rcp_of (r40 E) (t37 E))
theorem e7 (x0 x1 x2 x3 : ℝ) : (x0 - ((x1 * x2) * (x3⁻¹))) = (x0 - ((x1 * x2) / x3)) := by field_identity
theorem t42 (E : Eqs s u f) : f 42 = (c6 s u) := ((sub_of (r42 E) (t21 E) (mul_of (r41 E) (mul_of (r39 E) (l14 E) (t24 E)) (t40 E))).trans (e7 (c2 s u) (u 7) (c5 s u) (c1 s u)))
theorem t44 (E : Eqs s u f) : f 44 = (max (0:ℝ) ((c6 s u) - (u 2))) := ((max_of (r44 E) (sub_of (r43 E) (t42 E) (l9 E)) (n20 E)).trans (max_comm _ _))
noncomputable def p45 (s u : ℕ → ℝ) : ℝ := ((u 2) + (c6 s u))
theorem t45 (E : Eqs s u f) : f 45 = (p45 s u) := (add_of (r45 E) (l9 E) (t42 E))
theorem t47 (E : Eqs s u f) : f 47 = (min (0:ℝ) ((c6 s u) + (u 2))) := ((min_sel (r47 E) (n20 E) ((neg_of (r46 E) (t45 E)).trans (e4 (u 2) (c6 s u))) ((t45 E).trans (e5 (u 2) (c6 s u))) (n20 E)))
theorem t48 (E : Eqs s u f) : f 48 = (c7 s u) := (add_of (r48 E) (t44 E) (t47 E))
noncomputable def p51 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((u 7) * (u 7)))
theorem t51 (E : Eqs s u f) : f 51 = (p51 s u) := (mul_of (r51 E) (l8 E) (mul_of (r50 E) (l14 E) (l14 E)))
theorem e8 (x0 x1 x2 x3 : ℝ) : (((x0 * x1) * x2) * ((x1 + (x0 * (x3 * x3)))⁻¹)) = (((x0 * x1) * x2) / (x1 + ((x3 ^ 2) * x0))) := by field_identity
theorem t54 (E : Eqs s u f) : f 54 = (c8 s u) := ((mul_of (r54 E) (mul_of (r49 E) (mul_of (r38 E) (l8 E) (t37 E)) (t48 E)) (rcp_of (r53 E) (add_of (r52 E) (t37 E) (t51 E)))).trans (e8 (u 1) (c1 s u) (c7 s u) (u 7)))
theorem e9 (x0 x1 x2 x3 : ℝ) : ((x0⁻¹) * (x1 + (x2 * x3))) = ((x1 + (x2 * x3)) / x0) := by field_identity
theorem t57 (E : Eqs s u f) : f 57 = (c9 s u) := ((mul_of (r57 E) (t40 E) (add_of (r56 E) (t24 E) (mul_of (r55 E) (l14 E) (t54 E)))).trans (e9 (c1 s u) (c5 s u) (u 7) (c8 s u)))
theorem t58 (E : Eqs s u f) : f 58 = (c10 s u) := (mul_of (r58 E) (l13 E) (t57 E))
theorem t60 (E : Eqs s u f) : f 60 = (max (-(c4 s u)) (c10 s u)) := ((max_sel (r60 E) (n20 E) (sub_of (r59 E) (t35 E) (t58 E)) (t35 E) (t58 E)))
theorem t62 (E : Eqs s u f) : f 62 = (c11 s u) := ((min_sel (r62 E) (n20 E) (sub_of (r61 E) (t34 E) (t60 E)) (t60 E) (t34 E)))
theorem t64 (E : Eqs s u f) : f 64 = (c12 s u) := (sub_of (r64 E) (t24 E) (mul_of (r63 E) (l14 E) (t62 E)))
theorem t68 (E : Eqs s u f) : f 68 = (c13 s u) := ((sub_of (r68 E) (t21 E) (mul_of (r67 E) (mul_of (r65 E) (l14 E) (t64 E)) (t66 E))).trans (e7 (c2 s u) (u 7) (c12 s u) (c0 s u)))
theorem t70 (E : Eqs s u f) : f 70 = (max (0:ℝ) ((c13 s u) - (u 2))) := ((max_of (r70 E) (sub_of (r69 E) (t68 E) (l9 E)) (n20 E)).trans (max_comm _ _))
noncomputable def p71 (s u : ℕ → ℝ) : ℝ := ((u 2) + (c13 s u))
theorem t71 (E : Eqs s u f) : f 71 = (p71 s u) := (add_of (r71 E) (l9 E) (t68 E))
theorem t73 (E : Eqs s u f) : f 73 = (min (0:ℝ) ((c13 s u) + (u 2))) := ((min_sel (r73 E) (n20 E) ((neg_of (r72 E) (t71 E)).trans (e4 (u 2) (c13 s u))) ((t71 E).trans (e5 (u 2) (c13 s u))) (n20 E)))
theorem t74 (E : Eqs s u f) : f 74 = (c14 s u) := (add_of (r74 E) (t70 E) (t73 E))
theorem e10 (x0 x1 x2 : ℝ) : (x0 + (x1 * (x2 * x2))) = (x0 + ((x2 ^ 2) * x1)) := by field_identity
theorem t76 (E : Eqs s u f) : f 76 = (c15 s u) := ((add_of (r76 E) (t18 E) (t51 E)).trans (e10 (c0 s u) (u 1) (u 7)))
theorem e11 (x0 x1 x2 x3 : ℝ) : (((x0 * x1) * x2) * (x3⁻¹)) = (((x0 * x1) * x2) / x3) := by field_identity
theorem t78 (E : Eqs s u f) : f 78 = (c16 s u) := ((mul_of (r78 E) (mul_of (r75 E) (mul_of (r19 E) (l8 E) (t18 E)) (t74 E)) (rcp_of (r77 E) (t76 E))).trans (e11 (u 1) (c0 s u) (c14 s u) (c15 s u)))
theorem e12 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0⁻¹) * (((x1 + x2) - x3) - (x4 * x5))) = ((((x2 + x1) - x3) - (x5 * x4)) / x0) := by field_identity
theorem t83 (E : Eqs s u f) : f 83 = (c17 s u) := ((mul_of (r83 E) (t66 E) (sub_of (r82 E) (sub_of (r80 E) (add_of (r79 E) (l16 E) (t78 E)) (t62 E)) (mul_of (r81 E) (l1 E) (l12 E)))).trans (e12 (c0 s u) (u 9) (c16 s u) (c11 s u) (s 1) (u 5)))
noncomputable def p84 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c17 s u))
theorem t84 (E : Eqs s u f) : f 84 = (p84 s u) := (mul_of (r84 E) (l14 E) (t83 E))
theorem t85 (E : Eqs s u f) : f 85 = (c18 s u) := (add_of (r85 E) (l1 E) (t84 E))
noncomputable def p86 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c18 s u))
theorem t86 (E : Eqs s u f) : f 86 = (p86 s u) := (mul_of (r86 E) (l14 E) (t85 E))
theorem g28 (E : Eqs s u f) : ¬(f 20 < f 185) ↔ (((-3:ℝ) - (s 0)) ≤ ((u 7) * (c19 s u))) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r185 E) (t91 E) (t86 E))))
theorem g29 (E : Eqs s u f) : ¬(f 20 < f 190) ↔ (((u 7) * (c19 s u)) ≤ ((3:ℝ) - (s 0))) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r190 E) (t86 E) (sub_of (r189 E) (n89 E) (l0 E)))))
theorem g30 (E : Eqs s u f) : ¬(f 20 < f 194) ↔ (((-4:ℝ) - (s 1)) ≤ ((u 7) * (c17 s u))) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r194 E) (t98 E) (t84 E))))
theorem g31 (E : Eqs s u f) : ¬(f 20 < f 199) ↔ (((u 7) * (c17 s u)) ≤ ((4:ℝ) - (s 1))) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r199 E) (t84 E) (sub_of (r198 E) (n96 E) (l1 E)))))
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (3:ℝ) := abs_le_of (r203 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (4:ℝ) := abs_le_of (r204 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (7:ℝ) := add_bound (r205 E) (m203 E h) (m204 E h) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (1:ℝ) := abs_le_of (r206 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (8:ℝ) := add_bound (r207 E) (m205 E h) (m206 E h) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (0:ℝ) := abs_le_of (r208 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (8:ℝ) := add_bound (r209 E) (m207 E h) (m208 E h) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (5:ℝ) := abs_le_of (r210 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (13:ℝ) := add_bound (r211 E) (m209 E h) (m210 E h) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (50000:ℝ) := abs_le_of (r212 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (50013:ℝ) := add_bound (r213 E) (m211 E h) (m212 E h) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (1/50:ℝ) := abs_le_of (r214 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (2500651/50:ℝ) := add_bound (r215 E) (m213 E h) (m214 E h) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (10:ℝ) := abs_le_of (r216 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (2501151/50:ℝ) := add_bound (r217 E) (m215 E h) (m216 E h) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (7/20:ℝ) := abs_le_of (r218 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (5002337/100:ℝ) := add_bound (r219 E) (m217 E h) (m218 E h) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (25:ℝ) := abs_le_of (r220 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (5004837/100:ℝ) := add_bound (r221 E) (m219 E h) (m220 E h) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (5000:ℝ) := abs_le_of (r222 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (5504837/100:ℝ) := add_bound (r223 E) (m221 E h) (m222 E h) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (1/50:ℝ) := abs_le_of (r224 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (5504839/100:ℝ) := add_bound (r225 E) (m223 E h) (m224 E h) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (3:ℝ) := abs_le_of (r226 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (5505139/100:ℝ) := add_bound (r227 E) (m225 E h) (m226 E h) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (80:ℝ) := abs_le_of (r228 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2 (by norm_num) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (5513139/100:ℝ) := add_bound (r229 E) (m227 E h) (m228 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P236 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P236 f := by
  have v95 : P95 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v102 : P102 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v103 : P103 f := And.intro v95 v102
  have v108 : P108 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v109 : P109 f := And.intro v103 v108
  have v116 : P116 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v117 : P117 f := And.intro v109 v116
  have v124 : P124 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v125 : P125 f := And.intro v117 v124
  have v132 : P132 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v133 : P133 f := And.intro v125 v132
  have v140 : P140 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v141 : P141 f := And.intro v133 v140
  have v147 : P147 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v148 : P148 f := And.intro v141 v147
  have v154 : P154 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v155 : P155 f := And.intro v148 v154
  have v162 : P162 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v163 : P163 f := And.intro v155 v162
  have v169 : P169 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v170 : P170 f := And.intro v163 v169
  have v175 : P175 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v176 : P176 f := And.intro v170 v175
  have v183 : P183 f := And.intro ((g25 E).2 h.1.2.2.2.2) ((g24 E).2 h.1.2.2.2.1)
  have v184 : P184 f := And.intro v176 v183
  have v188 : P188 f := And.intro v184 ((g28 E).2 h.2.2.2.1)
  have v193 : P193 f := And.intro v188 ((g29 E).2 h.2.2.2.2.1)
  have v197 : P197 f := And.intro v193 ((g30 E).2 h.2.2.2.2.2.1)
  have v202 : P202 f := And.intro v197 ((g31 E).2 h.2.2.2.2.2.2)
  have v234 : P234 f := And.intro ((g26 E).2 h.2.1) ((gt_zero (n20 E) rfl).2 (fits (r231 E) (n230 E) (m229 E h) (by norm_num)))
  have v235 : P235 f := And.intro ((g27 E).2 h.2.2.1) v234
  have v236 : P236 f := And.intro v235 v202
  exact v236
theorem valid (E : Eqs s u f) : f 20 < f 236 ↔ Valid s u :=
  ((gt_zero (n20 E) rfl).trans (says_pos (b236 E))).trans ⟨back E, forth E⟩
theorem t87 (E : Eqs s u f) : f 87 = (c20 s u) := (add_of (r87 E) (l0 E) (t86 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 237 = (c20 s u) := (pick_yes (r237 E) (valid E) h).trans (t87 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 237 = (s 0) := (pick_no (r237 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 238 = (c21 s u) := (pick_yes (r238 E) (valid E) h).trans (t85 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 238 = (s 1) := (pick_no (r238 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t240 (E : Eqs s u f) : f 240 = (abs ((u 8) - (c20 s u))) := (abs_of (r240 E) (sub_of (r239 E) (l15 E) (t87 E)))
theorem t242 (E : Eqs s u f) : f 242 = (c25 s u) := (unless_of (r242 E) ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r241 E) (t240 E) (l9 E)))) (l2 E) (n88 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 243 = (c25 s u) := (pick_yes (r243 E) (valid E) h).trans (t242 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 243 = (s 2) := (pick_no (r243 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 244 = (c22 s u) := (pick_yes (r244 E) (valid E) h).trans (t78 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 244 = (s 3) := (pick_no (r244 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 245 = (c23 s u) := (pick_yes (r245 E) (valid E) h).trans (t62 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 245 = (s 4) := (pick_no (r245 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e13 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t249 (E : Eqs s u f) : f 249 = (c24 s u) := ((add_of (r249 E) (mul_of (r246 E) (t62 E) (t85 E)) (mul_of (r248 E) (l12 E) (mul_of (r247 E) (t85 E) (t85 E)))).trans (e13 (c11 s u) (c18 s u) (u 5)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 250 = (c24 s u) := (pick_yes (r250 E) (valid E) h).trans (t249 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 250 = (s 5) := (pick_no (r250 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 251 = (0:ℝ) := (pick_yes (r251 E) (valid E) h).trans (n20 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 251 = (1:ℝ) := (pick_no (r251 E) (valid E) h).trans (n88 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 455931461799874055676395186994858841693398528977462567288764201389871742189568 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1709424535173086838871840331968773664063090670227780312002296689888059064320 k = true → prog.defR s u k := closed_sound (C := 1709424535173086838871840331968773664063090670227780312002296689888059064320) (K := []) (N := [18, 37, 52, 76]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t18 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.1)))))) (And.intro (ne_of (t37 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.1)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) h.1.2.2.1.2.2.1)))))) (And.intro (ne_of (add_of (r52 (eqs s u)) (t37 (eqs s u)) (t51 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.1)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) h.1.2.2.1.2.2.1)))) (show (0:ℝ) < (p51 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1))))))) (And.intro (ne_of (t76 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c15 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.1)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) h.1.2.1.1)))))) trivial)))) trivial
theorem d188 (s u : ℕ → ℝ) : prog.defR s u 188 := (defR_ite (k := 171) (c := .gt) (a := 184) (b := 20) (x := 187) (y := 20) wf (by decide +kernel) (by decide +kernel) (dU s u 184 (by decide +kernel) (by decide +kernel)) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 343279001153959104272269734085847304763185721796911300608) (K := []) (N := [18, 37, 52, 76]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t18 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.2.2))))))) (And.intro (ne_of (t37 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.2.2))))))) (And.intro (ne_of (add_of (r52 (eqs s u)) (t37 (eqs s u)) (t51 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.2.2))))) (show (0:ℝ) < (p51 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)))))))) (And.intro (ne_of (t76 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c15 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.2.2))))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b184 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))))))) trivial)))) trivial 187 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))))
theorem d193 (s u : ℕ → ℝ) : prog.defR s u 193 := (defR_ite (k := 176) (c := .gt) (a := 188) (b := 20) (x := 192) (y := 20) wf (by decide +kernel) (by decide +kernel) (d188 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 11769565753850026432192105168515457727726291166110601314304) (K := []) (N := [18, 37, 52, 76]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t18 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))))) (And.intro (ne_of (t37 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r52 (eqs s u)) (t37 (eqs s u)) (t51 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.2.2))))) (show (0:ℝ) < (p51 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)))))))) (And.intro (ne_of (t76 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c15 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b188 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))))))) trivial)))) trivial 192 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))))
theorem d197 (s u : ℕ → ℝ) : prog.defR s u 197 := (defR_ite (k := 180) (c := .gt) (a := 193) (b := 20) (x := 196) (y := 20) wf (by decide +kernel) (by decide +kernel) (d193 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 175758848590827061387402103850290376796587587483756545310720) (K := []) (N := [18, 37, 52, 76]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t18 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t37 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r52 (eqs s u)) (t37 (eqs s u)) (t51 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (show (0:ℝ) < (p51 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)))))))) (And.intro (ne_of (t76 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c15 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b193 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2))))))) trivial)))) trivial 196 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))))
theorem d202 (s u : ℕ → ℝ) : prog.defR s u 202 := (defR_ite (k := 185) (c := .gt) (a := 197) (b := 20) (x := 201) (y := 20) wf (by decide +kernel) (by decide +kernel) (d197 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 6026017665971213533282357846279439335791411540036268991578112) (K := []) (N := [18, 37, 52, 76]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t18 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (t37 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r52 (eqs s u)) (t37 (eqs s u)) (t51 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c1 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (50:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))) (show (0:ℝ) < (p51 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))))) (And.intro (ne_of (t76 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c15 s u) from (add_pos (show (0:ℝ) < (c0 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b197 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2))))))) trivial)))) trivial 201 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))))
theorem d236 (s u : ℕ → ℝ) : prog.defR s u 236 := (defR_ite (k := 219) (c := .gt) (a := 235) (b := 20) (x := 202) (y := 20) wf (by decide +kernel) (by decide +kernel) (dU s u 235 (by decide +kernel) (by decide +kernel)) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (d202 s u)) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 87 := dV h 87 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 220) (c := .gt) (a := 236) (b := 20) (x := 87) (y := 0) wf (by decide +kernel) (by decide +kernel) (d236 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 85 := dV h 85 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 221) (c := .gt) (a := 236) (b := 20) (x := 85) (y := 1) wf (by decide +kernel) (by decide +kernel) (d236 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 242 := dV h 242 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 226) (c := .gt) (a := 236) (b := 20) (x := 242) (y := 2) wf (by decide +kernel) (by decide +kernel) (d236 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 78 := dV h 78 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 227) (c := .gt) (a := 236) (b := 20) (x := 78) (y := 3) wf (by decide +kernel) (by decide +kernel) (d236 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 62 := dV h 62 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 228) (c := .gt) (a := 236) (b := 20) (x := 62) (y := 4) wf (by decide +kernel) (by decide +kernel) (d236 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 249 := dV h 249 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 233) (c := .gt) (a := 236) (b := 20) (x := 249) (y := 5) wf (by decide +kernel) (by decide +kernel) (d236 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 20 := dV h 20 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 234) (c := .gt) (a := 236) (b := 20) (x := 20) (y := 88) wf (by decide +kernel) (by decide +kernel) (d236 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 88 (by decide +kernel) (by decide +kernel)))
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
