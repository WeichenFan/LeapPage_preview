import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract drawer_offcenter_wedging_jam, SHA-256 9f78e6d2fce4a5667b4c1e8595aad6959d3d6e6ecff4157232e81e000cad4527. `s j` are the states, `u k` the inputs:
(s 0) y_slide
(s 1) v_slide
(s 2) e_lag
(s 3) wedge_jam
(s 4) F_wrist
(s 5) F_wall
(s 6) F_fric
(s 7) P_diss
(s 8) invalid
(u 0) m_slide
(u 1) k_wrist
(u 2) L_guide
(u 3) tau_clear
(u 4) F_f0
(u 5) mu_rail
(u 6) c_rail
(u 7) c_stick
(u 8) dt
(u 9) v_hand
(u 10) e_offset
-/

/-- Fwall_val -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((2:ℝ) / (u 2)) * (max (0:ℝ) ((abs (((u 1) * (s 2)) * (u 10))) - (u 3))))
/-- F_lim -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 4) + ((u 5) * (c0 s u)))
/-- A_sl -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) + ((u 8) * (u 6))) + (((u 8) ^ 2) * (u 1)))
/-- R_sl -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + (((u 8) * (u 1)) * ((s 2) + ((u 8) * (u 9)))))
/-- F_st -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 7) * (c3 s u)) / ((c2 s u) + ((u 8) * (u 7))))
/-- Ff_val -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (min (c1 s u) (max (-(c1 s u)) (c4 s u)))
/-- v_next -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((c3 s u) - ((u 8) * (c5 s u))) / (c2 s u))
/-- r_v -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((((u 1) * ((s 2) + ((u 8) * (u 9)))) - (c5 s u)) - (((u 6) + ((u 8) * (u 1))) * (s 1))) / (c2 s u))
/-- r_y -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- r_lag -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((u 9) - (c6 s u))
/-- lag_next -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 8) * (c9 s u)))
/-- Fwr_val -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((u 1) * (c10 s u))
/-- next.y_slide -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 8) * (c8 s u)))
/-- next.v_slide -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 8) * (c7 s u)))
/-- next.e_lag -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 8) * (c9 s u)))
/-- next.F_wrist -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.F_wall -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.F_fric -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.P_diss -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (((c5 s u) * (c6 s u)) + ((u 6) * ((c6 s u) ^ 2)))
/-- next.wedge_jam -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (sel ((8:ℝ) ≤ (c16 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-3/10:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/10:ℝ)) ∧ ((-1:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1:ℝ)) ∧ ((-1/50:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1/50:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/5:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (25:ℝ)) ∧ ((500:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (20000:ℝ)) ∧ ((1/50:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (2/5:ℝ)) ∧ ((1/100:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (2:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (40:ℝ)) ∧ ((1/10:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (4/5:ℝ)) ∧ ((1:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (200:ℝ)) ∧ ((500:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (100000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1/20:ℝ)) ∧ ((-1:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1:ℝ)) ∧ ((-1/4:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1/4:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 8)) ∧ ((s 8) ≤ (0:ℝ)) ∧ ((((((17/8:ℝ) * ((u 8) ^ 2)) * (u 1)) * (u 5)) * (abs (u 10))) ≤ ((u 0) * (u 2))) ∧ (((-3/10:ℝ) - (s 0)) ≤ ((u 8) * (c8 s u))) ∧ (((u 8) * (c8 s u)) ≤ ((3/10:ℝ) - (s 0))) ∧ (((-1:ℝ) - (s 1)) ≤ ((u 8) * (c7 s u))) ∧ (((u 8) * (c7 s u)) ≤ ((1:ℝ) - (s 1))) ∧ (((-1/50:ℝ) - (s 2)) ≤ ((u 8) * (c9 s u)))
def Requires1 (s u : ℕ → ℝ) : Prop := (((u 8) * (c9 s u)) ≤ ((1/50:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c12 s u), (c13 s u), (c14 s u), (c19 s u), (c15 s u), (c16 s u), (c17 s u), (c18 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨9, 11, [
    .bin .mul 1 9,
    .bin .mul 10 17,
    .bin .mul 17 18,
    .bin .add 2 22,
    .bin .mul 21 23,
    .bin .add 20 24,
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 11,
    .bin .mul 26 27,
    .lit 0x0000000000000000 (0) 1,
    .bin .mul 2 10,
    .bin .mul 19 30,
    .una .abs 31,
    .bin .sub 32 12,
    .bin .max 33 29,
    .bin .mul 28 34,
    .bin .mul 14 35,
    .bin .add 13 36,
    .una .neg 37,
    .bin .mul 16 25,
    .bin .mul 15 17,
    .bin .add 9 40,
    .bin .mul 17 17,
    .bin .mul 10 42,
    .bin .add 41 43,
    .bin .mul 16 17,
    .bin .add 44 45,
    .una .rcp 46,
    .bin .mul 39 47,
    .bin .sub 38 48,
    .ite .gt 49 29 38 48,
    .bin .sub 37 50,
    .ite .gt 51 29 50 37,
    .bin .mul 17 52,
    .bin .sub 25 53,
    .una .rcp 44,
    .bin .mul 54 55,
    .bin .mul 17 56,
    .bin .add 0 57,
    .bin .mul 10 23,
    .bin .sub 59 52,
    .bin .add 15 21,
    .bin .mul 1 61,
    .bin .sub 60 62,
    .bin .mul 55 63,
    .bin .mul 17 64,
    .bin .sub 18 56,
    .bin .mul 17 66,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fd3333333333333 (3) 10,
    .lit 0xbfd3333333333333 (-3) 10,
    .bin .sub 70 0,
    .ite .gt 71 29 68 29,
    .bin .sub 68 72,
    .bin .sub 0 69,
    .ite .gt 74 29 29 73,
    .lit 0xbff0000000000000 (-1) 1,
    .bin .sub 76 1,
    .ite .gt 77 29 68 29,
    .bin .sub 68 78,
    .bin .sub 1 68,
    .ite .gt 80 29 29 79,
    .ite .gt 75 29 81 29,
    .lit 0x3f947ae147ae147b (1) 50,
    .lit 0xbf947ae147ae147b (-1) 50,
    .bin .sub 84 2,
    .ite .gt 85 29 68 29,
    .bin .sub 68 86,
    .bin .sub 2 83,
    .ite .gt 88 29 29 87,
    .ite .gt 82 29 89 29,
    .una .neg 3,
    .ite .gt 91 29 68 29,
    .bin .sub 68 92,
    .bin .sub 3 68,
    .ite .gt 94 29 29 93,
    .ite .gt 90 29 95 29,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 97 9,
    .ite .gt 98 29 68 29,
    .bin .sub 68 99,
    .lit 0x4039000000000000 (25) 1,
    .bin .sub 9 101,
    .ite .gt 102 29 29 100,
    .ite .gt 96 29 103 29,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 105 10,
    .ite .gt 106 29 68 29,
    .bin .sub 68 107,
    .lit 0x40d3880000000000 (20000) 1,
    .bin .sub 10 109,
    .ite .gt 110 29 29 108,
    .ite .gt 104 29 111 29,
    .bin .sub 83 11,
    .ite .gt 113 29 68 29,
    .bin .sub 68 114,
    .lit 0x3fd999999999999a (2) 5,
    .bin .sub 11 116,
    .ite .gt 117 29 29 115,
    .ite .gt 112 29 118 29,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 120 12,
    .ite .gt 121 29 68 29,
    .bin .sub 68 122,
    .bin .sub 12 26,
    .ite .gt 124 29 29 123,
    .ite .gt 119 29 125 29,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 127 13,
    .ite .gt 128 29 68 29,
    .bin .sub 68 129,
    .lit 0x4044000000000000 (40) 1,
    .bin .sub 13 131,
    .ite .gt 132 29 29 130,
    .ite .gt 126 29 133 29,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 135 14,
    .ite .gt 136 29 68 29,
    .bin .sub 68 137,
    .lit 0x3fe999999999999a (4) 5,
    .bin .sub 14 139,
    .ite .gt 140 29 29 138,
    .ite .gt 134 29 141 29,
    .bin .sub 68 15,
    .ite .gt 143 29 68 29,
    .bin .sub 68 144,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 15 146,
    .ite .gt 147 29 29 145,
    .ite .gt 142 29 148 29,
    .bin .sub 105 16,
    .ite .gt 150 29 68 29,
    .bin .sub 68 151,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 16 153,
    .ite .gt 154 29 29 152,
    .ite .gt 149 29 155 29,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 157 17,
    .ite .gt 158 29 68 29,
    .bin .sub 68 159,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 17 161,
    .ite .gt 162 29 29 160,
    .ite .gt 156 29 163 29,
    .bin .sub 76 18,
    .ite .gt 165 29 68 29,
    .bin .sub 68 166,
    .bin .sub 18 68,
    .ite .gt 168 29 29 167,
    .ite .gt 164 29 169 29,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0xbfd0000000000000 (-1) 4,
    .bin .sub 172 19,
    .ite .gt 173 29 68 29,
    .bin .sub 68 174,
    .bin .sub 19 171,
    .ite .gt 176 29 29 175,
    .ite .gt 170 29 177 29,
    .lit 0x4001000000000000 (17) 8,
    .bin .mul 42 179,
    .bin .mul 10 180,
    .bin .mul 14 181,
    .una .abs 19,
    .bin .mul 182 183,
    .bin .mul 9 11,
    .bin .sub 184 185,
    .ite .gt 186 29 29 178,
    .bin .sub 71 57,
    .ite .gt 188 29 68 29,
    .bin .sub 68 189,
    .ite .gt 187 29 190 29,
    .bin .sub 69 0,
    .bin .sub 57 192,
    .ite .gt 193 29 68 29,
    .bin .sub 68 194,
    .ite .gt 191 29 195 29,
    .bin .sub 77 65,
    .ite .gt 197 29 68 29,
    .bin .sub 68 198,
    .ite .gt 196 29 199 29,
    .bin .sub 68 1,
    .bin .sub 65 201,
    .ite .gt 202 29 68 29,
    .bin .sub 68 203,
    .ite .gt 200 29 204 29,
    .bin .sub 85 67,
    .ite .gt 206 29 68 29,
    .bin .sub 68 207,
    .ite .gt 205 29 208 29,
    .bin .sub 83 2,
    .bin .sub 67 210,
    .ite .gt 211 29 68 29,
    .bin .sub 68 212,
    .ite .gt 209 29 213 29,
    .una .abs 0,
    .una .abs 1,
    .bin .add 215 216,
    .una .abs 2,
    .bin .add 217 218,
    .una .abs 3,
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
    .bin .add 183 243,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 245 244,
    .ite .gt 246 29 68 29,
    .una .neg 8,
    .ite .gt 248 29 29 247,
    .ite .gt 8 29 29 249,
    .ite .gt 250 29 214 29,
    .ite .gt 251 29 58 0,
    .bin .add 1 65,
    .ite .gt 251 29 253 1,
    .bin .add 2 67,
    .ite .gt 251 29 255 2,
    .lit 0x4020000000000000 (8) 1,
    .bin .sub 257 35,
    .ite .gt 258 29 3 68,
    .ite .gt 251 29 259 3,
    .bin .mul 10 255,
    .ite .gt 251 29 261 4,
    .ite .gt 251 29 35 5,
    .ite .gt 251 29 52 6,
    .bin .mul 52 56,
    .bin .mul 56 56,
    .bin .mul 15 266,
    .bin .add 265 267,
    .ite .gt 251 29 268 7,
    .ite .gt 251 29 29 68,
    .lit 0xbfd3333333333333 (-5404319552844595) 18014398509481984,
    .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984,
    .lit 0xbf947ae147ae147b (-5764607523034235) 288230376151711744,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3fd999999999999a (3602879701896397) 9007199254740992,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3fe999999999999a (3602879701896397) 4503599627370496,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936],
  [252, 254, 256, 260, 262, 263, 264, 269, 270], [⟨.ge, 0, 271⟩, ⟨.le, 0, 272⟩, ⟨.ge, 1, 76⟩, ⟨.le, 1, 68⟩, ⟨.ge, 2, 273⟩, ⟨.le, 2, 274⟩, ⟨.ge, 3, 29⟩, ⟨.le, 3, 68⟩, ⟨.ge, 8, 29⟩, ⟨.le, 8, 29⟩, ⟨.ge, 9, 275⟩, ⟨.le, 9, 101⟩, ⟨.ge, 10, 105⟩, ⟨.le, 10, 109⟩, ⟨.ge, 11, 274⟩, ⟨.le, 11, 276⟩, ⟨.ge, 12, 277⟩, ⟨.le, 12, 26⟩, ⟨.ge, 13, 127⟩, ⟨.le, 13, 131⟩, ⟨.ge, 14, 278⟩, ⟨.le, 14, 279⟩, ⟨.ge, 15, 68⟩, ⟨.le, 15, 146⟩, ⟨.ge, 16, 105⟩, ⟨.le, 16, 153⟩, ⟨.ge, 17, 280⟩, ⟨.le, 17, 281⟩, ⟨.ge, 18, 76⟩, ⟨.le, 18, 68⟩, ⟨.ge, 19, 172⟩, ⟨.le, 19, 171⟩]⟩

def B0 : List Node := [.bin .mul 1 9, .bin .mul 10 17, .bin .mul 17 18, .bin .add 2 22, .bin .mul 21 23, .bin .add 20 24, .lit 0x4000000000000000 (2) 1, .una .rcp 11, .bin .mul 26 27, .lit 0x0000000000000000 (0) 1, .bin .mul 2 10, .bin .mul 19 30, .una .abs 31, .bin .sub 32 12, .bin .max 33 29, .bin .mul 28 34, .bin .mul 14 35, .bin .add 13 36, .una .neg 37, .bin .mul 16 25, .bin .mul 15 17, .bin .add 9 40, .bin .mul 17 17, .bin .mul 10 42, .bin .add 41 43]
def B1 : List Node := [.bin .mul 16 17, .bin .add 44 45, .una .rcp 46, .bin .mul 39 47, .bin .sub 38 48, .ite .gt 49 29 38 48, .bin .sub 37 50, .ite .gt 51 29 50 37, .bin .mul 17 52, .bin .sub 25 53, .una .rcp 44, .bin .mul 54 55, .bin .mul 17 56, .bin .add 0 57, .bin .mul 10 23, .bin .sub 59 52, .bin .add 15 21, .bin .mul 1 61, .bin .sub 60 62, .bin .mul 55 63, .bin .mul 17 64, .bin .sub 18 56, .bin .mul 17 66, .lit 0x3ff0000000000000 (1) 1, .lit 0x3fd3333333333333 (3) 10]
def B2 : List Node := [.lit 0xbfd3333333333333 (-3) 10, .bin .sub 70 0, .ite .gt 71 29 68 29, .bin .sub 68 72, .bin .sub 0 69, .ite .gt 74 29 29 73, .lit 0xbff0000000000000 (-1) 1, .bin .sub 76 1, .ite .gt 77 29 68 29, .bin .sub 68 78, .bin .sub 1 68, .ite .gt 80 29 29 79, .ite .gt 75 29 81 29, .lit 0x3f947ae147ae147b (1) 50, .lit 0xbf947ae147ae147b (-1) 50, .bin .sub 84 2, .ite .gt 85 29 68 29, .bin .sub 68 86, .bin .sub 2 83, .ite .gt 88 29 29 87, .ite .gt 82 29 89 29, .una .neg 3, .ite .gt 91 29 68 29, .bin .sub 68 92, .bin .sub 3 68]
def B3 : List Node := [.ite .gt 94 29 29 93, .ite .gt 90 29 95 29, .lit 0x3fc999999999999a (1) 5, .bin .sub 97 9, .ite .gt 98 29 68 29, .bin .sub 68 99, .lit 0x4039000000000000 (25) 1, .bin .sub 9 101, .ite .gt 102 29 29 100, .ite .gt 96 29 103 29, .lit 0x407f400000000000 (500) 1, .bin .sub 105 10, .ite .gt 106 29 68 29, .bin .sub 68 107, .lit 0x40d3880000000000 (20000) 1, .bin .sub 10 109, .ite .gt 110 29 29 108, .ite .gt 104 29 111 29, .bin .sub 83 11, .ite .gt 113 29 68 29, .bin .sub 68 114, .lit 0x3fd999999999999a (2) 5, .bin .sub 11 116, .ite .gt 117 29 29 115, .ite .gt 112 29 118 29]
def B4 : List Node := [.lit 0x3f847ae147ae147b (1) 100, .bin .sub 120 12, .ite .gt 121 29 68 29, .bin .sub 68 122, .bin .sub 12 26, .ite .gt 124 29 29 123, .ite .gt 119 29 125 29, .lit 0x3fe0000000000000 (1) 2, .bin .sub 127 13, .ite .gt 128 29 68 29, .bin .sub 68 129, .lit 0x4044000000000000 (40) 1, .bin .sub 13 131, .ite .gt 132 29 29 130, .ite .gt 126 29 133 29, .lit 0x3fb999999999999a (1) 10, .bin .sub 135 14, .ite .gt 136 29 68 29, .bin .sub 68 137, .lit 0x3fe999999999999a (4) 5, .bin .sub 14 139, .ite .gt 140 29 29 138, .ite .gt 134 29 141 29, .bin .sub 68 15, .ite .gt 143 29 68 29]
def B5 : List Node := [.bin .sub 68 144, .lit 0x4069000000000000 (200) 1, .bin .sub 15 146, .ite .gt 147 29 29 145, .ite .gt 142 29 148 29, .bin .sub 105 16, .ite .gt 150 29 68 29, .bin .sub 68 151, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 16 153, .ite .gt 154 29 29 152, .ite .gt 149 29 155 29, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 157 17, .ite .gt 158 29 68 29, .bin .sub 68 159, .lit 0x3fa999999999999a (1) 20, .bin .sub 17 161, .ite .gt 162 29 29 160, .ite .gt 156 29 163 29, .bin .sub 76 18, .ite .gt 165 29 68 29, .bin .sub 68 166, .bin .sub 18 68, .ite .gt 168 29 29 167]
def B6 : List Node := [.ite .gt 164 29 169 29, .lit 0x3fd0000000000000 (1) 4, .lit 0xbfd0000000000000 (-1) 4, .bin .sub 172 19, .ite .gt 173 29 68 29, .bin .sub 68 174, .bin .sub 19 171, .ite .gt 176 29 29 175, .ite .gt 170 29 177 29, .lit 0x4001000000000000 (17) 8, .bin .mul 42 179, .bin .mul 10 180, .bin .mul 14 181, .una .abs 19, .bin .mul 182 183, .bin .mul 9 11, .bin .sub 184 185, .ite .gt 186 29 29 178, .bin .sub 71 57, .ite .gt 188 29 68 29, .bin .sub 68 189, .ite .gt 187 29 190 29, .bin .sub 69 0, .bin .sub 57 192, .ite .gt 193 29 68 29]
def B7 : List Node := [.bin .sub 68 194, .ite .gt 191 29 195 29, .bin .sub 77 65, .ite .gt 197 29 68 29, .bin .sub 68 198, .ite .gt 196 29 199 29, .bin .sub 68 1, .bin .sub 65 201, .ite .gt 202 29 68 29, .bin .sub 68 203, .ite .gt 200 29 204 29, .bin .sub 85 67, .ite .gt 206 29 68 29, .bin .sub 68 207, .ite .gt 205 29 208 29, .bin .sub 83 2, .bin .sub 67 210, .ite .gt 211 29 68 29, .bin .sub 68 212, .ite .gt 209 29 213 29, .una .abs 0, .una .abs 1, .bin .add 215 216, .una .abs 2, .bin .add 217 218]
def B8 : List Node := [.una .abs 3, .bin .add 219 220, .una .abs 8, .bin .add 221 222, .una .abs 9, .bin .add 223 224, .una .abs 10, .bin .add 225 226, .una .abs 11, .bin .add 227 228, .una .abs 12, .bin .add 229 230, .una .abs 13, .bin .add 231 232, .una .abs 14, .bin .add 233 234, .una .abs 15, .bin .add 235 236, .una .abs 16, .bin .add 237 238, .una .abs 17, .bin .add 239 240, .una .abs 18, .bin .add 241 242, .bin .add 183 243]
def B9 : List Node := [.lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 245 244, .ite .gt 246 29 68 29, .una .neg 8, .ite .gt 248 29 29 247, .ite .gt 8 29 29 249, .ite .gt 250 29 214 29, .ite .gt 251 29 58 0, .bin .add 1 65, .ite .gt 251 29 253 1, .bin .add 2 67, .ite .gt 251 29 255 2, .lit 0x4020000000000000 (8) 1, .bin .sub 257 35, .ite .gt 258 29 3 68, .ite .gt 251 29 259 3, .bin .mul 10 255, .ite .gt 251 29 261 4, .ite .gt 251 29 35 5, .ite .gt 251 29 52 6, .bin .mul 52 56, .bin .mul 56 56, .bin .mul 15 266, .bin .add 265 267, .ite .gt 251 29 268 7]
def B10 : List Node := [.ite .gt 251 29 29 68, .lit 0xbfd3333333333333 (-5404319552844595) 18014398509481984, .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984, .lit 0xbf947ae147ae147b (-5764607523034235) 288230376151711744, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3fd999999999999a (3602879701896397) 9007199254740992, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3fe999999999999a (3602879701896397) 4503599627370496, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936]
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
  state : ∀ k < 9, f k = s k
  input : ∀ k < 11, f (9 + k) = u k
  rows : Rows f T0 20
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 20 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 20 ∧ Rows f T1 45 := rows_append B0 T1 20 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 45 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 45 ∧ Rows f T2 70 := rows_append B1 T2 45 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 70 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 70 ∧ Rows f T3 95 := rows_append B2 T3 70 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 95 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 95 ∧ Rows f T4 120 := rows_append B3 T4 95 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 120 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 120 ∧ Rows f T5 145 := rows_append B4 T5 120 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 145 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 145 ∧ Rows f T6 170 := rows_append B5 T6 145 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 170 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 170 ∧ Rows f T7 195 := rows_append B6 T7 170 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 195 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 195 ∧ Rows f T8 220 := rows_append B7 T8 195 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 220 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 220 ∧ Rows f T9 245 := rows_append B8 T9 220 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 245 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 245 ∧ Rows f T10 270 := rows_append B9 T10 245 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 270 := (k9 E).2
theorem S0 (E : Eqs s u f) : f 20 = f 1 * f 9 ∧ f 21 = f 10 * f 17 ∧ f 22 = f 17 * f 18 ∧ f 23 = f 2 + f 22 ∧ f 24 = f 21 * f 23 ∧ f 25 = f 20 + f 24 ∧ f 26 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = (f 11)⁻¹ ∧ f 28 = f 26 * f 27 ∧ f 29 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 30 = f 2 * f 10 ∧ f 31 = f 19 * f 30 ∧ f 32 = |f 31| ∧ f 33 = f 32 - f 12 ∧ f 34 = max (f 33) (f 29) ∧ f 35 = f 28 * f 34 ∧ f 36 = f 14 * f 35 ∧ f 37 = f 13 + f 36 ∧ f 38 = -f 37 ∧ f 39 = f 16 * f 25 ∧ f 40 = f 15 * f 17 ∧ f 41 = f 9 + f 40 ∧ f 42 = f 17 * f 17 ∧ f 43 = f 10 * f 42 ∧ f 44 = f 41 + f 43 ∧ True := (k0 E).1
theorem r20 (E : Eqs s u f) : f 20 = f 1 * f 9 := (S0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 10 * f 17 := (S0 E).2.1
theorem r22 (E : Eqs s u f) : f 22 = f 17 * f 18 := (S0 E).2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 2 + f 22 := (S0 E).2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 21 * f 23 := (S0 E).2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 20 + f 24 := (S0 E).2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (f 11)⁻¹ := (S0 E).2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 26 * f 27 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 2 * f 10 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 19 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = |f 31| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 32 - f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = max (f 33) (f 29) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 28 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 14 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 13 + f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = -f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 16 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 15 * f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 9 + f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 17 * f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 10 * f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 41 + f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 45 = f 16 * f 17 ∧ f 46 = f 44 + f 45 ∧ f 47 = (f 46)⁻¹ ∧ f 48 = f 39 * f 47 ∧ f 49 = f 38 - f 48 ∧ f 50 = sel (f 29 < f 49) (f 38) (f 48) ∧ f 51 = f 37 - f 50 ∧ f 52 = sel (f 29 < f 51) (f 50) (f 37) ∧ f 53 = f 17 * f 52 ∧ f 54 = f 25 - f 53 ∧ f 55 = (f 44)⁻¹ ∧ f 56 = f 54 * f 55 ∧ f 57 = f 17 * f 56 ∧ f 58 = f 0 + f 57 ∧ f 59 = f 10 * f 23 ∧ f 60 = f 59 - f 52 ∧ f 61 = f 15 + f 21 ∧ f 62 = f 1 * f 61 ∧ f 63 = f 60 - f 62 ∧ f 64 = f 55 * f 63 ∧ f 65 = f 17 * f 64 ∧ f 66 = f 18 - f 56 ∧ f 67 = f 17 * f 66 ∧ f 68 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 69 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ True := (k1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 16 * f 17 := (S1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 44 + f 45 := (S1 E).2.1
theorem r47 (E : Eqs s u f) : f 47 = (f 46)⁻¹ := (S1 E).2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 39 * f 47 := (S1 E).2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 38 - f 48 := (S1 E).2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 29 < f 49) (f 38) (f 48) := (S1 E).2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 37 - f 50 := (S1 E).2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 29 < f 51) (f 50) (f 37) := (S1 E).2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 17 * f 52 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 25 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (f 44)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 54 * f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 17 * f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 0 + f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 10 * f 23 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 59 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 15 + f 21 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 1 * f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 60 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 55 * f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 17 * f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 18 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 17 * f 66 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 70 = (((-3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 71 = f 70 - f 0 ∧ f 72 = sel (f 29 < f 71) (f 68) (f 29) ∧ f 73 = f 68 - f 72 ∧ f 74 = f 0 - f 69 ∧ f 75 = sel (f 29 < f 74) (f 29) (f 73) ∧ f 76 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = f 76 - f 1 ∧ f 78 = sel (f 29 < f 77) (f 68) (f 29) ∧ f 79 = f 68 - f 78 ∧ f 80 = f 1 - f 68 ∧ f 81 = sel (f 29 < f 80) (f 29) (f 79) ∧ f 82 = sel (f 29 < f 75) (f 81) (f 29) ∧ f 83 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 84 = (((-1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 85 = f 84 - f 2 ∧ f 86 = sel (f 29 < f 85) (f 68) (f 29) ∧ f 87 = f 68 - f 86 ∧ f 88 = f 2 - f 83 ∧ f 89 = sel (f 29 < f 88) (f 29) (f 87) ∧ f 90 = sel (f 29 < f 82) (f 89) (f 29) ∧ f 91 = -f 3 ∧ f 92 = sel (f 29 < f 91) (f 68) (f 29) ∧ f 93 = f 68 - f 92 ∧ f 94 = f 3 - f 68 ∧ True := (k2 E).1
theorem r70 (E : Eqs s u f) : f 70 = (((-3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).1
theorem r71 (E : Eqs s u f) : f 71 = f 70 - f 0 := (S2 E).2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 29 < f 71) (f 68) (f 29) := (S2 E).2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 68 - f 72 := (S2 E).2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 0 - f 69 := (S2 E).2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 29 < f 74) (f 29) (f 73) := (S2 E).2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 76 - f 1 := (S2 E).2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 29 < f 77) (f 68) (f 29) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 68 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 1 - f 68 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 29 < f 80) (f 29) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 29 < f 75) (f 81) (f 29) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = (((-1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 84 - f 2 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 29 < f 85) (f 68) (f 29) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 68 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 2 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 29 < f 88) (f 29) (f 87) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 29 < f 82) (f 89) (f 29) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 29 < f 91) (f 68) (f 29) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 68 - f 92 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 3 - f 68 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 95 = sel (f 29 < f 94) (f 29) (f 93) ∧ f 96 = sel (f 29 < f 90) (f 95) (f 29) ∧ f 97 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 98 = f 97 - f 9 ∧ f 99 = sel (f 29 < f 98) (f 68) (f 29) ∧ f 100 = f 68 - f 99 ∧ f 101 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 102 = f 9 - f 101 ∧ f 103 = sel (f 29 < f 102) (f 29) (f 100) ∧ f 104 = sel (f 29 < f 96) (f 103) (f 29) ∧ f 105 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 106 = f 105 - f 10 ∧ f 107 = sel (f 29 < f 106) (f 68) (f 29) ∧ f 108 = f 68 - f 107 ∧ f 109 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 110 = f 10 - f 109 ∧ f 111 = sel (f 29 < f 110) (f 29) (f 108) ∧ f 112 = sel (f 29 < f 104) (f 111) (f 29) ∧ f 113 = f 83 - f 11 ∧ f 114 = sel (f 29 < f 113) (f 68) (f 29) ∧ f 115 = f 68 - f 114 ∧ f 116 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 117 = f 11 - f 116 ∧ f 118 = sel (f 29 < f 117) (f 29) (f 115) ∧ f 119 = sel (f 29 < f 112) (f 118) (f 29) ∧ True := (k3 E).1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 29 < f 94) (f 29) (f 93) := (S3 E).1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 29 < f 90) (f 95) (f 29) := (S3 E).2.1
theorem r97 (E : Eqs s u f) : f 97 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 97 - f 9 := (S3 E).2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 29 < f 98) (f 68) (f 29) := (S3 E).2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 68 - f 99 := (S3 E).2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 9 - f 101 := (S3 E).2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 29 < f 102) (f 29) (f 100) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 29 < f 96) (f 103) (f 29) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 105 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 29 < f 106) (f 68) (f 29) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 68 - f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 10 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 29 < f 110) (f 29) (f 108) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 29 < f 104) (f 111) (f 29) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 83 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 29 < f 113) (f 68) (f 29) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 68 - f 114 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 11 - f 116 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 29 < f 117) (f 29) (f 115) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 29 < f 112) (f 118) (f 29) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 120 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 121 = f 120 - f 12 ∧ f 122 = sel (f 29 < f 121) (f 68) (f 29) ∧ f 123 = f 68 - f 122 ∧ f 124 = f 12 - f 26 ∧ f 125 = sel (f 29 < f 124) (f 29) (f 123) ∧ f 126 = sel (f 29 < f 119) (f 125) (f 29) ∧ f 127 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 128 = f 127 - f 13 ∧ f 129 = sel (f 29 < f 128) (f 68) (f 29) ∧ f 130 = f 68 - f 129 ∧ f 131 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 132 = f 13 - f 131 ∧ f 133 = sel (f 29 < f 132) (f 29) (f 130) ∧ f 134 = sel (f 29 < f 126) (f 133) (f 29) ∧ f 135 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 136 = f 135 - f 14 ∧ f 137 = sel (f 29 < f 136) (f 68) (f 29) ∧ f 138 = f 68 - f 137 ∧ f 139 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 140 = f 14 - f 139 ∧ f 141 = sel (f 29 < f 140) (f 29) (f 138) ∧ f 142 = sel (f 29 < f 134) (f 141) (f 29) ∧ f 143 = f 68 - f 15 ∧ f 144 = sel (f 29 < f 143) (f 68) (f 29) ∧ True := (k4 E).1
theorem r120 (E : Eqs s u f) : f 120 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S4 E).1
theorem r121 (E : Eqs s u f) : f 121 = f 120 - f 12 := (S4 E).2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 29 < f 121) (f 68) (f 29) := (S4 E).2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 68 - f 122 := (S4 E).2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 12 - f 26 := (S4 E).2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 29 < f 124) (f 29) (f 123) := (S4 E).2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 29 < f 119) (f 125) (f 29) := (S4 E).2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 127 - f 13 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 29 < f 128) (f 68) (f 29) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 68 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 13 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 29 < f 132) (f 29) (f 130) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 29 < f 126) (f 133) (f 29) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 135 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 29 < f 136) (f 68) (f 29) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 68 - f 137 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 14 - f 139 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 29 < f 140) (f 29) (f 138) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 29 < f 134) (f 141) (f 29) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 68 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 29 < f 143) (f 68) (f 29) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 145 = f 68 - f 144 ∧ f 146 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 147 = f 15 - f 146 ∧ f 148 = sel (f 29 < f 147) (f 29) (f 145) ∧ f 149 = sel (f 29 < f 142) (f 148) (f 29) ∧ f 150 = f 105 - f 16 ∧ f 151 = sel (f 29 < f 150) (f 68) (f 29) ∧ f 152 = f 68 - f 151 ∧ f 153 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 154 = f 16 - f 153 ∧ f 155 = sel (f 29 < f 154) (f 29) (f 152) ∧ f 156 = sel (f 29 < f 149) (f 155) (f 29) ∧ f 157 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 158 = f 157 - f 17 ∧ f 159 = sel (f 29 < f 158) (f 68) (f 29) ∧ f 160 = f 68 - f 159 ∧ f 161 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 162 = f 17 - f 161 ∧ f 163 = sel (f 29 < f 162) (f 29) (f 160) ∧ f 164 = sel (f 29 < f 156) (f 163) (f 29) ∧ f 165 = f 76 - f 18 ∧ f 166 = sel (f 29 < f 165) (f 68) (f 29) ∧ f 167 = f 68 - f 166 ∧ f 168 = f 18 - f 68 ∧ f 169 = sel (f 29 < f 168) (f 29) (f 167) ∧ True := (k5 E).1
theorem r145 (E : Eqs s u f) : f 145 = f 68 - f 144 := (S5 E).1
theorem r146 (E : Eqs s u f) : f 146 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.1
theorem r147 (E : Eqs s u f) : f 147 = f 15 - f 146 := (S5 E).2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 29 < f 147) (f 29) (f 145) := (S5 E).2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 29 < f 142) (f 148) (f 29) := (S5 E).2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 105 - f 16 := (S5 E).2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 29 < f 150) (f 68) (f 29) := (S5 E).2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 68 - f 151 := (S5 E).2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 16 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 29 < f 154) (f 29) (f 152) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 29 < f 149) (f 155) (f 29) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 157 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 29 < f 158) (f 68) (f 29) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 68 - f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 17 - f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 29 < f 162) (f 29) (f 160) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 29 < f 156) (f 163) (f 29) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 76 - f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 29 < f 165) (f 68) (f 29) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 68 - f 166 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 18 - f 68 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 29 < f 168) (f 29) (f 167) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 170 = sel (f 29 < f 164) (f 169) (f 29) ∧ f 171 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 172 = (((-1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 173 = f 172 - f 19 ∧ f 174 = sel (f 29 < f 173) (f 68) (f 29) ∧ f 175 = f 68 - f 174 ∧ f 176 = f 19 - f 171 ∧ f 177 = sel (f 29 < f 176) (f 29) (f 175) ∧ f 178 = sel (f 29 < f 170) (f 177) (f 29) ∧ f 179 = (((17) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) ∧ f 180 = f 42 * f 179 ∧ f 181 = f 10 * f 180 ∧ f 182 = f 14 * f 181 ∧ f 183 = |f 19| ∧ f 184 = f 182 * f 183 ∧ f 185 = f 9 * f 11 ∧ f 186 = f 184 - f 185 ∧ f 187 = sel (f 29 < f 186) (f 29) (f 178) ∧ f 188 = f 71 - f 57 ∧ f 189 = sel (f 29 < f 188) (f 68) (f 29) ∧ f 190 = f 68 - f 189 ∧ f 191 = sel (f 29 < f 187) (f 190) (f 29) ∧ f 192 = f 69 - f 0 ∧ f 193 = f 57 - f 192 ∧ f 194 = sel (f 29 < f 193) (f 68) (f 29) ∧ True := (k6 E).1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 29 < f 164) (f 169) (f 29) := (S6 E).1
theorem r171 (E : Eqs s u f) : f 171 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S6 E).2.1
theorem r172 (E : Eqs s u f) : f 172 = (((-1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S6 E).2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 172 - f 19 := (S6 E).2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = sel (f 29 < f 173) (f 68) (f 29) := (S6 E).2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 68 - f 174 := (S6 E).2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 19 - f 171 := (S6 E).2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 29 < f 176) (f 29) (f 175) := (S6 E).2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 29 < f 170) (f 177) (f 29) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = (((17) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 42 * f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 10 * f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 14 * f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = |f 19| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 182 * f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 9 * f 11 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 184 - f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 29 < f 186) (f 29) (f 178) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 71 - f 57 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 29 < f 188) (f 68) (f 29) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 68 - f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 29 < f 187) (f 190) (f 29) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 69 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 57 - f 192 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 29 < f 193) (f 68) (f 29) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 195 = f 68 - f 194 ∧ f 196 = sel (f 29 < f 191) (f 195) (f 29) ∧ f 197 = f 77 - f 65 ∧ f 198 = sel (f 29 < f 197) (f 68) (f 29) ∧ f 199 = f 68 - f 198 ∧ f 200 = sel (f 29 < f 196) (f 199) (f 29) ∧ f 201 = f 68 - f 1 ∧ f 202 = f 65 - f 201 ∧ f 203 = sel (f 29 < f 202) (f 68) (f 29) ∧ f 204 = f 68 - f 203 ∧ f 205 = sel (f 29 < f 200) (f 204) (f 29) ∧ f 206 = f 85 - f 67 ∧ f 207 = sel (f 29 < f 206) (f 68) (f 29) ∧ f 208 = f 68 - f 207 ∧ f 209 = sel (f 29 < f 205) (f 208) (f 29) ∧ f 210 = f 83 - f 2 ∧ f 211 = f 67 - f 210 ∧ f 212 = sel (f 29 < f 211) (f 68) (f 29) ∧ f 213 = f 68 - f 212 ∧ f 214 = sel (f 29 < f 209) (f 213) (f 29) ∧ f 215 = |f 0| ∧ f 216 = |f 1| ∧ f 217 = f 215 + f 216 ∧ f 218 = |f 2| ∧ f 219 = f 217 + f 218 ∧ True := (k7 E).1
theorem r195 (E : Eqs s u f) : f 195 = f 68 - f 194 := (S7 E).1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 29 < f 191) (f 195) (f 29) := (S7 E).2.1
theorem r197 (E : Eqs s u f) : f 197 = f 77 - f 65 := (S7 E).2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 29 < f 197) (f 68) (f 29) := (S7 E).2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 68 - f 198 := (S7 E).2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 29 < f 196) (f 199) (f 29) := (S7 E).2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 68 - f 1 := (S7 E).2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 65 - f 201 := (S7 E).2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 29 < f 202) (f 68) (f 29) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 68 - f 203 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 29 < f 200) (f 204) (f 29) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 85 - f 67 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 29 < f 206) (f 68) (f 29) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 68 - f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 29 < f 205) (f 208) (f 29) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 83 - f 2 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 67 - f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = sel (f 29 < f 211) (f 68) (f 29) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 68 - f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = sel (f 29 < f 209) (f 213) (f 29) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 215 + f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = f 217 + f 218 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 220 = |f 3| ∧ f 221 = f 219 + f 220 ∧ f 222 = |f 8| ∧ f 223 = f 221 + f 222 ∧ f 224 = |f 9| ∧ f 225 = f 223 + f 224 ∧ f 226 = |f 10| ∧ f 227 = f 225 + f 226 ∧ f 228 = |f 11| ∧ f 229 = f 227 + f 228 ∧ f 230 = |f 12| ∧ f 231 = f 229 + f 230 ∧ f 232 = |f 13| ∧ f 233 = f 231 + f 232 ∧ f 234 = |f 14| ∧ f 235 = f 233 + f 234 ∧ f 236 = |f 15| ∧ f 237 = f 235 + f 236 ∧ f 238 = |f 16| ∧ f 239 = f 237 + f 238 ∧ f 240 = |f 17| ∧ f 241 = f 239 + f 240 ∧ f 242 = |f 18| ∧ f 243 = f 241 + f 242 ∧ f 244 = f 183 + f 243 ∧ True := (k8 E).1
theorem r220 (E : Eqs s u f) : f 220 = |f 3| := (S8 E).1
theorem r221 (E : Eqs s u f) : f 221 = f 219 + f 220 := (S8 E).2.1
theorem r222 (E : Eqs s u f) : f 222 = |f 8| := (S8 E).2.2.1
theorem r223 (E : Eqs s u f) : f 223 = f 221 + f 222 := (S8 E).2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = |f 9| := (S8 E).2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 223 + f 224 := (S8 E).2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 10| := (S8 E).2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 225 + f 226 := (S8 E).2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = |f 11| := (S8 E).2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 227 + f 228 := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = |f 12| := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 229 + f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = |f 13| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 231 + f 232 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = |f 14| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = f 233 + f 234 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 235 + f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 237 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 239 + f 240 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = f 241 + f 242 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = f 183 + f 243 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 245 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 246 = f 245 - f 244 ∧ f 247 = sel (f 29 < f 246) (f 68) (f 29) ∧ f 248 = -f 8 ∧ f 249 = sel (f 29 < f 248) (f 29) (f 247) ∧ f 250 = sel (f 29 < f 8) (f 29) (f 249) ∧ f 251 = sel (f 29 < f 250) (f 214) (f 29) ∧ f 252 = sel (f 29 < f 251) (f 58) (f 0) ∧ f 253 = f 1 + f 65 ∧ f 254 = sel (f 29 < f 251) (f 253) (f 1) ∧ f 255 = f 2 + f 67 ∧ f 256 = sel (f 29 < f 251) (f 255) (f 2) ∧ f 257 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 258 = f 257 - f 35 ∧ f 259 = sel (f 29 < f 258) (f 3) (f 68) ∧ f 260 = sel (f 29 < f 251) (f 259) (f 3) ∧ f 261 = f 10 * f 255 ∧ f 262 = sel (f 29 < f 251) (f 261) (f 4) ∧ f 263 = sel (f 29 < f 251) (f 35) (f 5) ∧ f 264 = sel (f 29 < f 251) (f 52) (f 6) ∧ f 265 = f 52 * f 56 ∧ f 266 = f 56 * f 56 ∧ f 267 = f 15 * f 266 ∧ f 268 = f 265 + f 267 ∧ f 269 = sel (f 29 < f 251) (f 268) (f 7) ∧ True := (k9 E).1
theorem r245 (E : Eqs s u f) : f 245 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).1
theorem r246 (E : Eqs s u f) : f 246 = f 245 - f 244 := (S9 E).2.1
theorem r247 (E : Eqs s u f) : f 247 = sel (f 29 < f 246) (f 68) (f 29) := (S9 E).2.2.1
theorem r248 (E : Eqs s u f) : f 248 = -f 8 := (S9 E).2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = sel (f 29 < f 248) (f 29) (f 247) := (S9 E).2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = sel (f 29 < f 8) (f 29) (f 249) := (S9 E).2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = sel (f 29 < f 250) (f 214) (f 29) := (S9 E).2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 29 < f 251) (f 58) (f 0) := (S9 E).2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = f 1 + f 65 := (S9 E).2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = sel (f 29 < f 251) (f 253) (f 1) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = f 2 + f 67 := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = sel (f 29 < f 251) (f 255) (f 2) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = f 257 - f 35 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = sel (f 29 < f 258) (f 3) (f 68) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = sel (f 29 < f 251) (f 259) (f 3) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = f 10 * f 255 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = sel (f 29 < f 251) (f 261) (f 4) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = sel (f 29 < f 251) (f 35) (f 5) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = sel (f 29 < f 251) (f 52) (f 6) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = f 52 * f 56 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = f 56 * f 56 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = f 15 * f 266 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = f 265 + f 267 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = sel (f 29 < f 251) (f 268) (f 7) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 270 = sel (f 29 < f 251) (f 29) (f 68) ∧ f 271 = (((-5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 272 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 273 = (((-5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 274 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 275 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 276 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 277 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 278 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 279 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 280 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 281 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ True := a10 E
theorem r270 (E : Eqs s u f) : f 270 = sel (f 29 < f 251) (f 29) (f 68) := (S10 E).1
theorem r271 (E : Eqs s u f) : f 271 = (((-5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.1
theorem r272 (E : Eqs s u f) : f 272 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.2.1
theorem r273 (E : Eqs s u f) : f 273 = (((-5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S10 E).2.2.2.1
theorem r274 (E : Eqs s u f) : f 274 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S10 E).2.2.2.2.1
theorem r275 (E : Eqs s u f) : f 275 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.1
theorem r276 (E : Eqs s u f) : f 276 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.1
theorem r277 (E : Eqs s u f) : f 277 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.1
theorem r278 (E : Eqs s u f) : f 278 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.1
theorem r279 (E : Eqs s u f) : f 279 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.1
theorem r280 (E : Eqs s u f) : f 280 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.1
theorem r281 (E : Eqs s u f) : f 281 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l17 (E : Eqs s u f) : f 17 = (u 8) := E.input 8 (by decide)
theorem l18 (E : Eqs s u f) : f 18 = (u 9) := E.input 9 (by decide)
theorem l19 (E : Eqs s u f) : f 19 = (u 10) := E.input 10 (by decide)
theorem n26 (E : Eqs s u f) : f 26 = (2:ℝ) := lit_of (r26 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (0:ℝ) := lit_of (r29 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (1:ℝ) := lit_of (r68 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (3/10:ℝ) := lit_of (r69 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (-3/10:ℝ) := lit_of (r70 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (-1:ℝ) := lit_of (r76 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (1/50:ℝ) := lit_of (r83 E) (by norm_num)
theorem n84 (E : Eqs s u f) : f 84 = (-1/50:ℝ) := lit_of (r84 E) (by norm_num)
theorem n97 (E : Eqs s u f) : f 97 = (1/5:ℝ) := lit_of (r97 E) (by norm_num)
theorem n101 (E : Eqs s u f) : f 101 = (25:ℝ) := lit_of (r101 E) (by norm_num)
theorem n105 (E : Eqs s u f) : f 105 = (500:ℝ) := lit_of (r105 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (20000:ℝ) := lit_of (r109 E) (by norm_num)
theorem n116 (E : Eqs s u f) : f 116 = (2/5:ℝ) := lit_of (r116 E) (by norm_num)
theorem n120 (E : Eqs s u f) : f 120 = (1/100:ℝ) := lit_of (r120 E) (by norm_num)
theorem n127 (E : Eqs s u f) : f 127 = (1/2:ℝ) := lit_of (r127 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (40:ℝ) := lit_of (r131 E) (by norm_num)
theorem n135 (E : Eqs s u f) : f 135 = (1/10:ℝ) := lit_of (r135 E) (by norm_num)
theorem n139 (E : Eqs s u f) : f 139 = (4/5:ℝ) := lit_of (r139 E) (by norm_num)
theorem n146 (E : Eqs s u f) : f 146 = (200:ℝ) := lit_of (r146 E) (by norm_num)
theorem n153 (E : Eqs s u f) : f 153 = (100000:ℝ) := lit_of (r153 E) (by norm_num)
theorem n157 (E : Eqs s u f) : f 157 = (1/100000:ℝ) := lit_of (r157 E) (by norm_num)
theorem n161 (E : Eqs s u f) : f 161 = (1/20:ℝ) := lit_of (r161 E) (by norm_num)
theorem n171 (E : Eqs s u f) : f 171 = (1/4:ℝ) := lit_of (r171 E) (by norm_num)
theorem n172 (E : Eqs s u f) : f 172 = (-1/4:ℝ) := lit_of (r172 E) (by norm_num)
theorem n179 (E : Eqs s u f) : f 179 = (17/8:ℝ) := lit_of (r179 E) (by norm_num)
theorem n245 (E : Eqs s u f) : f 245 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r245 E) (by norm_num)
theorem n257 (E : Eqs s u f) : f 257 = (8:ℝ) := lit_of (r257 E) (by norm_num)
theorem n271 (E : Eqs s u f) : f 271 = (-5404319552844595/18014398509481984:ℝ) := lit_of (r271 E) (by norm_num)
theorem n272 (E : Eqs s u f) : f 272 = (5404319552844595/18014398509481984:ℝ) := lit_of (r272 E) (by norm_num)
theorem n273 (E : Eqs s u f) : f 273 = (-5764607523034235/288230376151711744:ℝ) := lit_of (r273 E) (by norm_num)
theorem n274 (E : Eqs s u f) : f 274 = (5764607523034235/288230376151711744:ℝ) := lit_of (r274 E) (by norm_num)
theorem n275 (E : Eqs s u f) : f 275 = (3602879701896397/18014398509481984:ℝ) := lit_of (r275 E) (by norm_num)
theorem n276 (E : Eqs s u f) : f 276 = (3602879701896397/9007199254740992:ℝ) := lit_of (r276 E) (by norm_num)
theorem n277 (E : Eqs s u f) : f 277 = (5764607523034235/576460752303423488:ℝ) := lit_of (r277 E) (by norm_num)
theorem n278 (E : Eqs s u f) : f 278 = (3602879701896397/36028797018963968:ℝ) := lit_of (r278 E) (by norm_num)
theorem n279 (E : Eqs s u f) : f 279 = (3602879701896397/4503599627370496:ℝ) := lit_of (r279 E) (by norm_num)
theorem n280 (E : Eqs s u f) : f 280 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r280 E) (by norm_num)
theorem n281 (E : Eqs s u f) : f 281 = (3602879701896397/72057594037927936:ℝ) := lit_of (r281 E) (by norm_num)
def P72 (f : ℕ → ℝ) : Prop := (f 29 < f 71)
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_if (r72 E) (n68 E) (n29 E) Iff.rfl
def P73 (f : ℕ → ℝ) : Prop := ¬P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_not (r73 E) (n68 E) (b72 E)
def P75 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 74) ∧ P73 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n29 E) (b73 E)
def P78 (f : ℕ → ℝ) : Prop := (f 29 < f 77)
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_if (r78 E) (n68 E) (n29 E) Iff.rfl
def P79 (f : ℕ → ℝ) : Prop := ¬P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_not (r79 E) (n68 E) (b78 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 80) ∧ P79 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n29 E) (b79 E)
def P82 (f : ℕ → ℝ) : Prop := P75 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n29 E) rfl).trans (says_pos (b75 E))) (b81 E) (n29 E)
def P86 (f : ℕ → ℝ) : Prop := (f 29 < f 85)
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_if (r86 E) (n68 E) (n29 E) Iff.rfl
def P87 (f : ℕ → ℝ) : Prop := ¬P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_not (r87 E) (n68 E) (b86 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 88) ∧ P87 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n29 E) (b87 E)
def P90 (f : ℕ → ℝ) : Prop := P82 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n29 E) rfl).trans (says_pos (b82 E))) (b89 E) (n29 E)
def P92 (f : ℕ → ℝ) : Prop := (f 29 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n68 E) (n29 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n68 E) (b92 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 94) ∧ P93 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n29 E) (b93 E)
def P96 (f : ℕ → ℝ) : Prop := P90 f ∧ P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and (r96 E) ((gt_zero (n29 E) rfl).trans (says_pos (b90 E))) (b95 E) (n29 E)
def P99 (f : ℕ → ℝ) : Prop := (f 29 < f 98)
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_if (r99 E) (n68 E) (n29 E) Iff.rfl
def P100 (f : ℕ → ℝ) : Prop := ¬P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_not (r100 E) (n68 E) (b99 E)
def P103 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 102) ∧ P100 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and_not (r103 E) Iff.rfl (n29 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := P96 f ∧ P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and (r104 E) ((gt_zero (n29 E) rfl).trans (says_pos (b96 E))) (b103 E) (n29 E)
def P107 (f : ℕ → ℝ) : Prop := (f 29 < f 106)
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_if (r107 E) (n68 E) (n29 E) Iff.rfl
def P108 (f : ℕ → ℝ) : Prop := ¬P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_not (r108 E) (n68 E) (b107 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 110) ∧ P108 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n29 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := P104 f ∧ P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and (r112 E) ((gt_zero (n29 E) rfl).trans (says_pos (b104 E))) (b111 E) (n29 E)
def P114 (f : ℕ → ℝ) : Prop := (f 29 < f 113)
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_if (r114 E) (n68 E) (n29 E) Iff.rfl
def P115 (f : ℕ → ℝ) : Prop := ¬P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_not (r115 E) (n68 E) (b114 E)
def P118 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 117) ∧ P115 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and_not (r118 E) Iff.rfl (n29 E) (b115 E)
def P119 (f : ℕ → ℝ) : Prop := P112 f ∧ P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and (r119 E) ((gt_zero (n29 E) rfl).trans (says_pos (b112 E))) (b118 E) (n29 E)
def P122 (f : ℕ → ℝ) : Prop := (f 29 < f 121)
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_if (r122 E) (n68 E) (n29 E) Iff.rfl
def P123 (f : ℕ → ℝ) : Prop := ¬P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_not (r123 E) (n68 E) (b122 E)
def P125 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 124) ∧ P123 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and_not (r125 E) Iff.rfl (n29 E) (b123 E)
def P126 (f : ℕ → ℝ) : Prop := P119 f ∧ P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and (r126 E) ((gt_zero (n29 E) rfl).trans (says_pos (b119 E))) (b125 E) (n29 E)
def P129 (f : ℕ → ℝ) : Prop := (f 29 < f 128)
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_if (r129 E) (n68 E) (n29 E) Iff.rfl
def P130 (f : ℕ → ℝ) : Prop := ¬P129 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_not (r130 E) (n68 E) (b129 E)
def P133 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 132) ∧ P130 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and_not (r133 E) Iff.rfl (n29 E) (b130 E)
def P134 (f : ℕ → ℝ) : Prop := P126 f ∧ P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and (r134 E) ((gt_zero (n29 E) rfl).trans (says_pos (b126 E))) (b133 E) (n29 E)
def P137 (f : ℕ → ℝ) : Prop := (f 29 < f 136)
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_if (r137 E) (n68 E) (n29 E) Iff.rfl
def P138 (f : ℕ → ℝ) : Prop := ¬P137 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_not (r138 E) (n68 E) (b137 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 140) ∧ P138 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n29 E) (b138 E)
def P142 (f : ℕ → ℝ) : Prop := P134 f ∧ P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and (r142 E) ((gt_zero (n29 E) rfl).trans (says_pos (b134 E))) (b141 E) (n29 E)
def P144 (f : ℕ → ℝ) : Prop := (f 29 < f 143)
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_if (r144 E) (n68 E) (n29 E) Iff.rfl
def P145 (f : ℕ → ℝ) : Prop := ¬P144 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_not (r145 E) (n68 E) (b144 E)
def P148 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 147) ∧ P145 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and_not (r148 E) Iff.rfl (n29 E) (b145 E)
def P149 (f : ℕ → ℝ) : Prop := P142 f ∧ P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and (r149 E) ((gt_zero (n29 E) rfl).trans (says_pos (b142 E))) (b148 E) (n29 E)
def P151 (f : ℕ → ℝ) : Prop := (f 29 < f 150)
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_if (r151 E) (n68 E) (n29 E) Iff.rfl
def P152 (f : ℕ → ℝ) : Prop := ¬P151 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_not (r152 E) (n68 E) (b151 E)
def P155 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 154) ∧ P152 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and_not (r155 E) Iff.rfl (n29 E) (b152 E)
def P156 (f : ℕ → ℝ) : Prop := P149 f ∧ P155 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_and (r156 E) ((gt_zero (n29 E) rfl).trans (says_pos (b149 E))) (b155 E) (n29 E)
def P159 (f : ℕ → ℝ) : Prop := (f 29 < f 158)
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_if (r159 E) (n68 E) (n29 E) Iff.rfl
def P160 (f : ℕ → ℝ) : Prop := ¬P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_not (r160 E) (n68 E) (b159 E)
def P163 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 162) ∧ P160 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_and_not (r163 E) Iff.rfl (n29 E) (b160 E)
def P164 (f : ℕ → ℝ) : Prop := P156 f ∧ P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and (r164 E) ((gt_zero (n29 E) rfl).trans (says_pos (b156 E))) (b163 E) (n29 E)
def P166 (f : ℕ → ℝ) : Prop := (f 29 < f 165)
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_if (r166 E) (n68 E) (n29 E) Iff.rfl
def P167 (f : ℕ → ℝ) : Prop := ¬P166 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_not (r167 E) (n68 E) (b166 E)
def P169 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 168) ∧ P167 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and_not (r169 E) Iff.rfl (n29 E) (b167 E)
def P170 (f : ℕ → ℝ) : Prop := P164 f ∧ P169 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_and (r170 E) ((gt_zero (n29 E) rfl).trans (says_pos (b164 E))) (b169 E) (n29 E)
def P174 (f : ℕ → ℝ) : Prop := (f 29 < f 173)
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_if (r174 E) (n68 E) (n29 E) Iff.rfl
def P175 (f : ℕ → ℝ) : Prop := ¬P174 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_not (r175 E) (n68 E) (b174 E)
def P177 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 176) ∧ P175 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_and_not (r177 E) Iff.rfl (n29 E) (b175 E)
def P178 (f : ℕ → ℝ) : Prop := P170 f ∧ P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_and (r178 E) ((gt_zero (n29 E) rfl).trans (says_pos (b170 E))) (b177 E) (n29 E)
def P187 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 186) ∧ P178 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_and_not (r187 E) Iff.rfl (n29 E) (b178 E)
def P189 (f : ℕ → ℝ) : Prop := (f 29 < f 188)
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_if (r189 E) (n68 E) (n29 E) Iff.rfl
def P190 (f : ℕ → ℝ) : Prop := ¬P189 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_not (r190 E) (n68 E) (b189 E)
def P191 (f : ℕ → ℝ) : Prop := P187 f ∧ P190 f
theorem b191 (E : Eqs s u f) : Says (f 191) (P191 f) := says_and (r191 E) ((gt_zero (n29 E) rfl).trans (says_pos (b187 E))) (b190 E) (n29 E)
def P194 (f : ℕ → ℝ) : Prop := (f 29 < f 193)
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_if (r194 E) (n68 E) (n29 E) Iff.rfl
def P195 (f : ℕ → ℝ) : Prop := ¬P194 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_not (r195 E) (n68 E) (b194 E)
def P196 (f : ℕ → ℝ) : Prop := P191 f ∧ P195 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and (r196 E) ((gt_zero (n29 E) rfl).trans (says_pos (b191 E))) (b195 E) (n29 E)
def P198 (f : ℕ → ℝ) : Prop := (f 29 < f 197)
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_if (r198 E) (n68 E) (n29 E) Iff.rfl
def P199 (f : ℕ → ℝ) : Prop := ¬P198 f
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_not (r199 E) (n68 E) (b198 E)
def P200 (f : ℕ → ℝ) : Prop := P196 f ∧ P199 f
theorem b200 (E : Eqs s u f) : Says (f 200) (P200 f) := says_and (r200 E) ((gt_zero (n29 E) rfl).trans (says_pos (b196 E))) (b199 E) (n29 E)
def P203 (f : ℕ → ℝ) : Prop := (f 29 < f 202)
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_if (r203 E) (n68 E) (n29 E) Iff.rfl
def P204 (f : ℕ → ℝ) : Prop := ¬P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_not (r204 E) (n68 E) (b203 E)
def P205 (f : ℕ → ℝ) : Prop := P200 f ∧ P204 f
theorem b205 (E : Eqs s u f) : Says (f 205) (P205 f) := says_and (r205 E) ((gt_zero (n29 E) rfl).trans (says_pos (b200 E))) (b204 E) (n29 E)
def P207 (f : ℕ → ℝ) : Prop := (f 29 < f 206)
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_if (r207 E) (n68 E) (n29 E) Iff.rfl
def P208 (f : ℕ → ℝ) : Prop := ¬P207 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_not (r208 E) (n68 E) (b207 E)
def P209 (f : ℕ → ℝ) : Prop := P205 f ∧ P208 f
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_and (r209 E) ((gt_zero (n29 E) rfl).trans (says_pos (b205 E))) (b208 E) (n29 E)
def P212 (f : ℕ → ℝ) : Prop := (f 29 < f 211)
theorem b212 (E : Eqs s u f) : Says (f 212) (P212 f) := says_if (r212 E) (n68 E) (n29 E) Iff.rfl
def P213 (f : ℕ → ℝ) : Prop := ¬P212 f
theorem b213 (E : Eqs s u f) : Says (f 213) (P213 f) := says_not (r213 E) (n68 E) (b212 E)
def P214 (f : ℕ → ℝ) : Prop := P209 f ∧ P213 f
theorem b214 (E : Eqs s u f) : Says (f 214) (P214 f) := says_and (r214 E) ((gt_zero (n29 E) rfl).trans (says_pos (b209 E))) (b213 E) (n29 E)
def P247 (f : ℕ → ℝ) : Prop := (f 29 < f 246)
theorem b247 (E : Eqs s u f) : Says (f 247) (P247 f) := says_if (r247 E) (n68 E) (n29 E) Iff.rfl
def P249 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 248) ∧ P247 f
theorem b249 (E : Eqs s u f) : Says (f 249) (P249 f) := says_and_not (r249 E) Iff.rfl (n29 E) (b247 E)
def P250 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 8) ∧ P249 f
theorem b250 (E : Eqs s u f) : Says (f 250) (P250 f) := says_and_not (r250 E) Iff.rfl (n29 E) (b249 E)
def P251 (f : ℕ → ℝ) : Prop := P250 f ∧ P214 f
theorem b251 (E : Eqs s u f) : Says (f 251) (P251 f) := says_and (r251 E) ((gt_zero (n29 E) rfl).trans (says_pos (b250 E))) (b214 E) (n29 E)
def P270 (f : ℕ → ℝ) : Prop := ¬P251 f
theorem b270 (E : Eqs s u f) : Says (f 270) (P270 f) := says_unless (r270 E) (n29 E) (n68 E) ((gt_zero (n29 E) rfl).trans (says_pos (b251 E)))
noncomputable def p71 (s u : ℕ → ℝ) : ℝ := ((-3/10:ℝ) - (s 0))
theorem t71 (E : Eqs s u f) : f 71 = (p71 s u) := (sub_of (r71 E) (n70 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 29 < f 71) ↔ ((-3/10:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (t71 E)))
theorem g1 (E : Eqs s u f) : ¬(f 29 < f 74) ↔ ((s 0) ≤ (3/10:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r74 E) (l0 E) (n69 E))))
noncomputable def p77 (s u : ℕ → ℝ) : ℝ := ((-1:ℝ) - (s 1))
theorem t77 (E : Eqs s u f) : f 77 = (p77 s u) := (sub_of (r77 E) (n76 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 29 < f 77) ↔ ((-1:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (t77 E)))
theorem g3 (E : Eqs s u f) : ¬(f 29 < f 80) ↔ ((s 1) ≤ (1:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r80 E) (l1 E) (n68 E))))
noncomputable def p85 (s u : ℕ → ℝ) : ℝ := ((-1/50:ℝ) - (s 2))
theorem t85 (E : Eqs s u f) : f 85 = (p85 s u) := (sub_of (r85 E) (n84 E) (l2 E))
theorem g4 (E : Eqs s u f) : ¬(f 29 < f 85) ↔ ((-1/50:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (t85 E)))
theorem g5 (E : Eqs s u f) : ¬(f 29 < f 88) ↔ ((s 2) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r88 E) (l2 E) (n83 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 29 < f 91) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff ((neg_of (r91 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 29 < f 94) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r94 E) (l3 E) (n68 E))))
theorem g8 (E : Eqs s u f) : ¬(f 29 < f 98) ↔ ((1/5:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r98 E) (n97 E) (l9 E))))
theorem g9 (E : Eqs s u f) : ¬(f 29 < f 102) ↔ ((u 0) ≤ (25:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r102 E) (l9 E) (n101 E))))
theorem g10 (E : Eqs s u f) : ¬(f 29 < f 106) ↔ ((500:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r106 E) (n105 E) (l10 E))))
theorem g11 (E : Eqs s u f) : ¬(f 29 < f 110) ↔ ((u 1) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r110 E) (l10 E) (n109 E))))
theorem g12 (E : Eqs s u f) : ¬(f 29 < f 113) ↔ ((1/50:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r113 E) (n83 E) (l11 E))))
theorem g13 (E : Eqs s u f) : ¬(f 29 < f 117) ↔ ((u 2) ≤ (2/5:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r117 E) (l11 E) (n116 E))))
theorem g14 (E : Eqs s u f) : ¬(f 29 < f 121) ↔ ((1/100:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r121 E) (n120 E) (l12 E))))
theorem g15 (E : Eqs s u f) : ¬(f 29 < f 124) ↔ ((u 3) ≤ (2:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r124 E) (l12 E) (n26 E))))
theorem g16 (E : Eqs s u f) : ¬(f 29 < f 128) ↔ ((1/2:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r128 E) (n127 E) (l13 E))))
theorem g17 (E : Eqs s u f) : ¬(f 29 < f 132) ↔ ((u 4) ≤ (40:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r132 E) (l13 E) (n131 E))))
theorem g18 (E : Eqs s u f) : ¬(f 29 < f 136) ↔ ((1/10:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r136 E) (n135 E) (l14 E))))
theorem g19 (E : Eqs s u f) : ¬(f 29 < f 140) ↔ ((u 5) ≤ (4/5:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r140 E) (l14 E) (n139 E))))
theorem g20 (E : Eqs s u f) : ¬(f 29 < f 143) ↔ ((1:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r143 E) (n68 E) (l15 E))))
theorem g21 (E : Eqs s u f) : ¬(f 29 < f 147) ↔ ((u 6) ≤ (200:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r147 E) (l15 E) (n146 E))))
theorem g22 (E : Eqs s u f) : ¬(f 29 < f 150) ↔ ((500:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r150 E) (n105 E) (l16 E))))
theorem g23 (E : Eqs s u f) : ¬(f 29 < f 154) ↔ ((u 7) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r154 E) (l16 E) (n153 E))))
theorem g24 (E : Eqs s u f) : ¬(f 29 < f 158) ↔ ((1/100000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r158 E) (n157 E) (l17 E))))
theorem g25 (E : Eqs s u f) : ¬(f 29 < f 162) ↔ ((u 8) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r162 E) (l17 E) (n161 E))))
theorem g26 (E : Eqs s u f) : ¬(f 29 < f 165) ↔ ((-1:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r165 E) (n76 E) (l18 E))))
theorem g27 (E : Eqs s u f) : ¬(f 29 < f 168) ↔ ((u 9) ≤ (1:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r168 E) (l18 E) (n68 E))))
theorem g28 (E : Eqs s u f) : ¬(f 29 < f 173) ↔ ((-1/4:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r173 E) (n172 E) (l19 E))))
theorem g29 (E : Eqs s u f) : ¬(f 29 < f 176) ↔ ((u 10) ≤ (1/4:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r176 E) (l19 E) (n171 E))))
theorem g30 (E : Eqs s u f) : ¬(f 29 < f 248) ↔ ((0:ℝ) ≤ (s 8)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff ((neg_of (r248 E) (l8 E)).trans (e0 (s 8)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 29 < f 8) ↔ ((s 8) ≤ (0:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff ((l8 E).trans (e1 (s 8)))))
noncomputable def p42 (s u : ℕ → ℝ) : ℝ := ((u 8) * (u 8))
theorem t42 (E : Eqs s u f) : f 42 = (p42 s u) := (mul_of (r42 E) (l17 E) (l17 E))
theorem t183 (E : Eqs s u f) : f 183 = (abs (u 10)) := (abs_of (r183 E) (l19 E))
theorem e2 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 * (x1 * ((x2 * x2) * (17/8:ℝ)))) * x3) - (x4 * x5)) = ((((((17/8:ℝ) * (x2 ^ 2)) * x1) * x0) * x3) - (x4 * x5)) := by field_identity
theorem g32 (E : Eqs s u f) : ¬(f 29 < f 186) ↔ ((((((17/8:ℝ) * ((u 8) ^ 2)) * (u 1)) * (u 5)) * (abs (u 10))) ≤ ((u 0) * (u 2))) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff ((sub_of (r186 E) (mul_of (r184 E) (mul_of (r182 E) (l14 E) (mul_of (r181 E) (l10 E) (mul_of (r180 E) (t42 E) (n179 E)))) (t183 E)) (mul_of (r185 E) (l9 E) (l11 E))).trans (e2 (u 5) (u 1) (u 8) (abs (u 10)) (u 0) (u 2)))))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((u 1) * (u 8))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (l10 E) (l17 E))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 8) * (u 9)))
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (add_of (r23 E) (l2 E) (mul_of (r22 E) (l17 E) (l18 E)))
theorem e3 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 * x1) + ((x2 * x3) * (x4 + (x3 * x5)))) = ((x1 * x0) + ((x3 * x2) * (x4 + (x3 * x5)))) := by field_identity
theorem t25 (E : Eqs s u f) : f 25 = (c3 s u) := ((add_of (r25 E) (mul_of (r20 E) (l1 E) (l9 E)) (mul_of (r24 E) (t21 E) (t23 E))).trans (e3 (s 1) (u 0) (u 1) (u 8) (s 2) (u 9)))
theorem e4 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x2 * x1) * x0) := by field_identity
theorem t32 (E : Eqs s u f) : f 32 = (abs (((u 1) * (s 2)) * (u 10))) := (abs_of (r32 E) ((mul_of (r31 E) (l19 E) (mul_of (r30 E) (l2 E) (l10 E))).trans (e4 (u 10) (s 2) (u 1))))
theorem t34 (E : Eqs s u f) : f 34 = (max (0:ℝ) ((abs (((u 1) * (s 2)) * (u 10))) - (u 3))) := ((max_of (r34 E) (sub_of (r33 E) (t32 E) (l12 E)) (n29 E)).trans (max_comm _ _))
theorem e5 (x0 x1 : ℝ) : (((2:ℝ) * (x0⁻¹)) * x1) = (((2:ℝ) / x0) * x1) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c0 s u) := ((mul_of (r35 E) (mul_of (r28 E) (n26 E) (rcp_of (r27 E) (l11 E))) (t34 E)).trans (e5 (u 2) (max (0:ℝ) ((abs (((u 1) * (s 2)) * (u 10))) - (u 3)))))
theorem t37 (E : Eqs s u f) : f 37 = (c1 s u) := (add_of (r37 E) (l13 E) (mul_of (r36 E) (l14 E) (t35 E)))
noncomputable def p38 (s u : ℕ → ℝ) : ℝ := (-(c1 s u))
theorem t38 (E : Eqs s u f) : f 38 = (p38 s u) := (neg_of (r38 E) (t37 E))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 + (x1 * x2)) + (x3 * (x2 * x2))) = ((x0 + (x2 * x1)) + ((x2 ^ 2) * x3)) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c2 s u) := ((add_of (r44 E) (add_of (r41 E) (l9 E) (mul_of (r40 E) (l15 E) (l17 E))) (mul_of (r43 E) (l10 E) (t42 E))).trans (e6 (u 0) (u 6) (u 8) (u 1)))
theorem e7 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) * ((x2 + (x0 * x3))⁻¹)) = ((x0 * x1) / (x2 + (x3 * x0))) := by field_identity
theorem t48 (E : Eqs s u f) : f 48 = (c4 s u) := ((mul_of (r48 E) (mul_of (r39 E) (l16 E) (t25 E)) (rcp_of (r47 E) (add_of (r46 E) (t44 E) (mul_of (r45 E) (l16 E) (l17 E))))).trans (e7 (u 7) (c3 s u) (c2 s u) (u 8)))
theorem t50 (E : Eqs s u f) : f 50 = (max (-(c1 s u)) (c4 s u)) := ((max_sel (r50 E) (n29 E) (sub_of (r49 E) (t38 E) (t48 E)) (t38 E) (t48 E)))
theorem t52 (E : Eqs s u f) : f 52 = (c5 s u) := ((min_sel (r52 E) (n29 E) (sub_of (r51 E) (t37 E) (t50 E)) (t50 E) (t37 E)))
noncomputable def p55 (s u : ℕ → ℝ) : ℝ := ((c2 s u)⁻¹)
theorem t55 (E : Eqs s u f) : f 55 = (p55 s u) := (rcp_of (r55 E) (t44 E))
theorem e8 (x0 x1 x2 x3 : ℝ) : ((x0 - (x1 * x2)) * (x3⁻¹)) = ((x0 - (x1 * x2)) / x3) := by field_identity
theorem t56 (E : Eqs s u f) : f 56 = (c6 s u) := ((mul_of (r56 E) (sub_of (r54 E) (t25 E) (mul_of (r53 E) (l17 E) (t52 E))) (t55 E)).trans (e8 (c3 s u) (u 8) (c5 s u) (c2 s u)))
noncomputable def p57 (s u : ℕ → ℝ) : ℝ := ((u 8) * (c6 s u))
theorem t57 (E : Eqs s u f) : f 57 = (p57 s u) := (mul_of (r57 E) (l17 E) (t56 E))
theorem g33 (E : Eqs s u f) : ¬(f 29 < f 188) ↔ (((-3/10:ℝ) - (s 0)) ≤ ((u 8) * (c8 s u))) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r188 E) (t71 E) (t57 E))))
theorem g34 (E : Eqs s u f) : ¬(f 29 < f 193) ↔ (((u 8) * (c8 s u)) ≤ ((3/10:ℝ) - (s 0))) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r193 E) (t57 E) (sub_of (r192 E) (n69 E) (l0 E)))))
theorem e9 (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : ((x0⁻¹) * (((x1 * (x2 + (x3 * x4))) - x5) - (x6 * (x7 + (x1 * x3))))) = ((((x1 * (x2 + (x3 * x4))) - x5) - ((x7 + (x3 * x1)) * x6)) / x0) := by field_identity
theorem t64 (E : Eqs s u f) : f 64 = (c7 s u) := ((mul_of (r64 E) (t55 E) (sub_of (r63 E) (sub_of (r60 E) (mul_of (r59 E) (l10 E) (t23 E)) (t52 E)) (mul_of (r62 E) (l1 E) (add_of (r61 E) (l15 E) (t21 E))))).trans (e9 (c2 s u) (u 1) (s 2) (u 8) (u 9) (c5 s u) (s 1) (u 6)))
noncomputable def p65 (s u : ℕ → ℝ) : ℝ := ((u 8) * (c7 s u))
theorem t65 (E : Eqs s u f) : f 65 = (p65 s u) := (mul_of (r65 E) (l17 E) (t64 E))
theorem g35 (E : Eqs s u f) : ¬(f 29 < f 197) ↔ (((-1:ℝ) - (s 1)) ≤ ((u 8) * (c7 s u))) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r197 E) (t77 E) (t65 E))))
theorem g36 (E : Eqs s u f) : ¬(f 29 < f 202) ↔ (((u 8) * (c7 s u)) ≤ ((1:ℝ) - (s 1))) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r202 E) (t65 E) (sub_of (r201 E) (n68 E) (l1 E)))))
theorem t66 (E : Eqs s u f) : f 66 = (c9 s u) := (sub_of (r66 E) (l18 E) (t56 E))
noncomputable def p67 (s u : ℕ → ℝ) : ℝ := ((u 8) * (c9 s u))
theorem t67 (E : Eqs s u f) : f 67 = (p67 s u) := (mul_of (r67 E) (l17 E) (t66 E))
theorem g37 (E : Eqs s u f) : ¬(f 29 < f 206) ↔ (((-1/50:ℝ) - (s 2)) ≤ ((u 8) * (c9 s u))) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r206 E) (t85 E) (t67 E))))
theorem g38 (E : Eqs s u f) : ¬(f 29 < f 211) ↔ (((u 8) * (c9 s u)) ≤ ((1/50:ℝ) - (s 2))) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r211 E) (t67 E) (sub_of (r210 E) (n83 E) (l2 E)))))
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (1/4:ℝ) := abs_le_of (r183 E) (l19 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (3/10:ℝ) := abs_le_of (r215 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (1:ℝ) := abs_le_of (r216 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (13/10:ℝ) := add_bound (r217 E) (m215 E h) (m216 E h) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (1/50:ℝ) := abs_le_of (r218 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (33/25:ℝ) := add_bound (r219 E) (m217 E h) (m218 E h) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (1:ℝ) := abs_le_of (r220 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (58/25:ℝ) := add_bound (r221 E) (m219 E h) (m220 E h) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (0:ℝ) := abs_le_of (r222 E) (l8 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (58/25:ℝ) := add_bound (r223 E) (m221 E h) (m222 E h) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (25:ℝ) := abs_le_of (r224 E) (l9 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (683/25:ℝ) := add_bound (r225 E) (m223 E h) (m224 E h) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (20000:ℝ) := abs_le_of (r226 E) (l10 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (500683/25:ℝ) := add_bound (r227 E) (m225 E h) (m226 E h) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (2/5:ℝ) := abs_le_of (r228 E) (l11 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (500693/25:ℝ) := add_bound (r229 E) (m227 E h) (m228 E h) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (2:ℝ) := abs_le_of (r230 E) (l12 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (500743/25:ℝ) := add_bound (r231 E) (m229 E h) (m230 E h) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (40:ℝ) := abs_le_of (r232 E) (l13 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (501743/25:ℝ) := add_bound (r233 E) (m231 E h) (m232 E h) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (4/5:ℝ) := abs_le_of (r234 E) (l14 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (501763/25:ℝ) := add_bound (r235 E) (m233 E h) (m234 E h) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (200:ℝ) := abs_le_of (r236 E) (l15 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (506763/25:ℝ) := add_bound (r237 E) (m235 E h) (m236 E h) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (100000:ℝ) := abs_le_of (r238 E) (l16 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (3006763/25:ℝ) := add_bound (r239 E) (m237 E h) (m238 E h) (by norm_num)
theorem m240 (E : Eqs s u f) (h : Valid s u) : f 240 ≤ (1/20:ℝ) := abs_le_of (r240 E) (l17 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m241 (E : Eqs s u f) (h : Valid s u) : f 241 ≤ (12027057/100:ℝ) := add_bound (r241 E) (m239 E h) (m240 E h) (by norm_num)
theorem m242 (E : Eqs s u f) (h : Valid s u) : f 242 ≤ (1:ℝ) := abs_le_of (r242 E) (l18 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m243 (E : Eqs s u f) (h : Valid s u) : f 243 ≤ (12027157/100:ℝ) := add_bound (r243 E) (m241 E h) (m242 E h) (by norm_num)
theorem m244 (E : Eqs s u f) (h : Valid s u) : f 244 ≤ (6013591/50:ℝ) := add_bound (r244 E) (m183 E h) (m243 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P251 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q49) (And.intro ((g1 E).1 q48) (And.intro ((g2 E).1 q51) (And.intro ((g3 E).1 q50) (And.intro ((g4 E).1 q53) (And.intro ((g5 E).1 q52) (And.intro ((g6 E).1 q55) ((g7 E).1 q54)))))))) (And.intro (And.intro ((g8 E).1 q57) (And.intro ((g9 E).1 q56) (And.intro ((g10 E).1 q59) (And.intro ((g11 E).1 q58) (And.intro ((g12 E).1 q61) (And.intro ((g13 E).1 q60) (And.intro ((g14 E).1 q63) ((g15 E).1 q62)))))))) (And.intro (And.intro ((g16 E).1 q65) (And.intro ((g17 E).1 q64) (And.intro ((g18 E).1 q67) (And.intro ((g19 E).1 q66) (And.intro ((g20 E).1 q69) (And.intro ((g21 E).1 q68) (And.intro ((g22 E).1 q71) ((g23 E).1 q70)))))))) (And.intro ((g24 E).1 q73) (And.intro ((g25 E).1 q72) (And.intro ((g26 E).1 q75) (And.intro ((g27 E).1 q74) (And.intro ((g28 E).1 q77) ((g29 E).1 q76))))))))) (And.intro (And.intro ((g30 E).1 q4) (And.intro ((g31 E).1 q2) (And.intro ((g32 E).1 q18) (And.intro ((g33 E).1 q17) (And.intro ((g34 E).1 q15) (And.intro ((g35 E).1 q13) (And.intro ((g36 E).1 q11) ((g37 E).1 q9)))))))) ((g38 E).1 q7)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P251 f := by
  have v75 : P75 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v81 : P81 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v82 : P82 f := And.intro v75 v81
  have v89 : P89 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v90 : P90 f := And.intro v82 v89
  have v95 : P95 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v96 : P96 f := And.intro v90 v95
  have v103 : P103 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v104 : P104 f := And.intro v96 v103
  have v111 : P111 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v112 : P112 f := And.intro v104 v111
  have v118 : P118 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v119 : P119 f := And.intro v112 v118
  have v125 : P125 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v126 : P126 f := And.intro v119 v125
  have v133 : P133 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v134 : P134 f := And.intro v126 v133
  have v141 : P141 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v142 : P142 f := And.intro v134 v141
  have v148 : P148 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v149 : P149 f := And.intro v142 v148
  have v155 : P155 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v156 : P156 f := And.intro v149 v155
  have v163 : P163 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v164 : P164 f := And.intro v156 v163
  have v169 : P169 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v170 : P170 f := And.intro v164 v169
  have v177 : P177 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v178 : P178 f := And.intro v170 v177
  have v187 : P187 f := And.intro ((g32 E).2 h.2.1.2.2.1) v178
  have v191 : P191 f := And.intro v187 ((g33 E).2 h.2.1.2.2.2.1)
  have v196 : P196 f := And.intro v191 ((g34 E).2 h.2.1.2.2.2.2.1)
  have v200 : P200 f := And.intro v196 ((g35 E).2 h.2.1.2.2.2.2.2.1)
  have v205 : P205 f := And.intro v200 ((g36 E).2 h.2.1.2.2.2.2.2.2.1)
  have v209 : P209 f := And.intro v205 ((g37 E).2 h.2.1.2.2.2.2.2.2.2)
  have v214 : P214 f := And.intro v209 ((g38 E).2 h.2.2)
  have v249 : P249 f := And.intro ((g30 E).2 h.2.1.1) ((gt_zero (n29 E) rfl).2 (fits (r246 E) (n245 E) (m244 E h) (by norm_num)))
  have v250 : P250 f := And.intro ((g31 E).2 h.2.1.2.1) v249
  have v251 : P251 f := And.intro v250 v214
  exact v251
theorem valid (E : Eqs s u f) : f 29 < f 251 ↔ Valid s u :=
  ((gt_zero (n29 E) rfl).trans (says_pos (b251 E))).trans ⟨back E, forth E⟩
theorem t58 (E : Eqs s u f) : f 58 = (c12 s u) := (add_of (r58 E) (l0 E) (t57 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 252 = (c12 s u) := (pick_yes (r252 E) (valid E) h).trans (t58 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 252 = (s 0) := (pick_no (r252 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 8 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 254 = (c13 s u) := (pick_yes (r254 E) (valid E) h).trans (add_of (r253 E) (l1 E) (t65 E))
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 254 = (s 1) := (pick_no (r254 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 8 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t255 (E : Eqs s u f) : f 255 = (c10 s u) := (add_of (r255 E) (l2 E) (t67 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 256 = (c14 s u) := (pick_yes (r256 E) (valid E) h).trans (t255 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 256 = (s 2) := (pick_no (r256 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 8 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t259 (E : Eqs s u f) : f 259 = (c19 s u) := (unless_of (r259 E) ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r258 E) (n257 E) (t35 E)))) (l3 E) (n68 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 260 = (c19 s u) := (pick_yes (r260 E) (valid E) h).trans (t259 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 260 = (s 3) := (pick_no (r260 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 8 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t261 (E : Eqs s u f) : f 261 = (c11 s u) := (mul_of (r261 E) (l10 E) (t255 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 262 = (c15 s u) := (pick_yes (r262 E) (valid E) h).trans (t261 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 262 = (s 4) := (pick_no (r262 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 8 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 263 = (c16 s u) := (pick_yes (r263 E) (valid E) h).trans (t35 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 263 = (s 5) := (pick_no (r263 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 8 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 264 = (c17 s u) := (pick_yes (r264 E) (valid E) h).trans (t52 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 264 = (s 6) := (pick_no (r264 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 8 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e10 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t268 (E : Eqs s u f) : f 268 = (c18 s u) := ((add_of (r268 E) (mul_of (r265 E) (t52 E) (t56 E)) (mul_of (r267 E) (l15 E) (mul_of (r266 E) (t56 E) (t56 E)))).trans (e10 (c5 s u) (c6 s u) (u 6)))
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 269 = (c18 s u) := (pick_yes (r269 E) (valid E) h).trans (t268 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 269 = (s 7) := (pick_no (r269 E) (valid E) h).trans (l7 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 8 then 1 else s 7 := (w7 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y8 (E : Eqs s u f) (h : Valid s u) : f 270 = (0:ℝ) := (pick_yes (r270 E) (valid E) h).trans (n29 E)
theorem w8 (E : Eqs s u f) (h : ¬Valid s u) : f 270 = (1:ℝ) := (pick_no (r270 E) (valid E) h).trans (n68 E)
theorem Y8 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 8 = next s u 8 := y8 (eqs s u) h
theorem W8 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 8 = if 8 = 8 then 1 else s 8 := (w8 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 7766881528925469169833722586654425964624499583146123805916086197383508833849517801472 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 894682051503278248464649162042753206016772195267155023121374545330952144008773632 k = true → prog.defR s u k := closed_sound (C := 894682051503278248464649162042753206016772195267155023121374545330952144008773632) (K := []) (N := [11, 44, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.1.2.2.2.2.1))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1.2.2.2.2.1))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.1.2.2.1)))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t44 (eqs s u)) (mul_of (r45 (eqs s u)) (l16 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1.2.2.2.2.1))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.1.2.2.1)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1))))) trivial))) trivial
theorem d191 (s u : ℕ → ℝ) : prog.defR s u 191 := (defR_ite (k := 171) (c := .gt) (a := 187) (b := 29) (x := 190) (y := 29) wf (by decide +kernel) (by decide +kernel) (dU s u 187 (by decide +kernel) (by decide +kernel)) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 2746232009231672834178157872653354060881991504660752498688) (K := []) (N := [11, 44, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t44 (eqs s u)) (mul_of (r45 (eqs s u)) (l16 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b187 (eqs s u)))).1 t0).2.1.1.2.2)))))) trivial))) trivial 190 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 29 (by decide +kernel) (by decide +kernel))))
theorem d196 (s u : ℕ → ℝ) : prog.defR s u 196 := (defR_ite (k := 176) (c := .gt) (a := 191) (b := 29) (x := 195) (y := 29) wf (by decide +kernel) (by decide +kernel) (d191 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 94156526030800211457536841348114996242421063612874726834176) (K := []) (N := [11, 44, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t44 (eqs s u)) (mul_of (r45 (eqs s u)) (l16 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b191 (eqs s u)))).1 t0).1.2.1.1.2.2)))))) trivial))) trivial 195 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 29 (by decide +kernel) (by decide +kernel))))
theorem d200 (s u : ℕ → ℝ) : prog.defR s u 200 := (defR_ite (k := 180) (c := .gt) (a := 196) (b := 29) (x := 199) (y := 29) wf (by decide +kernel) (by decide +kernel) (d196 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1406070788726616491099216830798517277433969614194404861411328) (K := []) (N := [11, 44, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t44 (eqs s u)) (mul_of (r45 (eqs s u)) (l16 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.2.1.1.2.2)))))) trivial))) trivial 199 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 29 (by decide +kernel) (by decide +kernel))))
theorem d205 (s u : ℕ → ℝ) : prog.defR s u 205 := (defR_ite (k := 185) (c := .gt) (a := 200) (b := 29) (x := 204) (y := 29) wf (by decide +kernel) (by decide +kernel) (d200 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 48208141327769708266258862770234878075666458216940503219306496) (K := []) (N := [11, 44, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t44 (eqs s u)) (mul_of (r45 (eqs s u)) (l16 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b200 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)))))) trivial))) trivial 204 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 29 (by decide +kernel) (by decide +kernel))))
theorem d209 (s u : ℕ → ℝ) : prog.defR s u 209 := (defR_ite (k := 189) (c := .gt) (a := 205) (b := 29) (x := 208) (y := 29) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 719908243828027643442799017368840845987975897209142642543165440) (K := []) (N := [11, 44, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t44 (eqs s u)) (mul_of (r45 (eqs s u)) (l16 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b205 (eqs s u)))).1 t0).1.1.1.1.2.1.1.2.2)))))) trivial))) trivial 208 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 29 (by decide +kernel) (by decide +kernel))))
theorem d214 (s u : ℕ → ℝ) : prog.defR s u 214 := (defR_ite (k := 194) (c := .gt) (a := 209) (b := 29) (x := 213) (y := 29) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 24682568359818090632324537738360257574750709907713564235569037312) (K := []) (N := [11, 44, 46]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (t44 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r46 (eqs s u)) (t44 (eqs s u)) (mul_of (r45 (eqs s u)) (l16 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c2 s u) from (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.1.2.2)))) (mul_pos (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.2.2)) 2) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.1.1.1.1.1.1.2.2))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n29 (eqs s u)) rfl).trans (says_pos (b209 (eqs s u)))).1 t0).1.1.1.1.1.2.1.1.2.2)))))) trivial))) trivial 213 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 29 (by decide +kernel) (by decide +kernel))))
theorem d251 (s u : ℕ → ℝ) : prog.defR s u 251 := (defR_ite (k := 231) (c := .gt) (a := 250) (b := 29) (x := 214) (y := 29) wf (by decide +kernel) (by decide +kernel) (dU s u 250 (by decide +kernel) (by decide +kernel)) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t0 => (d214 s u)) (fun t0 => (dU s u 29 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 58 := dV h 58 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 232) (c := .gt) (a := 251) (b := 29) (x := 58) (y := 0) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 253 := dV h 253 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 234) (c := .gt) (a := 251) (b := 29) (x := 253) (y := 1) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 255 := dV h 255 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 236) (c := .gt) (a := 251) (b := 29) (x := 255) (y := 2) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 259 := dV h 259 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 240) (c := .gt) (a := 251) (b := 29) (x := 259) (y := 3) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 261 := dV h 261 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 242) (c := .gt) (a := 251) (b := 29) (x := 261) (y := 4) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 35 := dV h 35 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 243) (c := .gt) (a := 251) (b := 29) (x := 35) (y := 5) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 244) (c := .gt) (a := 251) (b := 29) (x := 52) (y := 6) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 268 := dV h 268 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 249) (c := .gt) (a := 251) (b := 29) (x := 268) (y := 7) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 7) (by decide)))
theorem V8 (h : Valid s u) : prog.defR s u 29 := dV h 29 (by decide +kernel) (by decide +kernel)
theorem D8 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 8 0) := defR_ite (k := 250) (c := .gt) (a := 251) (b := 29) (x := 29) (y := 68) wf (by decide +kernel) (by decide +kernel) (d251 s u) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V8 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 68 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 9 11 8 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h)) (Y8 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 8 then 1 else s j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h)) (W8 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u)) (D8 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 9 11 8 Valid next := judged

#print axioms verdict
