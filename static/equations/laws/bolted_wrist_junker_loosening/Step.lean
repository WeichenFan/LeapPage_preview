import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract bolted_wrist_junker_loosening, SHA-256 5abb9de3c3e2c7c74f1c240028dcda32442eeb67cd597d10e58b9a239c06baa4. `s j` are the states, `u k` the inputs:
(s 0) u_lat
(s 1) v_lat
(s 2) F_clamp
(s 3) bolt_loose
(s 4) F_bolt
(s 5) F_excess
(s 6) P_diss
(s 7) invalid
(u 0) m_flange
(u 1) k_bolt
(u 2) k_axial
(u 3) c_flange
(u 4) mu_head
(u 5) alpha_unw
(u 6) F_init
(u 7) dt
(u 8) F_shear
-/

/-- r_v -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((((u 8) - ((u 1) * (s 0))) - (((u 3) + ((u 7) * (u 1))) * (s 1))) / (((u 0) + ((u 7) * (u 3))) + (((u 7) ^ 2) * (u 1))))
/-- v_next -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (c0 s u)))
/-- r_u -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- u_next -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * (c2 s u)))
/-- Fb_val -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 1) * (abs (c3 s u)))
/-- Fex_val -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (max (0:ℝ) (((u 1) * (abs (s 0))) - ((u 4) * (s 2))))
/-- r_F -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((-(u 5)) * (c5 s u)) * (abs (s 1)))
/-- next.u_lat -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * (c2 s u)))
/-- next.v_lat -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (c0 s u)))
/-- next.F_clamp -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 7) * (c6 s u)))
/-- next.F_bolt -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.F_excess -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.P_diss -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((u 3) * ((c1 s u) ^ 2))
/-- next.bolt_loose -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (sel ((c9 s u) ≤ ((4/5:ℝ) * (u 6))) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1/1000:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/1000:ℝ)) ∧ ((-1/2:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1/2:ℝ)) ∧ ((1000:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (20000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (15:ℝ)) ∧ ((1000000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (30000000:ℝ)) ∧ ((50000000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1000000000:ℝ)) ∧ ((5:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (2000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((2/25:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (2/5:ℝ)) ∧ ((1/20:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (50:ℝ)) ∧ ((2000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (20000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/100:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((-6000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (6000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((s 2) ≤ (u 6)) ∧ (((-1/1000:ℝ) - (s 0)) ≤ ((u 7) * (c2 s u))) ∧ (((u 7) * (c2 s u)) ≤ ((1/1000:ℝ) - (s 0))) ∧ (((-1/2:ℝ) - (s 1)) ≤ ((u 7) * (c0 s u))) ∧ (((u 7) * (c0 s u)) ≤ ((1/2:ℝ) - (s 1))) ∧ (((1000:ℝ) - (s 2)) ≤ ((u 7) * (c6 s u)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c7 s u), (c8 s u), (c9 s u), (c13 s u), (c10 s u), (c11 s u), (c12 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 9, [
    .bin .mul 0 9,
    .bin .sub 16 17,
    .bin .mul 9 15,
    .bin .add 11 19,
    .bin .mul 1 20,
    .bin .sub 18 21,
    .bin .mul 11 15,
    .bin .add 8 23,
    .bin .mul 15 15,
    .bin .mul 9 25,
    .bin .add 24 26,
    .una .rcp 27,
    .bin .mul 22 28,
    .bin .mul 15 29,
    .bin .add 1 30,
    .bin .mul 15 31,
    .bin .add 0 32,
    .una .neg 13,
    .lit 0x0000000000000000 (0) 1,
    .una .abs 0,
    .bin .mul 9 36,
    .bin .mul 2 12,
    .bin .sub 37 38,
    .bin .max 39 35,
    .bin .mul 34 40,
    .una .abs 1,
    .bin .mul 41 42,
    .bin .mul 15 43,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .lit 0xbf50624dd2f1a9fc (-1) 1000,
    .bin .sub 47 0,
    .ite .gt 48 35 45 35,
    .bin .sub 45 49,
    .bin .sub 0 46,
    .ite .gt 51 35 35 50,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfe0000000000000 (-1) 2,
    .bin .sub 54 1,
    .ite .gt 55 35 45 35,
    .bin .sub 45 56,
    .bin .sub 1 53,
    .ite .gt 58 35 35 57,
    .ite .gt 52 35 59 35,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 61 2,
    .ite .gt 62 35 45 35,
    .bin .sub 45 63,
    .lit 0x40d3880000000000 (20000) 1,
    .bin .sub 2 65,
    .ite .gt 66 35 35 64,
    .ite .gt 60 35 67 35,
    .una .neg 3,
    .ite .gt 69 35 45 35,
    .bin .sub 45 70,
    .bin .sub 3 45,
    .ite .gt 72 35 35 71,
    .ite .gt 68 35 73 35,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 75 8,
    .ite .gt 76 35 45 35,
    .bin .sub 45 77,
    .lit 0x402e000000000000 (15) 1,
    .bin .sub 8 79,
    .ite .gt 80 35 35 78,
    .ite .gt 74 35 81 35,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 83 9,
    .ite .gt 84 35 45 35,
    .bin .sub 45 85,
    .lit 0x417c9c3800000000 (30000000) 1,
    .bin .sub 9 87,
    .ite .gt 88 35 35 86,
    .ite .gt 82 35 89 35,
    .lit 0x4187d78400000000 (50000000) 1,
    .bin .sub 91 10,
    .ite .gt 92 35 45 35,
    .bin .sub 45 93,
    .lit 0x41cdcd6500000000 (1000000000) 1,
    .bin .sub 10 95,
    .ite .gt 96 35 35 94,
    .ite .gt 90 35 97 35,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 99 11,
    .ite .gt 100 35 45 35,
    .bin .sub 45 101,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 11 103,
    .ite .gt 104 35 35 102,
    .ite .gt 98 35 105 35,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 107 12,
    .ite .gt 108 35 45 35,
    .bin .sub 45 109,
    .lit 0x3fd999999999999a (2) 5,
    .bin .sub 12 111,
    .ite .gt 112 35 35 110,
    .ite .gt 106 35 113 35,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 115 13,
    .ite .gt 116 35 45 35,
    .bin .sub 45 117,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 13 119,
    .ite .gt 120 35 35 118,
    .ite .gt 114 35 121 35,
    .bin .sub 103 14,
    .ite .gt 123 35 45 35,
    .bin .sub 45 124,
    .bin .sub 14 65,
    .ite .gt 126 35 35 125,
    .ite .gt 122 35 127 35,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 129 15,
    .ite .gt 130 35 45 35,
    .bin .sub 45 131,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 15 133,
    .ite .gt 134 35 35 132,
    .ite .gt 128 35 135 35,
    .lit 0x40b7700000000000 (6000) 1,
    .lit 0xc0b7700000000000 (-6000) 1,
    .bin .sub 138 16,
    .ite .gt 139 35 45 35,
    .bin .sub 45 140,
    .bin .sub 16 137,
    .ite .gt 142 35 35 141,
    .ite .gt 136 35 143 35,
    .bin .sub 2 14,
    .ite .gt 145 35 35 144,
    .bin .sub 48 32,
    .ite .gt 147 35 45 35,
    .bin .sub 45 148,
    .ite .gt 146 35 149 35,
    .bin .sub 46 0,
    .bin .sub 32 151,
    .ite .gt 152 35 45 35,
    .bin .sub 45 153,
    .ite .gt 150 35 154 35,
    .bin .sub 55 30,
    .ite .gt 156 35 45 35,
    .bin .sub 45 157,
    .ite .gt 155 35 158 35,
    .bin .sub 53 1,
    .bin .sub 30 160,
    .ite .gt 161 35 45 35,
    .bin .sub 45 162,
    .ite .gt 159 35 163 35,
    .bin .sub 62 44,
    .ite .gt 165 35 35 164,
    .bin .add 36 42,
    .una .abs 2,
    .bin .add 167 168,
    .una .abs 3,
    .bin .add 169 170,
    .una .abs 7,
    .bin .add 171 172,
    .una .abs 8,
    .bin .add 173 174,
    .una .abs 9,
    .bin .add 175 176,
    .una .abs 10,
    .bin .add 177 178,
    .una .abs 11,
    .bin .add 179 180,
    .una .abs 12,
    .bin .add 181 182,
    .una .abs 13,
    .bin .add 183 184,
    .una .abs 14,
    .bin .add 185 186,
    .una .abs 15,
    .bin .add 187 188,
    .una .abs 16,
    .bin .add 189 190,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 192 191,
    .ite .gt 193 35 45 35,
    .una .neg 7,
    .ite .gt 195 35 35 194,
    .ite .gt 7 35 35 196,
    .ite .gt 197 35 166 35,
    .ite .gt 198 35 33 0,
    .ite .gt 198 35 31 1,
    .bin .add 2 44,
    .ite .gt 198 35 201 2,
    .lit 0x3fe999999999999a (4) 5,
    .bin .mul 14 203,
    .bin .sub 201 204,
    .ite .gt 205 35 3 45,
    .ite .gt 198 35 206 3,
    .una .abs 33,
    .bin .mul 9 208,
    .ite .gt 198 35 209 4,
    .ite .gt 198 35 40 5,
    .bin .mul 31 31,
    .bin .mul 11 212,
    .ite .gt 198 35 213 6,
    .ite .gt 198 35 35 45,
    .lit 0xbf50624dd2f1a9fc (-1152921504606847) 1152921504606846976,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3fd999999999999a (3602879701896397) 9007199254740992,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488],
  [199, 200, 202, 207, 210, 211, 214, 215], [⟨.ge, 0, 216⟩, ⟨.le, 0, 217⟩, ⟨.ge, 1, 54⟩, ⟨.le, 1, 53⟩, ⟨.ge, 2, 61⟩, ⟨.le, 2, 65⟩, ⟨.ge, 3, 35⟩, ⟨.le, 3, 45⟩, ⟨.ge, 7, 35⟩, ⟨.le, 7, 35⟩, ⟨.ge, 8, 218⟩, ⟨.le, 8, 79⟩, ⟨.ge, 9, 83⟩, ⟨.le, 9, 87⟩, ⟨.ge, 10, 91⟩, ⟨.le, 10, 95⟩, ⟨.ge, 11, 99⟩, ⟨.le, 11, 103⟩, ⟨.ge, 12, 219⟩, ⟨.le, 12, 220⟩, ⟨.ge, 13, 221⟩, ⟨.le, 13, 119⟩, ⟨.ge, 14, 103⟩, ⟨.le, 14, 65⟩, ⟨.ge, 15, 222⟩, ⟨.le, 15, 223⟩, ⟨.ge, 16, 138⟩, ⟨.le, 16, 137⟩]⟩

def B0 : List Node := [.bin .mul 0 9, .bin .sub 16 17, .bin .mul 9 15, .bin .add 11 19, .bin .mul 1 20, .bin .sub 18 21, .bin .mul 11 15, .bin .add 8 23, .bin .mul 15 15, .bin .mul 9 25, .bin .add 24 26, .una .rcp 27, .bin .mul 22 28, .bin .mul 15 29, .bin .add 1 30, .bin .mul 15 31, .bin .add 0 32, .una .neg 13, .lit 0x0000000000000000 (0) 1, .una .abs 0, .bin .mul 9 36, .bin .mul 2 12, .bin .sub 37 38, .bin .max 39 35, .bin .mul 34 40]
def B1 : List Node := [.una .abs 1, .bin .mul 41 42, .bin .mul 15 43, .lit 0x3ff0000000000000 (1) 1, .lit 0x3f50624dd2f1a9fc (1) 1000, .lit 0xbf50624dd2f1a9fc (-1) 1000, .bin .sub 47 0, .ite .gt 48 35 45 35, .bin .sub 45 49, .bin .sub 0 46, .ite .gt 51 35 35 50, .lit 0x3fe0000000000000 (1) 2, .lit 0xbfe0000000000000 (-1) 2, .bin .sub 54 1, .ite .gt 55 35 45 35, .bin .sub 45 56, .bin .sub 1 53, .ite .gt 58 35 35 57, .ite .gt 52 35 59 35, .lit 0x408f400000000000 (1000) 1, .bin .sub 61 2, .ite .gt 62 35 45 35, .bin .sub 45 63, .lit 0x40d3880000000000 (20000) 1, .bin .sub 2 65]
def B2 : List Node := [.ite .gt 66 35 35 64, .ite .gt 60 35 67 35, .una .neg 3, .ite .gt 69 35 45 35, .bin .sub 45 70, .bin .sub 3 45, .ite .gt 72 35 35 71, .ite .gt 68 35 73 35, .lit 0x3fb999999999999a (1) 10, .bin .sub 75 8, .ite .gt 76 35 45 35, .bin .sub 45 77, .lit 0x402e000000000000 (15) 1, .bin .sub 8 79, .ite .gt 80 35 35 78, .ite .gt 74 35 81 35, .lit 0x412e848000000000 (1000000) 1, .bin .sub 83 9, .ite .gt 84 35 45 35, .bin .sub 45 85, .lit 0x417c9c3800000000 (30000000) 1, .bin .sub 9 87, .ite .gt 88 35 35 86, .ite .gt 82 35 89 35, .lit 0x4187d78400000000 (50000000) 1]
def B3 : List Node := [.bin .sub 91 10, .ite .gt 92 35 45 35, .bin .sub 45 93, .lit 0x41cdcd6500000000 (1000000000) 1, .bin .sub 10 95, .ite .gt 96 35 35 94, .ite .gt 90 35 97 35, .lit 0x4014000000000000 (5) 1, .bin .sub 99 11, .ite .gt 100 35 45 35, .bin .sub 45 101, .lit 0x409f400000000000 (2000) 1, .bin .sub 11 103, .ite .gt 104 35 35 102, .ite .gt 98 35 105 35, .lit 0x3fb47ae147ae147b (2) 25, .bin .sub 107 12, .ite .gt 108 35 45 35, .bin .sub 45 109, .lit 0x3fd999999999999a (2) 5, .bin .sub 12 111, .ite .gt 112 35 35 110, .ite .gt 106 35 113 35, .lit 0x3fa999999999999a (1) 20, .bin .sub 115 13]
def B4 : List Node := [.ite .gt 116 35 45 35, .bin .sub 45 117, .lit 0x4049000000000000 (50) 1, .bin .sub 13 119, .ite .gt 120 35 35 118, .ite .gt 114 35 121 35, .bin .sub 103 14, .ite .gt 123 35 45 35, .bin .sub 45 124, .bin .sub 14 65, .ite .gt 126 35 35 125, .ite .gt 122 35 127 35, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 129 15, .ite .gt 130 35 45 35, .bin .sub 45 131, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 15 133, .ite .gt 134 35 35 132, .ite .gt 128 35 135 35, .lit 0x40b7700000000000 (6000) 1, .lit 0xc0b7700000000000 (-6000) 1, .bin .sub 138 16, .ite .gt 139 35 45 35, .bin .sub 45 140]
def B5 : List Node := [.bin .sub 16 137, .ite .gt 142 35 35 141, .ite .gt 136 35 143 35, .bin .sub 2 14, .ite .gt 145 35 35 144, .bin .sub 48 32, .ite .gt 147 35 45 35, .bin .sub 45 148, .ite .gt 146 35 149 35, .bin .sub 46 0, .bin .sub 32 151, .ite .gt 152 35 45 35, .bin .sub 45 153, .ite .gt 150 35 154 35, .bin .sub 55 30, .ite .gt 156 35 45 35, .bin .sub 45 157, .ite .gt 155 35 158 35, .bin .sub 53 1, .bin .sub 30 160, .ite .gt 161 35 45 35, .bin .sub 45 162, .ite .gt 159 35 163 35, .bin .sub 62 44, .ite .gt 165 35 35 164]
def B6 : List Node := [.bin .add 36 42, .una .abs 2, .bin .add 167 168, .una .abs 3, .bin .add 169 170, .una .abs 7, .bin .add 171 172, .una .abs 8, .bin .add 173 174, .una .abs 9, .bin .add 175 176, .una .abs 10, .bin .add 177 178, .una .abs 11, .bin .add 179 180, .una .abs 12, .bin .add 181 182, .una .abs 13, .bin .add 183 184, .una .abs 14, .bin .add 185 186, .una .abs 15, .bin .add 187 188, .una .abs 16, .bin .add 189 190]
def B7 : List Node := [.lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 192 191, .ite .gt 193 35 45 35, .una .neg 7, .ite .gt 195 35 35 194, .ite .gt 7 35 35 196, .ite .gt 197 35 166 35, .ite .gt 198 35 33 0, .ite .gt 198 35 31 1, .bin .add 2 44, .ite .gt 198 35 201 2, .lit 0x3fe999999999999a (4) 5, .bin .mul 14 203, .bin .sub 201 204, .ite .gt 205 35 3 45, .ite .gt 198 35 206 3, .una .abs 33, .bin .mul 9 208, .ite .gt 198 35 209 4, .ite .gt 198 35 40 5, .bin .mul 31 31, .bin .mul 11 212, .ite .gt 198 35 213 6, .ite .gt 198 35 35 45, .lit 0xbf50624dd2f1a9fc (-1152921504606847) 1152921504606846976]
def B8 : List Node := [.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3fd999999999999a (3602879701896397) 9007199254740992, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488]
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
  state : ∀ k < 8, f k = s k
  input : ∀ k < 9, f (8 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 17 = f 0 * f 9 ∧ f 18 = f 16 - f 17 ∧ f 19 = f 9 * f 15 ∧ f 20 = f 11 + f 19 ∧ f 21 = f 1 * f 20 ∧ f 22 = f 18 - f 21 ∧ f 23 = f 11 * f 15 ∧ f 24 = f 8 + f 23 ∧ f 25 = f 15 * f 15 ∧ f 26 = f 9 * f 25 ∧ f 27 = f 24 + f 26 ∧ f 28 = (f 27)⁻¹ ∧ f 29 = f 22 * f 28 ∧ f 30 = f 15 * f 29 ∧ f 31 = f 1 + f 30 ∧ f 32 = f 15 * f 31 ∧ f 33 = f 0 + f 32 ∧ f 34 = -f 13 ∧ f 35 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 36 = |f 0| ∧ f 37 = f 9 * f 36 ∧ f 38 = f 2 * f 12 ∧ f 39 = f 37 - f 38 ∧ f 40 = max (f 39) (f 35) ∧ f 41 = f 34 * f 40 ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 0 * f 9 := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 16 - f 17 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = f 9 * f 15 := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 11 + f 19 := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 1 * f 20 := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 18 - f 21 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 11 * f 15 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 8 + f 23 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 15 * f 15 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 9 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 24 + f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (f 27)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 22 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 15 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 1 + f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 15 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 0 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = -f 13 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = |f 0| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 9 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 2 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 37 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = max (f 39) (f 35) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 34 * f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = |f 1| ∧ f 43 = f 41 * f 42 ∧ f 44 = f 15 * f 43 ∧ f 45 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 46 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 47 = (((-1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 48 = f 47 - f 0 ∧ f 49 = sel (f 35 < f 48) (f 45) (f 35) ∧ f 50 = f 45 - f 49 ∧ f 51 = f 0 - f 46 ∧ f 52 = sel (f 35 < f 51) (f 35) (f 50) ∧ f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 54 = (((-1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 55 = f 54 - f 1 ∧ f 56 = sel (f 35 < f 55) (f 45) (f 35) ∧ f 57 = f 45 - f 56 ∧ f 58 = f 1 - f 53 ∧ f 59 = sel (f 35 < f 58) (f 35) (f 57) ∧ f 60 = sel (f 35 < f 52) (f 59) (f 35) ∧ f 61 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 62 = f 61 - f 2 ∧ f 63 = sel (f 35 < f 62) (f 45) (f 35) ∧ f 64 = f 45 - f 63 ∧ f 65 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 66 = f 2 - f 65 ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = |f 1| := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 41 * f 42 := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = f 15 * f 43 := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((-1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 47 - f 0 := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 35 < f 48) (f 45) (f 35) := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 45 - f 49 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 0 - f 46 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 35 < f 51) (f 35) (f 50) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((-1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 54 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 35 < f 55) (f 45) (f 35) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 45 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 1 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 35 < f 58) (f 35) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 35 < f 52) (f 59) (f 35) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 61 - f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 35 < f 62) (f 45) (f 35) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 45 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 2 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = sel (f 35 < f 66) (f 35) (f 64) ∧ f 68 = sel (f 35 < f 60) (f 67) (f 35) ∧ f 69 = -f 3 ∧ f 70 = sel (f 35 < f 69) (f 45) (f 35) ∧ f 71 = f 45 - f 70 ∧ f 72 = f 3 - f 45 ∧ f 73 = sel (f 35 < f 72) (f 35) (f 71) ∧ f 74 = sel (f 35 < f 68) (f 73) (f 35) ∧ f 75 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 76 = f 75 - f 8 ∧ f 77 = sel (f 35 < f 76) (f 45) (f 35) ∧ f 78 = f 45 - f 77 ∧ f 79 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 80 = f 8 - f 79 ∧ f 81 = sel (f 35 < f 80) (f 35) (f 78) ∧ f 82 = sel (f 35 < f 74) (f 81) (f 35) ∧ f 83 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = f 83 - f 9 ∧ f 85 = sel (f 35 < f 84) (f 45) (f 35) ∧ f 86 = f 45 - f 85 ∧ f 87 = (((30000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 88 = f 9 - f 87 ∧ f 89 = sel (f 35 < f 88) (f 35) (f 86) ∧ f 90 = sel (f 35 < f 82) (f 89) (f 35) ∧ f 91 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 35 < f 66) (f 35) (f 64) := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 35 < f 60) (f 67) (f 35) := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = -f 3 := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 35 < f 69) (f 45) (f 35) := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 45 - f 70 := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 3 - f 45 := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 35 < f 72) (f 35) (f 71) := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 35 < f 68) (f 73) (f 35) := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 75 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 35 < f 76) (f 45) (f 35) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 45 - f 77 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 8 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 35 < f 80) (f 35) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 35 < f 74) (f 81) (f 35) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 83 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 35 < f 84) (f 45) (f 35) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 45 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((30000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 9 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 35 < f 88) (f 35) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 35 < f 82) (f 89) (f 35) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = f 91 - f 10 ∧ f 93 = sel (f 35 < f 92) (f 45) (f 35) ∧ f 94 = f 45 - f 93 ∧ f 95 = (((1000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 96 = f 10 - f 95 ∧ f 97 = sel (f 35 < f 96) (f 35) (f 94) ∧ f 98 = sel (f 35 < f 90) (f 97) (f 35) ∧ f 99 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 100 = f 99 - f 11 ∧ f 101 = sel (f 35 < f 100) (f 45) (f 35) ∧ f 102 = f 45 - f 101 ∧ f 103 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 104 = f 11 - f 103 ∧ f 105 = sel (f 35 < f 104) (f 35) (f 102) ∧ f 106 = sel (f 35 < f 98) (f 105) (f 35) ∧ f 107 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 108 = f 107 - f 12 ∧ f 109 = sel (f 35 < f 108) (f 45) (f 35) ∧ f 110 = f 45 - f 109 ∧ f 111 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 112 = f 12 - f 111 ∧ f 113 = sel (f 35 < f 112) (f 35) (f 110) ∧ f 114 = sel (f 35 < f 106) (f 113) (f 35) ∧ f 115 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 116 = f 115 - f 13 ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = f 91 - f 10 := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 35 < f 92) (f 45) (f 35) := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = f 45 - f 93 := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = (((1000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 10 - f 95 := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 35 < f 96) (f 35) (f 94) := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 35 < f 90) (f 97) (f 35) := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 99 - f 11 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 35 < f 100) (f 45) (f 35) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 45 - f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 11 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 35 < f 104) (f 35) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 35 < f 98) (f 105) (f 35) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 107 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 35 < f 108) (f 45) (f 35) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 45 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 12 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 35 < f 112) (f 35) (f 110) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 35 < f 106) (f 113) (f 35) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 115 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = sel (f 35 < f 116) (f 45) (f 35) ∧ f 118 = f 45 - f 117 ∧ f 119 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 120 = f 13 - f 119 ∧ f 121 = sel (f 35 < f 120) (f 35) (f 118) ∧ f 122 = sel (f 35 < f 114) (f 121) (f 35) ∧ f 123 = f 103 - f 14 ∧ f 124 = sel (f 35 < f 123) (f 45) (f 35) ∧ f 125 = f 45 - f 124 ∧ f 126 = f 14 - f 65 ∧ f 127 = sel (f 35 < f 126) (f 35) (f 125) ∧ f 128 = sel (f 35 < f 122) (f 127) (f 35) ∧ f 129 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 130 = f 129 - f 15 ∧ f 131 = sel (f 35 < f 130) (f 45) (f 35) ∧ f 132 = f 45 - f 131 ∧ f 133 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 134 = f 15 - f 133 ∧ f 135 = sel (f 35 < f 134) (f 35) (f 132) ∧ f 136 = sel (f 35 < f 128) (f 135) (f 35) ∧ f 137 = (((6000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 138 = (((-6000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 139 = f 138 - f 16 ∧ f 140 = sel (f 35 < f 139) (f 45) (f 35) ∧ f 141 = f 45 - f 140 ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 35 < f 116) (f 45) (f 35) := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = f 45 - f 117 := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 13 - f 119 := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 35 < f 120) (f 35) (f 118) := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 35 < f 114) (f 121) (f 35) := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 103 - f 14 := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 35 < f 123) (f 45) (f 35) := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 45 - f 124 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 14 - f 65 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 35 < f 126) (f 35) (f 125) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 35 < f 122) (f 127) (f 35) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 129 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 35 < f 130) (f 45) (f 35) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 45 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 15 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 35 < f 134) (f 35) (f 132) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 35 < f 128) (f 135) (f 35) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((6000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = (((-6000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 138 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 35 < f 139) (f 45) (f 35) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 45 - f 140 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = f 16 - f 137 ∧ f 143 = sel (f 35 < f 142) (f 35) (f 141) ∧ f 144 = sel (f 35 < f 136) (f 143) (f 35) ∧ f 145 = f 2 - f 14 ∧ f 146 = sel (f 35 < f 145) (f 35) (f 144) ∧ f 147 = f 48 - f 32 ∧ f 148 = sel (f 35 < f 147) (f 45) (f 35) ∧ f 149 = f 45 - f 148 ∧ f 150 = sel (f 35 < f 146) (f 149) (f 35) ∧ f 151 = f 46 - f 0 ∧ f 152 = f 32 - f 151 ∧ f 153 = sel (f 35 < f 152) (f 45) (f 35) ∧ f 154 = f 45 - f 153 ∧ f 155 = sel (f 35 < f 150) (f 154) (f 35) ∧ f 156 = f 55 - f 30 ∧ f 157 = sel (f 35 < f 156) (f 45) (f 35) ∧ f 158 = f 45 - f 157 ∧ f 159 = sel (f 35 < f 155) (f 158) (f 35) ∧ f 160 = f 53 - f 1 ∧ f 161 = f 30 - f 160 ∧ f 162 = sel (f 35 < f 161) (f 45) (f 35) ∧ f 163 = f 45 - f 162 ∧ f 164 = sel (f 35 < f 159) (f 163) (f 35) ∧ f 165 = f 62 - f 44 ∧ f 166 = sel (f 35 < f 165) (f 35) (f 164) ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = f 16 - f 137 := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 35 < f 142) (f 35) (f 141) := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 35 < f 136) (f 143) (f 35) := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 2 - f 14 := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 35 < f 145) (f 35) (f 144) := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 48 - f 32 := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 35 < f 147) (f 45) (f 35) := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 45 - f 148 := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 35 < f 146) (f 149) (f 35) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 46 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 32 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 35 < f 152) (f 45) (f 35) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 45 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 35 < f 150) (f 154) (f 35) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 55 - f 30 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 35 < f 156) (f 45) (f 35) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 45 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 35 < f 155) (f 158) (f 35) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 53 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 30 - f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 35 < f 161) (f 45) (f 35) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 45 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 35 < f 159) (f 163) (f 35) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 62 - f 44 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 35 < f 165) (f 35) (f 164) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = f 36 + f 42 ∧ f 168 = |f 2| ∧ f 169 = f 167 + f 168 ∧ f 170 = |f 3| ∧ f 171 = f 169 + f 170 ∧ f 172 = |f 7| ∧ f 173 = f 171 + f 172 ∧ f 174 = |f 8| ∧ f 175 = f 173 + f 174 ∧ f 176 = |f 9| ∧ f 177 = f 175 + f 176 ∧ f 178 = |f 10| ∧ f 179 = f 177 + f 178 ∧ f 180 = |f 11| ∧ f 181 = f 179 + f 180 ∧ f 182 = |f 12| ∧ f 183 = f 181 + f 182 ∧ f 184 = |f 13| ∧ f 185 = f 183 + f 184 ∧ f 186 = |f 14| ∧ f 187 = f 185 + f 186 ∧ f 188 = |f 15| ∧ f 189 = f 187 + f 188 ∧ f 190 = |f 16| ∧ f 191 = f 189 + f 190 ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = f 36 + f 42 := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = |f 2| := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = f 167 + f 168 := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 3| := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 169 + f 170 := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = |f 7| := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 171 + f 172 := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = |f 8| := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 173 + f 174 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 175 + f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 177 + f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 179 + f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 181 + f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 183 + f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 185 + f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = |f 15| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 187 + f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = |f 16| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 189 + f 190 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 193 = f 192 - f 191 ∧ f 194 = sel (f 35 < f 193) (f 45) (f 35) ∧ f 195 = -f 7 ∧ f 196 = sel (f 35 < f 195) (f 35) (f 194) ∧ f 197 = sel (f 35 < f 7) (f 35) (f 196) ∧ f 198 = sel (f 35 < f 197) (f 166) (f 35) ∧ f 199 = sel (f 35 < f 198) (f 33) (f 0) ∧ f 200 = sel (f 35 < f 198) (f 31) (f 1) ∧ f 201 = f 2 + f 44 ∧ f 202 = sel (f 35 < f 198) (f 201) (f 2) ∧ f 203 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 204 = f 14 * f 203 ∧ f 205 = f 201 - f 204 ∧ f 206 = sel (f 35 < f 205) (f 3) (f 45) ∧ f 207 = sel (f 35 < f 198) (f 206) (f 3) ∧ f 208 = |f 33| ∧ f 209 = f 9 * f 208 ∧ f 210 = sel (f 35 < f 198) (f 209) (f 4) ∧ f 211 = sel (f 35 < f 198) (f 40) (f 5) ∧ f 212 = f 31 * f 31 ∧ f 213 = f 11 * f 212 ∧ f 214 = sel (f 35 < f 198) (f 213) (f 6) ∧ f 215 = sel (f 35 < f 198) (f 35) (f 45) ∧ f 216 = (((-1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ True := (k7 E).1
theorem r192 (E : Eqs s u f) : f 192 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = f 192 - f 191 := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 35 < f 193) (f 45) (f 35) := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = -f 7 := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 35 < f 195) (f 35) (f 194) := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 35 < f 7) (f 35) (f 196) := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 35 < f 197) (f 166) (f 35) := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 35 < f 198) (f 33) (f 0) := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 35 < f 198) (f 31) (f 1) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 2 + f 44 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 35 < f 198) (f 201) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 14 * f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 201 - f 204 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 35 < f 205) (f 3) (f 45) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 35 < f 198) (f 206) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = |f 33| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 9 * f 208 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = sel (f 35 < f 198) (f 209) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 35 < f 198) (f 40) (f 5) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 31 * f 31 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 11 * f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = sel (f 35 < f 198) (f 213) (f 6) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 35 < f 198) (f 35) (f 45) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = (((-1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 217 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 218 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 219 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 220 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 221 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 222 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 223 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ True := a8 E
theorem r217 (E : Eqs s u f) : f 217 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).1
theorem r218 (E : Eqs s u f) : f 218 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.1
theorem r219 (E : Eqs s u f) : f 219 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.1
theorem r220 (E : Eqs s u f) : f 220 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.1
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
theorem n35 (E : Eqs s u f) : f 35 = (0:ℝ) := lit_of (r35 E) (by norm_num)
theorem n45 (E : Eqs s u f) : f 45 = (1:ℝ) := lit_of (r45 E) (by norm_num)
theorem n46 (E : Eqs s u f) : f 46 = (1/1000:ℝ) := lit_of (r46 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (-1/1000:ℝ) := lit_of (r47 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (1/2:ℝ) := lit_of (r53 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (-1/2:ℝ) := lit_of (r54 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1000:ℝ) := lit_of (r61 E) (by norm_num)
theorem n65 (E : Eqs s u f) : f 65 = (20000:ℝ) := lit_of (r65 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (1/10:ℝ) := lit_of (r75 E) (by norm_num)
theorem n79 (E : Eqs s u f) : f 79 = (15:ℝ) := lit_of (r79 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (1000000:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (30000000:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (50000000:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (1000000000:ℝ) := lit_of (r95 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (5:ℝ) := lit_of (r99 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (2000:ℝ) := lit_of (r103 E) (by norm_num)
theorem n107 (E : Eqs s u f) : f 107 = (2/25:ℝ) := lit_of (r107 E) (by norm_num)
theorem n111 (E : Eqs s u f) : f 111 = (2/5:ℝ) := lit_of (r111 E) (by norm_num)
theorem n115 (E : Eqs s u f) : f 115 = (1/20:ℝ) := lit_of (r115 E) (by norm_num)
theorem n119 (E : Eqs s u f) : f 119 = (50:ℝ) := lit_of (r119 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (1/100000:ℝ) := lit_of (r129 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (1/100:ℝ) := lit_of (r133 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (6000:ℝ) := lit_of (r137 E) (by norm_num)
theorem n138 (E : Eqs s u f) : f 138 = (-6000:ℝ) := lit_of (r138 E) (by norm_num)
theorem n192 (E : Eqs s u f) : f 192 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r192 E) (by norm_num)
theorem n203 (E : Eqs s u f) : f 203 = (4/5:ℝ) := lit_of (r203 E) (by norm_num)
theorem n216 (E : Eqs s u f) : f 216 = (-1152921504606847/1152921504606846976:ℝ) := lit_of (r216 E) (by norm_num)
theorem n217 (E : Eqs s u f) : f 217 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r217 E) (by norm_num)
theorem n218 (E : Eqs s u f) : f 218 = (3602879701896397/36028797018963968:ℝ) := lit_of (r218 E) (by norm_num)
theorem n219 (E : Eqs s u f) : f 219 = (5764607523034235/72057594037927936:ℝ) := lit_of (r219 E) (by norm_num)
theorem n220 (E : Eqs s u f) : f 220 = (3602879701896397/9007199254740992:ℝ) := lit_of (r220 E) (by norm_num)
theorem n221 (E : Eqs s u f) : f 221 = (3602879701896397/72057594037927936:ℝ) := lit_of (r221 E) (by norm_num)
theorem n222 (E : Eqs s u f) : f 222 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r222 E) (by norm_num)
theorem n223 (E : Eqs s u f) : f 223 = (5764607523034235/576460752303423488:ℝ) := lit_of (r223 E) (by norm_num)
def P49 (f : ℕ → ℝ) : Prop := (f 35 < f 48)
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_if (r49 E) (n45 E) (n35 E) Iff.rfl
def P50 (f : ℕ → ℝ) : Prop := ¬P49 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_not (r50 E) (n45 E) (b49 E)
def P52 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 51) ∧ P50 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_and_not (r52 E) Iff.rfl (n35 E) (b50 E)
def P56 (f : ℕ → ℝ) : Prop := (f 35 < f 55)
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_if (r56 E) (n45 E) (n35 E) Iff.rfl
def P57 (f : ℕ → ℝ) : Prop := ¬P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_not (r57 E) (n45 E) (b56 E)
def P59 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 58) ∧ P57 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and_not (r59 E) Iff.rfl (n35 E) (b57 E)
def P60 (f : ℕ → ℝ) : Prop := P52 f ∧ P59 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_and (r60 E) ((gt_zero (n35 E) rfl).trans (says_pos (b52 E))) (b59 E) (n35 E)
def P63 (f : ℕ → ℝ) : Prop := (f 35 < f 62)
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_if (r63 E) (n45 E) (n35 E) Iff.rfl
def P64 (f : ℕ → ℝ) : Prop := ¬P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_not (r64 E) (n45 E) (b63 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 66) ∧ P64 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n35 E) (b64 E)
def P68 (f : ℕ → ℝ) : Prop := P60 f ∧ P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and (r68 E) ((gt_zero (n35 E) rfl).trans (says_pos (b60 E))) (b67 E) (n35 E)
def P70 (f : ℕ → ℝ) : Prop := (f 35 < f 69)
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_if (r70 E) (n45 E) (n35 E) Iff.rfl
def P71 (f : ℕ → ℝ) : Prop := ¬P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_not (r71 E) (n45 E) (b70 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n35 E) (b71 E)
def P74 (f : ℕ → ℝ) : Prop := P68 f ∧ P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and (r74 E) ((gt_zero (n35 E) rfl).trans (says_pos (b68 E))) (b73 E) (n35 E)
def P77 (f : ℕ → ℝ) : Prop := (f 35 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n45 E) (n35 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n45 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 80) ∧ P78 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n35 E) (b78 E)
def P82 (f : ℕ → ℝ) : Prop := P74 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n35 E) rfl).trans (says_pos (b74 E))) (b81 E) (n35 E)
def P85 (f : ℕ → ℝ) : Prop := (f 35 < f 84)
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_if (r85 E) (n45 E) (n35 E) Iff.rfl
def P86 (f : ℕ → ℝ) : Prop := ¬P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_not (r86 E) (n45 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 88) ∧ P86 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n35 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := P82 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n35 E) rfl).trans (says_pos (b82 E))) (b89 E) (n35 E)
def P93 (f : ℕ → ℝ) : Prop := (f 35 < f 92)
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_if (r93 E) (n45 E) (n35 E) Iff.rfl
def P94 (f : ℕ → ℝ) : Prop := ¬P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_not (r94 E) (n45 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 96) ∧ P94 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n35 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := P90 f ∧ P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and (r98 E) ((gt_zero (n35 E) rfl).trans (says_pos (b90 E))) (b97 E) (n35 E)
def P101 (f : ℕ → ℝ) : Prop := (f 35 < f 100)
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_if (r101 E) (n45 E) (n35 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_not (r102 E) (n45 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 104) ∧ P102 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n35 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := P98 f ∧ P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and (r106 E) ((gt_zero (n35 E) rfl).trans (says_pos (b98 E))) (b105 E) (n35 E)
def P109 (f : ℕ → ℝ) : Prop := (f 35 < f 108)
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_if (r109 E) (n45 E) (n35 E) Iff.rfl
def P110 (f : ℕ → ℝ) : Prop := ¬P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_not (r110 E) (n45 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 112) ∧ P110 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and_not (r113 E) Iff.rfl (n35 E) (b110 E)
def P114 (f : ℕ → ℝ) : Prop := P106 f ∧ P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and (r114 E) ((gt_zero (n35 E) rfl).trans (says_pos (b106 E))) (b113 E) (n35 E)
def P117 (f : ℕ → ℝ) : Prop := (f 35 < f 116)
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_if (r117 E) (n45 E) (n35 E) Iff.rfl
def P118 (f : ℕ → ℝ) : Prop := ¬P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_not (r118 E) (n45 E) (b117 E)
def P121 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 120) ∧ P118 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and_not (r121 E) Iff.rfl (n35 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := P114 f ∧ P121 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and (r122 E) ((gt_zero (n35 E) rfl).trans (says_pos (b114 E))) (b121 E) (n35 E)
def P124 (f : ℕ → ℝ) : Prop := (f 35 < f 123)
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_if (r124 E) (n45 E) (n35 E) Iff.rfl
def P125 (f : ℕ → ℝ) : Prop := ¬P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_not (r125 E) (n45 E) (b124 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 126) ∧ P125 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n35 E) (b125 E)
def P128 (f : ℕ → ℝ) : Prop := P122 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n35 E) rfl).trans (says_pos (b122 E))) (b127 E) (n35 E)
def P131 (f : ℕ → ℝ) : Prop := (f 35 < f 130)
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_if (r131 E) (n45 E) (n35 E) Iff.rfl
def P132 (f : ℕ → ℝ) : Prop := ¬P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_not (r132 E) (n45 E) (b131 E)
def P135 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 134) ∧ P132 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n35 E) (b132 E)
def P136 (f : ℕ → ℝ) : Prop := P128 f ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and (r136 E) ((gt_zero (n35 E) rfl).trans (says_pos (b128 E))) (b135 E) (n35 E)
def P140 (f : ℕ → ℝ) : Prop := (f 35 < f 139)
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_if (r140 E) (n45 E) (n35 E) Iff.rfl
def P141 (f : ℕ → ℝ) : Prop := ¬P140 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_not (r141 E) (n45 E) (b140 E)
def P143 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 142) ∧ P141 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and_not (r143 E) Iff.rfl (n35 E) (b141 E)
def P144 (f : ℕ → ℝ) : Prop := P136 f ∧ P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and (r144 E) ((gt_zero (n35 E) rfl).trans (says_pos (b136 E))) (b143 E) (n35 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 145) ∧ P144 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n35 E) (b144 E)
def P148 (f : ℕ → ℝ) : Prop := (f 35 < f 147)
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_if (r148 E) (n45 E) (n35 E) Iff.rfl
def P149 (f : ℕ → ℝ) : Prop := ¬P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_not (r149 E) (n45 E) (b148 E)
def P150 (f : ℕ → ℝ) : Prop := P146 f ∧ P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n35 E) rfl).trans (says_pos (b146 E))) (b149 E) (n35 E)
def P153 (f : ℕ → ℝ) : Prop := (f 35 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n45 E) (n35 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n45 E) (b153 E)
def P155 (f : ℕ → ℝ) : Prop := P150 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n35 E) rfl).trans (says_pos (b150 E))) (b154 E) (n35 E)
def P157 (f : ℕ → ℝ) : Prop := (f 35 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n45 E) (n35 E) Iff.rfl
def P158 (f : ℕ → ℝ) : Prop := ¬P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_not (r158 E) (n45 E) (b157 E)
def P159 (f : ℕ → ℝ) : Prop := P155 f ∧ P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_and (r159 E) ((gt_zero (n35 E) rfl).trans (says_pos (b155 E))) (b158 E) (n35 E)
def P162 (f : ℕ → ℝ) : Prop := (f 35 < f 161)
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_if (r162 E) (n45 E) (n35 E) Iff.rfl
def P163 (f : ℕ → ℝ) : Prop := ¬P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_not (r163 E) (n45 E) (b162 E)
def P164 (f : ℕ → ℝ) : Prop := P159 f ∧ P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and (r164 E) ((gt_zero (n35 E) rfl).trans (says_pos (b159 E))) (b163 E) (n35 E)
def P166 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 165) ∧ P164 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_and_not (r166 E) Iff.rfl (n35 E) (b164 E)
def P194 (f : ℕ → ℝ) : Prop := (f 35 < f 193)
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_if (r194 E) (n45 E) (n35 E) Iff.rfl
def P196 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 195) ∧ P194 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and_not (r196 E) Iff.rfl (n35 E) (b194 E)
def P197 (f : ℕ → ℝ) : Prop := ¬(f 35 < f 7) ∧ P196 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_and_not (r197 E) Iff.rfl (n35 E) (b196 E)
def P198 (f : ℕ → ℝ) : Prop := P197 f ∧ P166 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_and (r198 E) ((gt_zero (n35 E) rfl).trans (says_pos (b197 E))) (b166 E) (n35 E)
def P215 (f : ℕ → ℝ) : Prop := ¬P198 f
theorem b215 (E : Eqs s u f) : Says (f 215) (P215 f) := says_unless (r215 E) (n35 E) (n45 E) ((gt_zero (n35 E) rfl).trans (says_pos (b198 E)))
noncomputable def p48 (s u : ℕ → ℝ) : ℝ := ((-1/1000:ℝ) - (s 0))
theorem t48 (E : Eqs s u f) : f 48 = (p48 s u) := (sub_of (r48 E) (n47 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 35 < f 48) ↔ ((-1/1000:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (t48 E)))
theorem g1 (E : Eqs s u f) : ¬(f 35 < f 51) ↔ ((s 0) ≤ (1/1000:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r51 E) (l0 E) (n46 E))))
noncomputable def p55 (s u : ℕ → ℝ) : ℝ := ((-1/2:ℝ) - (s 1))
theorem t55 (E : Eqs s u f) : f 55 = (p55 s u) := (sub_of (r55 E) (n54 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 35 < f 55) ↔ ((-1/2:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (t55 E)))
theorem g3 (E : Eqs s u f) : ¬(f 35 < f 58) ↔ ((s 1) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r58 E) (l1 E) (n53 E))))
noncomputable def p62 (s u : ℕ → ℝ) : ℝ := ((1000:ℝ) - (s 2))
theorem t62 (E : Eqs s u f) : f 62 = (p62 s u) := (sub_of (r62 E) (n61 E) (l2 E))
theorem g4 (E : Eqs s u f) : ¬(f 35 < f 62) ↔ ((1000:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (t62 E)))
theorem g5 (E : Eqs s u f) : ¬(f 35 < f 66) ↔ ((s 2) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r66 E) (l2 E) (n65 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 35 < f 69) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff ((neg_of (r69 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 35 < f 72) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r72 E) (l3 E) (n45 E))))
theorem g8 (E : Eqs s u f) : ¬(f 35 < f 76) ↔ ((1/10:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r76 E) (n75 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 35 < f 80) ↔ ((u 0) ≤ (15:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r80 E) (l8 E) (n79 E))))
theorem g10 (E : Eqs s u f) : ¬(f 35 < f 84) ↔ ((1000000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r84 E) (n83 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 35 < f 88) ↔ ((u 1) ≤ (30000000:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r88 E) (l9 E) (n87 E))))
theorem g12 (E : Eqs s u f) : ¬(f 35 < f 92) ↔ ((50000000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r92 E) (n91 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 35 < f 96) ↔ ((u 2) ≤ (1000000000:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r96 E) (l10 E) (n95 E))))
theorem g14 (E : Eqs s u f) : ¬(f 35 < f 100) ↔ ((5:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r100 E) (n99 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 35 < f 104) ↔ ((u 3) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r104 E) (l11 E) (n103 E))))
theorem g16 (E : Eqs s u f) : ¬(f 35 < f 108) ↔ ((2/25:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r108 E) (n107 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 35 < f 112) ↔ ((u 4) ≤ (2/5:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r112 E) (l12 E) (n111 E))))
theorem g18 (E : Eqs s u f) : ¬(f 35 < f 116) ↔ ((1/20:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r116 E) (n115 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 35 < f 120) ↔ ((u 5) ≤ (50:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r120 E) (l13 E) (n119 E))))
theorem g20 (E : Eqs s u f) : ¬(f 35 < f 123) ↔ ((2000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r123 E) (n103 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 35 < f 126) ↔ ((u 6) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r126 E) (l14 E) (n65 E))))
theorem g22 (E : Eqs s u f) : ¬(f 35 < f 130) ↔ ((1/100000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r130 E) (n129 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 35 < f 134) ↔ ((u 7) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r134 E) (l15 E) (n133 E))))
theorem g24 (E : Eqs s u f) : ¬(f 35 < f 139) ↔ ((-6000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r139 E) (n138 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 35 < f 142) ↔ ((u 8) ≤ (6000:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r142 E) (l16 E) (n137 E))))
theorem g26 (E : Eqs s u f) : ¬(f 35 < f 195) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff ((neg_of (r195 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 35 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem g28 (E : Eqs s u f) : ¬(f 35 < f 145) ↔ ((s 2) ≤ (u 6)) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r145 E) (l2 E) (l14 E))))
theorem e2 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : (((x0 - (x1 * x2)) - (x3 * (x4 + (x2 * x5)))) * (((x6 + (x4 * x5)) + (x2 * (x5 * x5)))⁻¹)) = (((x0 - (x2 * x1)) - ((x4 + (x5 * x2)) * x3)) / ((x6 + (x5 * x4)) + ((x5 ^ 2) * x2))) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c0 s u) := ((mul_of (r29 E) (sub_of (r22 E) (sub_of (r18 E) (l16 E) (mul_of (r17 E) (l0 E) (l9 E))) (mul_of (r21 E) (l1 E) (add_of (r20 E) (l11 E) (mul_of (r19 E) (l9 E) (l15 E))))) (rcp_of (r28 E) (add_of (r27 E) (add_of (r24 E) (l8 E) (mul_of (r23 E) (l11 E) (l15 E))) (mul_of (r26 E) (l9 E) (mul_of (r25 E) (l15 E) (l15 E)))))).trans (e2 (u 8) (s 0) (u 1) (s 1) (u 3) (u 7) (u 0)))
noncomputable def p30 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c0 s u))
theorem t30 (E : Eqs s u f) : f 30 = (p30 s u) := (mul_of (r30 E) (l15 E) (t29 E))
theorem t31 (E : Eqs s u f) : f 31 = (c1 s u) := (add_of (r31 E) (l1 E) (t30 E))
noncomputable def p32 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c1 s u))
theorem t32 (E : Eqs s u f) : f 32 = (p32 s u) := (mul_of (r32 E) (l15 E) (t31 E))
theorem g29 (E : Eqs s u f) : ¬(f 35 < f 147) ↔ (((-1/1000:ℝ) - (s 0)) ≤ ((u 7) * (c2 s u))) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r147 E) (t48 E) (t32 E))))
theorem g30 (E : Eqs s u f) : ¬(f 35 < f 152) ↔ (((u 7) * (c2 s u)) ≤ ((1/1000:ℝ) - (s 0))) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r152 E) (t32 E) (sub_of (r151 E) (n46 E) (l0 E)))))
theorem g31 (E : Eqs s u f) : ¬(f 35 < f 156) ↔ (((-1/2:ℝ) - (s 1)) ≤ ((u 7) * (c0 s u))) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r156 E) (t55 E) (t30 E))))
theorem g32 (E : Eqs s u f) : ¬(f 35 < f 161) ↔ (((u 7) * (c0 s u)) ≤ ((1/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r161 E) (t30 E) (sub_of (r160 E) (n53 E) (l1 E)))))
theorem t36 (E : Eqs s u f) : f 36 = (abs (s 0)) := (abs_of (r36 E) (l0 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) - (x2 * x3)) = ((x0 * x1) - (x3 * x2)) := by field_identity
theorem t40 (E : Eqs s u f) : f 40 = (c5 s u) := ((max_of (r40 E) ((sub_of (r39 E) (mul_of (r37 E) (l9 E) (t36 E)) (mul_of (r38 E) (l2 E) (l12 E))).trans (e3 (u 1) (abs (s 0)) (s 2) (u 4))) (n35 E)).trans (max_comm _ _))
theorem t42 (E : Eqs s u f) : f 42 = (abs (s 1)) := (abs_of (r42 E) (l1 E))
theorem t43 (E : Eqs s u f) : f 43 = (c6 s u) := (mul_of (r43 E) (mul_of (r41 E) (neg_of (r34 E) (l13 E)) (t40 E)) (t42 E))
noncomputable def p44 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c6 s u))
theorem t44 (E : Eqs s u f) : f 44 = (p44 s u) := (mul_of (r44 E) (l15 E) (t43 E))
theorem g33 (E : Eqs s u f) : ¬(f 35 < f 165) ↔ (((1000:ℝ) - (s 2)) ≤ ((u 7) * (c6 s u))) := ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff (sub_of (r165 E) (t62 E) (t44 E))))
theorem m36 (E : Eqs s u f) (h : Valid s u) : f 36 ≤ (1/1000:ℝ) := abs_le_of (r36 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m42 (E : Eqs s u f) (h : Valid s u) : f 42 ≤ (1/2:ℝ) := abs_le_of (r42 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (501/1000:ℝ) := add_bound (r167 E) (m36 E h) (m42 E h) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (20000:ℝ) := abs_le_of (r168 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (20000501/1000:ℝ) := add_bound (r169 E) (m167 E h) (m168 E h) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (1:ℝ) := abs_le_of (r170 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (20001501/1000:ℝ) := add_bound (r171 E) (m169 E h) (m170 E h) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (0:ℝ) := abs_le_of (r172 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (20001501/1000:ℝ) := add_bound (r173 E) (m171 E h) (m172 E h) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (15:ℝ) := abs_le_of (r174 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (20016501/1000:ℝ) := add_bound (r175 E) (m173 E h) (m174 E h) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (30000000:ℝ) := abs_le_of (r176 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (30020016501/1000:ℝ) := add_bound (r177 E) (m175 E h) (m176 E h) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (1000000000:ℝ) := abs_le_of (r178 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (1030020016501/1000:ℝ) := add_bound (r179 E) (m177 E h) (m178 E h) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (2000:ℝ) := abs_le_of (r180 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (1030022016501/1000:ℝ) := add_bound (r181 E) (m179 E h) (m180 E h) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (2/5:ℝ) := abs_le_of (r182 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (1030022016901/1000:ℝ) := add_bound (r183 E) (m181 E h) (m182 E h) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (50:ℝ) := abs_le_of (r184 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (1030022066901/1000:ℝ) := add_bound (r185 E) (m183 E h) (m184 E h) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (20000:ℝ) := abs_le_of (r186 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (1030042066901/1000:ℝ) := add_bound (r187 E) (m185 E h) (m186 E h) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (1/100:ℝ) := abs_le_of (r188 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (1030042066911/1000:ℝ) := add_bound (r189 E) (m187 E h) (m188 E h) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (6000:ℝ) := abs_le_of (r190 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2 (by norm_num) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (1030048066911/1000:ℝ) := add_bound (r191 E) (m189 E h) (m190 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P198 f) : Valid s u := by
  have q0 := q.1
  have q1 := q.2
  have q2 := q0.1
  have q3 := q0.2
  have q4 := q3.1
  have q5 := q3.2
  have q6 := q1.1
  have q7 := q1.2
  have q8 := q7.1
  have q9 := q7.2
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
  have q66 := q19.1
  have q67 := q19.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q45) (And.intro ((g3 E).1 q44) (And.intro ((g4 E).1 q47) (And.intro ((g5 E).1 q46) (And.intro ((g6 E).1 q49) ((g7 E).1 q48)))))))) (And.intro (And.intro ((g8 E).1 q51) (And.intro ((g9 E).1 q50) (And.intro ((g10 E).1 q53) (And.intro ((g11 E).1 q52) (And.intro ((g12 E).1 q55) (And.intro ((g13 E).1 q54) (And.intro ((g14 E).1 q57) ((g15 E).1 q56)))))))) (And.intro (And.intro ((g16 E).1 q59) (And.intro ((g17 E).1 q58) (And.intro ((g18 E).1 q61) (And.intro ((g19 E).1 q60) (And.intro ((g20 E).1 q63) (And.intro ((g21 E).1 q62) (And.intro ((g22 E).1 q65) ((g23 E).1 q64)))))))) (And.intro ((g24 E).1 q67) ((g25 E).1 q66))))) (And.intro ((g26 E).1 q4) (And.intro ((g27 E).1 q2) (And.intro ((g28 E).1 q16) (And.intro ((g29 E).1 q15) (And.intro ((g30 E).1 q13) (And.intro ((g31 E).1 q11) (And.intro ((g32 E).1 q9) ((g33 E).1 q6)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P198 f := by
  have v52 : P52 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v59 : P59 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v60 : P60 f := And.intro v52 v59
  have v67 : P67 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v68 : P68 f := And.intro v60 v67
  have v73 : P73 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v74 : P74 f := And.intro v68 v73
  have v81 : P81 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v82 : P82 f := And.intro v74 v81
  have v89 : P89 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v90 : P90 f := And.intro v82 v89
  have v97 : P97 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v98 : P98 f := And.intro v90 v97
  have v105 : P105 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v106 : P106 f := And.intro v98 v105
  have v113 : P113 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v114 : P114 f := And.intro v106 v113
  have v121 : P121 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v122 : P122 f := And.intro v114 v121
  have v127 : P127 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v128 : P128 f := And.intro v122 v127
  have v135 : P135 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v136 : P136 f := And.intro v128 v135
  have v143 : P143 f := And.intro ((g25 E).2 h.1.2.2.2.2) ((g24 E).2 h.1.2.2.2.1)
  have v144 : P144 f := And.intro v136 v143
  have v146 : P146 f := And.intro ((g28 E).2 h.2.2.2.1) v144
  have v150 : P150 f := And.intro v146 ((g29 E).2 h.2.2.2.2.1)
  have v155 : P155 f := And.intro v150 ((g30 E).2 h.2.2.2.2.2.1)
  have v159 : P159 f := And.intro v155 ((g31 E).2 h.2.2.2.2.2.2.1)
  have v164 : P164 f := And.intro v159 ((g32 E).2 h.2.2.2.2.2.2.2.1)
  have v166 : P166 f := And.intro ((g33 E).2 h.2.2.2.2.2.2.2.2) v164
  have v196 : P196 f := And.intro ((g26 E).2 h.2.1) ((gt_zero (n35 E) rfl).2 (fits (r193 E) (n192 E) (m191 E h) (by norm_num)))
  have v197 : P197 f := And.intro ((g27 E).2 h.2.2.1) v196
  have v198 : P198 f := And.intro v197 v166
  exact v198
theorem valid (E : Eqs s u f) : f 35 < f 198 ↔ Valid s u :=
  ((gt_zero (n35 E) rfl).trans (says_pos (b198 E))).trans ⟨back E, forth E⟩
theorem t33 (E : Eqs s u f) : f 33 = (c3 s u) := (add_of (r33 E) (l0 E) (t32 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 199 = (c7 s u) := (pick_yes (r199 E) (valid E) h).trans (t33 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 199 = (s 0) := (pick_no (r199 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 200 = (c8 s u) := (pick_yes (r200 E) (valid E) h).trans (t31 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 200 = (s 1) := (pick_no (r200 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t201 (E : Eqs s u f) : f 201 = (c9 s u) := (add_of (r201 E) (l2 E) (t44 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 202 = (c9 s u) := (pick_yes (r202 E) (valid E) h).trans (t201 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 202 = (s 2) := (pick_no (r202 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 : ℝ) : (x0 - (x1 * (4/5:ℝ))) = (x0 - ((4/5:ℝ) * x1)) := by field_identity
theorem t206 (E : Eqs s u f) : f 206 = (c13 s u) := (unless_of (r206 E) ((not_congr (gt_zero (n35 E) rfl)).trans (le_iff ((sub_of (r205 E) (t201 E) (mul_of (r204 E) (l14 E) (n203 E))).trans (e4 (c9 s u) (u 6))))) (l3 E) (n45 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 207 = (c13 s u) := (pick_yes (r207 E) (valid E) h).trans (t206 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 207 = (s 3) := (pick_no (r207 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t208 (E : Eqs s u f) : f 208 = (abs (c3 s u)) := (abs_of (r208 E) (t33 E))
theorem t209 (E : Eqs s u f) : f 209 = (c4 s u) := (mul_of (r209 E) (l9 E) (t208 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 210 = (c10 s u) := (pick_yes (r210 E) (valid E) h).trans (t209 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 210 = (s 4) := (pick_no (r210 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 211 = (c11 s u) := (pick_yes (r211 E) (valid E) h).trans (t40 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 211 = (s 5) := (pick_no (r211 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e5 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t213 (E : Eqs s u f) : f 213 = (c12 s u) := ((mul_of (r213 E) (l11 E) (mul_of (r212 E) (t31 E) (t31 E))).trans (e5 (u 3) (c1 s u)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 214 = (c12 s u) := (pick_yes (r214 E) (valid E) h).trans (t213 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 214 = (s 6) := (pick_no (r214 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 215 = (0:ℝ) := (pick_yes (r215 E) (valid E) h).trans (n35 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 215 = (1:ℝ) := (pick_no (r215 E) (valid E) h).trans (n45 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 26854830823657993130690659419112971883843597416094206626107725053952 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 20980183105845377037475857077606218938529882286828143274874503168 k = true → prog.defR s u k := closed_sound (C := 20980183105845377037475857077606218938529882286828143274874503168) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r27 (eqs s u)) (add_of (r24 (eqs s u)) (l8 (eqs s u)) (mul_of (r23 (eqs s u)) (l11 (eqs s u)) (l15 (eqs s u)))) (mul_of (r26 (eqs s u)) (l9 (eqs s u)) (mul_of (r25 (eqs s u)) (l15 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.2.1.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1)))))) trivial) trivial
theorem d150 (s u : ℕ → ℝ) : prog.defR s u 150 := (defR_ite (k := 133) (c := .gt) (a := 146) (b := 35) (x := 149) (y := 35) wf (by decide +kernel) (by decide +kernel) (dU s u 146 (by decide +kernel) (by decide +kernel)) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1248841731117714895926000223268765684121600000) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r27 (eqs s u)) (add_of (r24 (eqs s u)) (l8 (eqs s u)) (mul_of (r23 (eqs s u)) (l11 (eqs s u)) (l15 (eqs s u)))) (mul_of (r26 (eqs s u)) (l9 (eqs s u)) (mul_of (r25 (eqs s u)) (l15 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).2.1.2.2)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).2.1.2.2))))))) trivial) trivial 149 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 35 (by decide +kernel) (by decide +kernel))))
theorem d155 (s u : ℕ → ℝ) : prog.defR s u 155 := (defR_ite (k := 138) (c := .gt) (a := 150) (b := 35) (x := 154) (y := 35) wf (by decide +kernel) (by decide +kernel) (d150 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 42817430781178796431748579083484959687548207104) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r27 (eqs s u)) (add_of (r24 (eqs s u)) (l8 (eqs s u)) (mul_of (r23 (eqs s u)) (l11 (eqs s u)) (l15 (eqs s u)))) (mul_of (r26 (eqs s u)) (l9 (eqs s u)) (mul_of (r25 (eqs s u)) (l15 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.2.1.2.2)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.2.1.2.2))))))) trivial) trivial 154 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 35 (by decide +kernel) (by decide +kernel))))
theorem d159 (s u : ℕ → ℝ) : prog.defR s u 159 := (defR_ite (k := 142) (c := .gt) (a := 155) (b := 35) (x := 158) (y := 35) wf (by decide +kernel) (by decide +kernel) (d155 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 639406966332270026714112114313427899515878113280) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r27 (eqs s u)) (add_of (r24 (eqs s u)) (l8 (eqs s u)) (mul_of (r23 (eqs s u)) (l11 (eqs s u)) (l15 (eqs s u)))) (mul_of (r26 (eqs s u)) (l9 (eqs s u)) (mul_of (r25 (eqs s u)) (l15 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.2.1.2.2)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.2.1.2.2))))))) trivial) trivial 158 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 35 (by decide +kernel) (by decide +kernel))))
theorem d164 (s u : ℕ → ℝ) : prog.defR s u 164 := (defR_ite (k := 147) (c := .gt) (a := 159) (b := 35) (x := 163) (y := 35) wf (by decide +kernel) (by decide +kernel) (d159 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 21922524559963543773055272490744254337259122065408) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r27 (eqs s u)) (add_of (r24 (eqs s u)) (l8 (eqs s u)) (mul_of (r23 (eqs s u)) (l11 (eqs s u)) (l15 (eqs s u)))) (mul_of (r26 (eqs s u)) (l9 (eqs s u)) (mul_of (r25 (eqs s u)) (l15 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b159 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b159 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b159 (eqs s u)))).1 t0).1.1.1.2.1.2.2)))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b159 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b159 (eqs s u)))).1 t0).1.1.1.2.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n35 (eqs s u)) rfl).trans (says_pos (b159 (eqs s u)))).1 t0).1.1.1.2.1.2.2))))))) trivial) trivial 163 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 35 (by decide +kernel) (by decide +kernel))))
theorem d166 (s u : ℕ → ℝ) : prog.defR s u 166 := (defR_ite (k := 149) (c := .gt) (a := 165) (b := 35) (x := 35) (y := 164) wf (by decide +kernel) (by decide +kernel) (dU s u 165 (by decide +kernel) (by decide +kernel)) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 35 (by decide +kernel) (by decide +kernel))) (fun t0 => (d164 s u)))
theorem d198 (s u : ℕ → ℝ) : prog.defR s u 198 := (defR_ite (k := 181) (c := .gt) (a := 197) (b := 35) (x := 166) (y := 35) wf (by decide +kernel) (by decide +kernel) (dU s u 197 (by decide +kernel) (by decide +kernel)) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t0 => (d166 s u)) (fun t0 => (dU s u 35 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 33 := dV h 33 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 182) (c := .gt) (a := 198) (b := 35) (x := 33) (y := 0) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 31 := dV h 31 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 183) (c := .gt) (a := 198) (b := 35) (x := 31) (y := 1) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 201 := (dU s u 201 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 185) (c := .gt) (a := 198) (b := 35) (x := 201) (y := 2) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 206 := (dU s u 206 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 190) (c := .gt) (a := 198) (b := 35) (x := 206) (y := 3) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 209 := dV h 209 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 193) (c := .gt) (a := 198) (b := 35) (x := 209) (y := 4) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 40 := (dU s u 40 (by decide +kernel) (by decide +kernel))
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 194) (c := .gt) (a := 198) (b := 35) (x := 40) (y := 5) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 213 := dV h 213 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 197) (c := .gt) (a := 198) (b := 35) (x := 213) (y := 6) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 35 := (dU s u 35 (by decide +kernel) (by decide +kernel))
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 198) (c := .gt) (a := 198) (b := 35) (x := 35) (y := 45) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 35 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 45 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 9 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 9 7 Valid next := judged

#print axioms verdict
