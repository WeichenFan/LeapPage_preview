import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract bistable_snap_latch, SHA-256 f7755d887d5f1f20d858ed0144cae5ab4609a3df6062950c1e6d1487be2357f7. `s j` are the states, `u k` the inputs:
(s 0) u_cell
(s 1) v_cell
(s 2) E_diss
(s 3) latched
(s 4) F_spring
(s 5) F_snap
(s 6) F_cell
(s 7) invalid
(u 0) m_cell
(u 1) k_guide
(u 2) F_hook_pk
(u 3) u_apex
(u 4) c_damp
(u 5) dt
(u 6) F_push
-/

/-- u_mid -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((s 0) + (((1/2:ℝ) * (u 5)) * (s 1)))
/-- xi -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((c0 s u) / (u 3))
/-- F_sp -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 1) * (c0 s u))
/-- F_hk -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((u 2) * (c1 s u)) * ((1:ℝ) - (c1 s u))) * ((2:ℝ) - (c1 s u)))
/-- F_tot -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((c2 s u) + (c3 s u))
/-- dv -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((((u 5) * ((u 0) + (((1/2:ℝ) * (u 5)) * (u 4)))) * (((u 6) - (c4 s u)) - ((u 4) * (s 1)))) / ((((u 0) ^ 2) + (((u 0) * (u 4)) * (u 5))) + (((1/2:ℝ) * ((u 4) ^ 2)) * ((u 5) ^ 2))))
/-- v_next -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c5 s u))
/-- v_avg -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((1/2:ℝ) * ((s 1) + (c6 s u)))
/-- du -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c7 s u))
/-- u_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c8 s u))
/-- dE -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((u 5) * (u 4)) * ((c7 s u) ^ 2))
/-- E_next -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c10 s u))
/-- next.u_cell -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.v_cell -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.E_diss -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.F_spring -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.F_snap -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.F_cell -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.latched -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (sel (((3/2:ℝ) * (u 3)) ≤ (c12 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/50:ℝ)) ∧ ((-2:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (500:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/100:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (10:ℝ)) ∧ ((100:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (50000:ℝ)) ∧ ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (200:ℝ)) ∧ ((1/2000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/125:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (500:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/200:ℝ)) ∧ ((-100:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (200:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((s 0) ≤ ((12/5:ℝ) * (u 3))) ∧ ((0:ℝ) ≤ (c0 s u)) ∧ ((c0 s u) ≤ ((12/5:ℝ) * (u 3))) ∧ ((c8 s u) ≤ (((12/5:ℝ) * (u 3)) - (s 0))) ∧ ((((4:ℝ) * ((u 5) ^ 2)) * ((u 1) + (((5:ℝ) * (u 2)) / (u 3)))) ≤ (u 0)) ∧ (((0:ℝ) - (s 0)) ≤ (c8 s u))
def Requires1 (s u : ℕ → ℝ) : Prop := ((c8 s u) ≤ ((1/50:ℝ) - (s 0))) ∧ (((-2:ℝ) - (s 1)) ≤ (c5 s u)) ∧ ((c5 s u) ≤ ((2:ℝ) - (s 1))) ∧ ((c10 s u) ≤ ((500:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c12 s u), (c13 s u), (c14 s u), (c18 s u), (c15 s u), (c16 s u), (c17 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 7, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 13 15,
    .bin .mul 12 16,
    .bin .add 8 17,
    .bin .mul 13 18,
    .bin .mul 1 16,
    .bin .add 0 20,
    .bin .mul 9 21,
    .una .rcp 11,
    .bin .mul 21 23,
    .bin .mul 10 24,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 26 24,
    .bin .mul 25 27,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 29 24,
    .bin .mul 28 30,
    .bin .add 22 31,
    .bin .sub 14 32,
    .bin .mul 1 12,
    .bin .sub 33 34,
    .bin .mul 19 35,
    .bin .mul 8 8,
    .bin .mul 8 12,
    .bin .mul 13 38,
    .bin .add 37 39,
    .bin .mul 12 12,
    .bin .mul 15 41,
    .bin .mul 13 13,
    .bin .mul 42 43,
    .bin .add 40 44,
    .una .rcp 45,
    .bin .mul 36 46,
    .bin .add 1 47,
    .bin .add 1 48,
    .bin .mul 15 49,
    .bin .mul 13 50,
    .bin .add 0 51,
    .bin .mul 12 13,
    .bin .mul 50 50,
    .bin .mul 53 54,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 57 56 26 56,
    .bin .sub 26 58,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 0 60,
    .ite .gt 61 56 56 59,
    .lit 0xc000000000000000 (-2) 1,
    .bin .sub 63 1,
    .ite .gt 64 56 26 56,
    .bin .sub 26 65,
    .bin .sub 1 29,
    .ite .gt 67 56 56 66,
    .ite .gt 62 56 68 56,
    .una .neg 2,
    .ite .gt 70 56 26 56,
    .bin .sub 26 71,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 2 73,
    .ite .gt 74 56 56 72,
    .ite .gt 69 56 75 56,
    .una .neg 3,
    .ite .gt 77 56 26 56,
    .bin .sub 26 78,
    .bin .sub 3 26,
    .ite .gt 80 56 56 79,
    .ite .gt 76 56 81 56,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 83 8,
    .ite .gt 84 56 26 56,
    .bin .sub 26 85,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 87,
    .ite .gt 88 56 56 86,
    .ite .gt 82 56 89 56,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 91 9,
    .ite .gt 92 56 26 56,
    .bin .sub 26 93,
    .lit 0x40e86a0000000000 (50000) 1,
    .bin .sub 9 95,
    .ite .gt 96 56 56 94,
    .ite .gt 90 56 97 56,
    .una .neg 10,
    .ite .gt 99 56 26 56,
    .bin .sub 26 100,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 10 102,
    .ite .gt 103 56 56 101,
    .ite .gt 98 56 104 56,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 106 11,
    .ite .gt 107 56 26 56,
    .bin .sub 26 108,
    .lit 0x3f80624dd2f1a9fc (1) 125,
    .bin .sub 11 110,
    .ite .gt 111 56 56 109,
    .ite .gt 105 56 112 56,
    .bin .sub 15 12,
    .ite .gt 114 56 26 56,
    .bin .sub 26 115,
    .bin .sub 12 73,
    .ite .gt 117 56 56 116,
    .ite .gt 113 56 118 56,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 120 13,
    .ite .gt 121 56 26 56,
    .bin .sub 26 122,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 13 124,
    .ite .gt 125 56 56 123,
    .ite .gt 119 56 126 56,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 128 14,
    .ite .gt 129 56 26 56,
    .bin .sub 26 130,
    .bin .sub 14 102,
    .ite .gt 132 56 56 131,
    .ite .gt 127 56 133 56,
    .lit 0x4003333333333333 (12) 5,
    .bin .mul 11 135,
    .bin .sub 0 136,
    .ite .gt 137 56 26 56,
    .bin .sub 26 138,
    .una .neg 21,
    .ite .gt 140 56 56 139,
    .bin .sub 21 136,
    .ite .gt 142 56 56 141,
    .bin .sub 136 0,
    .bin .sub 51 144,
    .ite .gt 145 56 26 56,
    .bin .sub 26 146,
    .ite .gt 143 56 147 56,
    .ite .gt 134 56 148 56,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 43 150,
    .lit 0x4014000000000000 (5) 1,
    .bin .mul 10 152,
    .bin .mul 23 153,
    .bin .add 9 154,
    .bin .mul 151 155,
    .bin .sub 156 8,
    .ite .gt 157 56 26 56,
    .bin .sub 26 158,
    .ite .gt 149 56 159 56,
    .bin .sub 57 51,
    .bin .sub 60 0,
    .bin .sub 51 162,
    .ite .gt 163 56 26 56,
    .bin .sub 26 164,
    .ite .gt 161 56 56 165,
    .ite .gt 160 56 166 56,
    .bin .sub 64 47,
    .bin .sub 29 1,
    .bin .sub 47 169,
    .ite .gt 170 56 26 56,
    .bin .sub 26 171,
    .ite .gt 168 56 56 172,
    .ite .gt 167 56 173 56,
    .bin .sub 73 2,
    .bin .sub 55 175,
    .ite .gt 176 56 26 56,
    .bin .sub 26 177,
    .ite .gt 174 56 178 56,
    .una .abs 0,
    .una .abs 1,
    .bin .add 180 181,
    .una .abs 2,
    .bin .add 182 183,
    .una .abs 3,
    .bin .add 184 185,
    .una .abs 7,
    .bin .add 186 187,
    .una .abs 8,
    .bin .add 188 189,
    .una .abs 9,
    .bin .add 190 191,
    .una .abs 10,
    .bin .add 192 193,
    .una .abs 11,
    .bin .add 194 195,
    .una .abs 12,
    .bin .add 196 197,
    .una .abs 13,
    .bin .add 198 199,
    .una .abs 14,
    .bin .add 200 201,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 203 202,
    .ite .gt 204 56 26 56,
    .una .neg 7,
    .ite .gt 206 56 56 205,
    .ite .gt 7 56 56 207,
    .ite .gt 208 56 179 56,
    .ite .gt 209 56 52 0,
    .ite .gt 209 56 48 1,
    .bin .add 2 55,
    .ite .gt 209 56 212 2,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .mul 11 214,
    .bin .sub 215 52,
    .ite .gt 216 56 3 26,
    .ite .gt 209 56 217 3,
    .ite .gt 209 56 22 4,
    .ite .gt 209 56 31 5,
    .ite .gt 209 56 32 6,
    .ite .gt 209 56 56 26,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952,
    .lit 0x3f80624dd2f1a9fc (1152921504606847) 144115188075855872,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976],
  [210, 211, 213, 218, 219, 220, 221, 222], [⟨.ge, 0, 56⟩, ⟨.le, 0, 223⟩, ⟨.ge, 1, 63⟩, ⟨.le, 1, 29⟩, ⟨.ge, 2, 56⟩, ⟨.le, 2, 73⟩, ⟨.ge, 3, 56⟩, ⟨.le, 3, 26⟩, ⟨.ge, 7, 56⟩, ⟨.le, 7, 56⟩, ⟨.ge, 8, 224⟩, ⟨.le, 8, 87⟩, ⟨.ge, 9, 91⟩, ⟨.le, 9, 95⟩, ⟨.ge, 10, 56⟩, ⟨.le, 10, 102⟩, ⟨.ge, 11, 225⟩, ⟨.le, 11, 226⟩, ⟨.ge, 12, 15⟩, ⟨.le, 12, 73⟩, ⟨.ge, 13, 227⟩, ⟨.le, 13, 228⟩, ⟨.ge, 14, 128⟩, ⟨.le, 14, 102⟩]⟩

def B0 : List Node := [.lit 0x3fe0000000000000 (1) 2, .bin .mul 13 15, .bin .mul 12 16, .bin .add 8 17, .bin .mul 13 18, .bin .mul 1 16, .bin .add 0 20, .bin .mul 9 21, .una .rcp 11, .bin .mul 21 23, .bin .mul 10 24, .lit 0x3ff0000000000000 (1) 1, .bin .sub 26 24, .bin .mul 25 27, .lit 0x4000000000000000 (2) 1, .bin .sub 29 24, .bin .mul 28 30, .bin .add 22 31, .bin .sub 14 32, .bin .mul 1 12, .bin .sub 33 34, .bin .mul 19 35, .bin .mul 8 8, .bin .mul 8 12, .bin .mul 13 38]
def B1 : List Node := [.bin .add 37 39, .bin .mul 12 12, .bin .mul 15 41, .bin .mul 13 13, .bin .mul 42 43, .bin .add 40 44, .una .rcp 45, .bin .mul 36 46, .bin .add 1 47, .bin .add 1 48, .bin .mul 15 49, .bin .mul 13 50, .bin .add 0 51, .bin .mul 12 13, .bin .mul 50 50, .bin .mul 53 54, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 57 56 26 56, .bin .sub 26 58, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 0 60, .ite .gt 61 56 56 59, .lit 0xc000000000000000 (-2) 1, .bin .sub 63 1]
def B2 : List Node := [.ite .gt 64 56 26 56, .bin .sub 26 65, .bin .sub 1 29, .ite .gt 67 56 56 66, .ite .gt 62 56 68 56, .una .neg 2, .ite .gt 70 56 26 56, .bin .sub 26 71, .lit 0x407f400000000000 (500) 1, .bin .sub 2 73, .ite .gt 74 56 56 72, .ite .gt 69 56 75 56, .una .neg 3, .ite .gt 77 56 26 56, .bin .sub 26 78, .bin .sub 3 26, .ite .gt 80 56 56 79, .ite .gt 76 56 81 56, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 83 8, .ite .gt 84 56 26 56, .bin .sub 26 85, .lit 0x4024000000000000 (10) 1, .bin .sub 8 87, .ite .gt 88 56 56 86]
def B3 : List Node := [.ite .gt 82 56 89 56, .lit 0x4059000000000000 (100) 1, .bin .sub 91 9, .ite .gt 92 56 26 56, .bin .sub 26 93, .lit 0x40e86a0000000000 (50000) 1, .bin .sub 9 95, .ite .gt 96 56 56 94, .ite .gt 90 56 97 56, .una .neg 10, .ite .gt 99 56 26 56, .bin .sub 26 100, .lit 0x4069000000000000 (200) 1, .bin .sub 10 102, .ite .gt 103 56 56 101, .ite .gt 98 56 104 56, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 106 11, .ite .gt 107 56 26 56, .bin .sub 26 108, .lit 0x3f80624dd2f1a9fc (1) 125, .bin .sub 11 110, .ite .gt 111 56 56 109, .ite .gt 105 56 112 56, .bin .sub 15 12]
def B4 : List Node := [.ite .gt 114 56 26 56, .bin .sub 26 115, .bin .sub 12 73, .ite .gt 117 56 56 116, .ite .gt 113 56 118 56, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 120 13, .ite .gt 121 56 26 56, .bin .sub 26 122, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 13 124, .ite .gt 125 56 56 123, .ite .gt 119 56 126 56, .lit 0xc059000000000000 (-100) 1, .bin .sub 128 14, .ite .gt 129 56 26 56, .bin .sub 26 130, .bin .sub 14 102, .ite .gt 132 56 56 131, .ite .gt 127 56 133 56, .lit 0x4003333333333333 (12) 5, .bin .mul 11 135, .bin .sub 0 136, .ite .gt 137 56 26 56, .bin .sub 26 138]
def B5 : List Node := [.una .neg 21, .ite .gt 140 56 56 139, .bin .sub 21 136, .ite .gt 142 56 56 141, .bin .sub 136 0, .bin .sub 51 144, .ite .gt 145 56 26 56, .bin .sub 26 146, .ite .gt 143 56 147 56, .ite .gt 134 56 148 56, .lit 0x4010000000000000 (4) 1, .bin .mul 43 150, .lit 0x4014000000000000 (5) 1, .bin .mul 10 152, .bin .mul 23 153, .bin .add 9 154, .bin .mul 151 155, .bin .sub 156 8, .ite .gt 157 56 26 56, .bin .sub 26 158, .ite .gt 149 56 159 56, .bin .sub 57 51, .bin .sub 60 0, .bin .sub 51 162, .ite .gt 163 56 26 56]
def B6 : List Node := [.bin .sub 26 164, .ite .gt 161 56 56 165, .ite .gt 160 56 166 56, .bin .sub 64 47, .bin .sub 29 1, .bin .sub 47 169, .ite .gt 170 56 26 56, .bin .sub 26 171, .ite .gt 168 56 56 172, .ite .gt 167 56 173 56, .bin .sub 73 2, .bin .sub 55 175, .ite .gt 176 56 26 56, .bin .sub 26 177, .ite .gt 174 56 178 56, .una .abs 0, .una .abs 1, .bin .add 180 181, .una .abs 2, .bin .add 182 183, .una .abs 3, .bin .add 184 185, .una .abs 7, .bin .add 186 187, .una .abs 8]
def B7 : List Node := [.bin .add 188 189, .una .abs 9, .bin .add 190 191, .una .abs 10, .bin .add 192 193, .una .abs 11, .bin .add 194 195, .una .abs 12, .bin .add 196 197, .una .abs 13, .bin .add 198 199, .una .abs 14, .bin .add 200 201, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 203 202, .ite .gt 204 56 26 56, .una .neg 7, .ite .gt 206 56 56 205, .ite .gt 7 56 56 207, .ite .gt 208 56 179 56, .ite .gt 209 56 52 0, .ite .gt 209 56 48 1, .bin .add 2 55, .ite .gt 209 56 212 2, .lit 0x3ff8000000000000 (3) 2]
def B8 : List Node := [.bin .mul 11 214, .bin .sub 215 52, .ite .gt 216 56 3 26, .ite .gt 209 56 217 3, .ite .gt 209 56 22 4, .ite .gt 209 56 31 5, .ite .gt 209 56 32 6, .ite .gt 209 56 56 26, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f40624dd2f1a9fc (1152921504606847) 2305843009213693952, .lit 0x3f80624dd2f1a9fc (1152921504606847) 144115188075855872, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976]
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
  input : ∀ k < 7, f (8 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 16 = f 13 * f 15 ∧ f 17 = f 12 * f 16 ∧ f 18 = f 8 + f 17 ∧ f 19 = f 13 * f 18 ∧ f 20 = f 1 * f 16 ∧ f 21 = f 0 + f 20 ∧ f 22 = f 9 * f 21 ∧ f 23 = (f 11)⁻¹ ∧ f 24 = f 21 * f 23 ∧ f 25 = f 10 * f 24 ∧ f 26 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 26 - f 24 ∧ f 28 = f 25 * f 27 ∧ f 29 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 30 = f 29 - f 24 ∧ f 31 = f 28 * f 30 ∧ f 32 = f 22 + f 31 ∧ f 33 = f 14 - f 32 ∧ f 34 = f 1 * f 12 ∧ f 35 = f 33 - f 34 ∧ f 36 = f 19 * f 35 ∧ f 37 = f 8 * f 8 ∧ f 38 = f 8 * f 12 ∧ f 39 = f 13 * f 38 ∧ True := (k0 E).1
theorem r15 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 13 * f 15 := (S0 E).2.1
theorem r17 (E : Eqs s u f) : f 17 = f 12 * f 16 := (S0 E).2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 8 + f 17 := (S0 E).2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 13 * f 18 := (S0 E).2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 1 * f 16 := (S0 E).2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 0 + f 20 := (S0 E).2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 9 * f 21 := (S0 E).2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (f 11)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 21 * f 23 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 10 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 25 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 29 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 28 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 22 + f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 14 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 1 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 33 - f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 19 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 8 * f 8 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 8 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 13 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 40 = f 37 + f 39 ∧ f 41 = f 12 * f 12 ∧ f 42 = f 15 * f 41 ∧ f 43 = f 13 * f 13 ∧ f 44 = f 42 * f 43 ∧ f 45 = f 40 + f 44 ∧ f 46 = (f 45)⁻¹ ∧ f 47 = f 36 * f 46 ∧ f 48 = f 1 + f 47 ∧ f 49 = f 1 + f 48 ∧ f 50 = f 15 * f 49 ∧ f 51 = f 13 * f 50 ∧ f 52 = f 0 + f 51 ∧ f 53 = f 12 * f 13 ∧ f 54 = f 50 * f 50 ∧ f 55 = f 53 * f 54 ∧ f 56 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 57 = -f 0 ∧ f 58 = sel (f 56 < f 57) (f 26) (f 56) ∧ f 59 = f 26 - f 58 ∧ f 60 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 61 = f 0 - f 60 ∧ f 62 = sel (f 56 < f 61) (f 56) (f 59) ∧ f 63 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 64 = f 63 - f 1 ∧ True := (k1 E).1
theorem r40 (E : Eqs s u f) : f 40 = f 37 + f 39 := (S1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 12 * f 12 := (S1 E).2.1
theorem r42 (E : Eqs s u f) : f 42 = f 15 * f 41 := (S1 E).2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 13 * f 13 := (S1 E).2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 42 * f 43 := (S1 E).2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 40 + f 44 := (S1 E).2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = (f 45)⁻¹ := (S1 E).2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 36 * f 46 := (S1 E).2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 1 + f 47 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 1 + f 48 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 15 * f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 13 * f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 0 + f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 12 * f 13 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 50 * f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 53 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 56 < f 57) (f 26) (f 56) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 26 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 0 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 56 < f 61) (f 56) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 63 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 65 = sel (f 56 < f 64) (f 26) (f 56) ∧ f 66 = f 26 - f 65 ∧ f 67 = f 1 - f 29 ∧ f 68 = sel (f 56 < f 67) (f 56) (f 66) ∧ f 69 = sel (f 56 < f 62) (f 68) (f 56) ∧ f 70 = -f 2 ∧ f 71 = sel (f 56 < f 70) (f 26) (f 56) ∧ f 72 = f 26 - f 71 ∧ f 73 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 74 = f 2 - f 73 ∧ f 75 = sel (f 56 < f 74) (f 56) (f 72) ∧ f 76 = sel (f 56 < f 69) (f 75) (f 56) ∧ f 77 = -f 3 ∧ f 78 = sel (f 56 < f 77) (f 26) (f 56) ∧ f 79 = f 26 - f 78 ∧ f 80 = f 3 - f 26 ∧ f 81 = sel (f 56 < f 80) (f 56) (f 79) ∧ f 82 = sel (f 56 < f 76) (f 81) (f 56) ∧ f 83 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 84 = f 83 - f 8 ∧ f 85 = sel (f 56 < f 84) (f 26) (f 56) ∧ f 86 = f 26 - f 85 ∧ f 87 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 88 = f 8 - f 87 ∧ f 89 = sel (f 56 < f 88) (f 56) (f 86) ∧ True := (k2 E).1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 56 < f 64) (f 26) (f 56) := (S2 E).1
theorem r66 (E : Eqs s u f) : f 66 = f 26 - f 65 := (S2 E).2.1
theorem r67 (E : Eqs s u f) : f 67 = f 1 - f 29 := (S2 E).2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 56 < f 67) (f 56) (f 66) := (S2 E).2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 56 < f 62) (f 68) (f 56) := (S2 E).2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = -f 2 := (S2 E).2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 56 < f 70) (f 26) (f 56) := (S2 E).2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 26 - f 71 := (S2 E).2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 2 - f 73 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 56 < f 74) (f 56) (f 72) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 56 < f 69) (f 75) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 56 < f 77) (f 26) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 26 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 3 - f 26 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 56 < f 80) (f 56) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 56 < f 76) (f 81) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 83 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 56 < f 84) (f 26) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 26 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 8 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 56 < f 88) (f 56) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 90 = sel (f 56 < f 82) (f 89) (f 56) ∧ f 91 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 91 - f 9 ∧ f 93 = sel (f 56 < f 92) (f 26) (f 56) ∧ f 94 = f 26 - f 93 ∧ f 95 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 96 = f 9 - f 95 ∧ f 97 = sel (f 56 < f 96) (f 56) (f 94) ∧ f 98 = sel (f 56 < f 90) (f 97) (f 56) ∧ f 99 = -f 10 ∧ f 100 = sel (f 56 < f 99) (f 26) (f 56) ∧ f 101 = f 26 - f 100 ∧ f 102 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 103 = f 10 - f 102 ∧ f 104 = sel (f 56 < f 103) (f 56) (f 101) ∧ f 105 = sel (f 56 < f 98) (f 104) (f 56) ∧ f 106 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 107 = f 106 - f 11 ∧ f 108 = sel (f 56 < f 107) (f 26) (f 56) ∧ f 109 = f 26 - f 108 ∧ f 110 = (((1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) ∧ f 111 = f 11 - f 110 ∧ f 112 = sel (f 56 < f 111) (f 56) (f 109) ∧ f 113 = sel (f 56 < f 105) (f 112) (f 56) ∧ f 114 = f 15 - f 12 ∧ True := (k3 E).1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 56 < f 82) (f 89) (f 56) := (S3 E).1
theorem r91 (E : Eqs s u f) : f 91 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r92 (E : Eqs s u f) : f 92 = f 91 - f 9 := (S3 E).2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 56 < f 92) (f 26) (f 56) := (S3 E).2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 26 - f 93 := (S3 E).2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = (((50000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 9 - f 95 := (S3 E).2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 56 < f 96) (f 56) (f 94) := (S3 E).2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 56 < f 90) (f 97) (f 56) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = -f 10 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 56 < f 99) (f 26) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 26 - f 100 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 10 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 56 < f 103) (f 56) (f 101) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 56 < f 98) (f 104) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 106 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 56 < f 107) (f 26) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 26 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((1) : ℤ) : ℝ) / ((125 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 11 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 56 < f 111) (f 56) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 56 < f 105) (f 112) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 15 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 115 = sel (f 56 < f 114) (f 26) (f 56) ∧ f 116 = f 26 - f 115 ∧ f 117 = f 12 - f 73 ∧ f 118 = sel (f 56 < f 117) (f 56) (f 116) ∧ f 119 = sel (f 56 < f 113) (f 118) (f 56) ∧ f 120 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 121 = f 120 - f 13 ∧ f 122 = sel (f 56 < f 121) (f 26) (f 56) ∧ f 123 = f 26 - f 122 ∧ f 124 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 125 = f 13 - f 124 ∧ f 126 = sel (f 56 < f 125) (f 56) (f 123) ∧ f 127 = sel (f 56 < f 119) (f 126) (f 56) ∧ f 128 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 129 = f 128 - f 14 ∧ f 130 = sel (f 56 < f 129) (f 26) (f 56) ∧ f 131 = f 26 - f 130 ∧ f 132 = f 14 - f 102 ∧ f 133 = sel (f 56 < f 132) (f 56) (f 131) ∧ f 134 = sel (f 56 < f 127) (f 133) (f 56) ∧ f 135 = (((12) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 136 = f 11 * f 135 ∧ f 137 = f 0 - f 136 ∧ f 138 = sel (f 56 < f 137) (f 26) (f 56) ∧ f 139 = f 26 - f 138 ∧ True := (k4 E).1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 56 < f 114) (f 26) (f 56) := (S4 E).1
theorem r116 (E : Eqs s u f) : f 116 = f 26 - f 115 := (S4 E).2.1
theorem r117 (E : Eqs s u f) : f 117 = f 12 - f 73 := (S4 E).2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 56 < f 117) (f 56) (f 116) := (S4 E).2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 56 < f 113) (f 118) (f 56) := (S4 E).2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 120 - f 13 := (S4 E).2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 56 < f 121) (f 26) (f 56) := (S4 E).2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 26 - f 122 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 13 - f 124 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 56 < f 125) (f 56) (f 123) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 56 < f 119) (f 126) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 128 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 56 < f 129) (f 26) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 26 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 14 - f 102 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 56 < f 132) (f 56) (f 131) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 56 < f 127) (f 133) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = (((12) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 11 * f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 0 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 56 < f 137) (f 26) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 26 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 140 = -f 21 ∧ f 141 = sel (f 56 < f 140) (f 56) (f 139) ∧ f 142 = f 21 - f 136 ∧ f 143 = sel (f 56 < f 142) (f 56) (f 141) ∧ f 144 = f 136 - f 0 ∧ f 145 = f 51 - f 144 ∧ f 146 = sel (f 56 < f 145) (f 26) (f 56) ∧ f 147 = f 26 - f 146 ∧ f 148 = sel (f 56 < f 143) (f 147) (f 56) ∧ f 149 = sel (f 56 < f 134) (f 148) (f 56) ∧ f 150 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 151 = f 43 * f 150 ∧ f 152 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 153 = f 10 * f 152 ∧ f 154 = f 23 * f 153 ∧ f 155 = f 9 + f 154 ∧ f 156 = f 151 * f 155 ∧ f 157 = f 156 - f 8 ∧ f 158 = sel (f 56 < f 157) (f 26) (f 56) ∧ f 159 = f 26 - f 158 ∧ f 160 = sel (f 56 < f 149) (f 159) (f 56) ∧ f 161 = f 57 - f 51 ∧ f 162 = f 60 - f 0 ∧ f 163 = f 51 - f 162 ∧ f 164 = sel (f 56 < f 163) (f 26) (f 56) ∧ True := (k5 E).1
theorem r140 (E : Eqs s u f) : f 140 = -f 21 := (S5 E).1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 56 < f 140) (f 56) (f 139) := (S5 E).2.1
theorem r142 (E : Eqs s u f) : f 142 = f 21 - f 136 := (S5 E).2.2.1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 56 < f 142) (f 56) (f 141) := (S5 E).2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 136 - f 0 := (S5 E).2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 51 - f 144 := (S5 E).2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 56 < f 145) (f 26) (f 56) := (S5 E).2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 26 - f 146 := (S5 E).2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 56 < f 143) (f 147) (f 56) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 56 < f 134) (f 148) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 43 * f 150 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 10 * f 152 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 23 * f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 9 + f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 151 * f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 156 - f 8 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 56 < f 157) (f 26) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 26 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 56 < f 149) (f 159) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 57 - f 51 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 60 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 51 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 56 < f 163) (f 26) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 165 = f 26 - f 164 ∧ f 166 = sel (f 56 < f 161) (f 56) (f 165) ∧ f 167 = sel (f 56 < f 160) (f 166) (f 56) ∧ f 168 = f 64 - f 47 ∧ f 169 = f 29 - f 1 ∧ f 170 = f 47 - f 169 ∧ f 171 = sel (f 56 < f 170) (f 26) (f 56) ∧ f 172 = f 26 - f 171 ∧ f 173 = sel (f 56 < f 168) (f 56) (f 172) ∧ f 174 = sel (f 56 < f 167) (f 173) (f 56) ∧ f 175 = f 73 - f 2 ∧ f 176 = f 55 - f 175 ∧ f 177 = sel (f 56 < f 176) (f 26) (f 56) ∧ f 178 = f 26 - f 177 ∧ f 179 = sel (f 56 < f 174) (f 178) (f 56) ∧ f 180 = |f 0| ∧ f 181 = |f 1| ∧ f 182 = f 180 + f 181 ∧ f 183 = |f 2| ∧ f 184 = f 182 + f 183 ∧ f 185 = |f 3| ∧ f 186 = f 184 + f 185 ∧ f 187 = |f 7| ∧ f 188 = f 186 + f 187 ∧ f 189 = |f 8| ∧ True := (k6 E).1
theorem r165 (E : Eqs s u f) : f 165 = f 26 - f 164 := (S6 E).1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 56 < f 161) (f 56) (f 165) := (S6 E).2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 56 < f 160) (f 166) (f 56) := (S6 E).2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 64 - f 47 := (S6 E).2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 29 - f 1 := (S6 E).2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 47 - f 169 := (S6 E).2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 56 < f 170) (f 26) (f 56) := (S6 E).2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 26 - f 171 := (S6 E).2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 56 < f 168) (f 56) (f 172) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = sel (f 56 < f 167) (f 173) (f 56) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 73 - f 2 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 55 - f 175 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 56 < f 176) (f 26) (f 56) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 26 - f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 56 < f 174) (f 178) (f 56) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = |f 0| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 1| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = |f 2| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 182 + f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = |f 3| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 184 + f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 186 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 190 = f 188 + f 189 ∧ f 191 = |f 9| ∧ f 192 = f 190 + f 191 ∧ f 193 = |f 10| ∧ f 194 = f 192 + f 193 ∧ f 195 = |f 11| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 12| ∧ f 198 = f 196 + f 197 ∧ f 199 = |f 13| ∧ f 200 = f 198 + f 199 ∧ f 201 = |f 14| ∧ f 202 = f 200 + f 201 ∧ f 203 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 204 = f 203 - f 202 ∧ f 205 = sel (f 56 < f 204) (f 26) (f 56) ∧ f 206 = -f 7 ∧ f 207 = sel (f 56 < f 206) (f 56) (f 205) ∧ f 208 = sel (f 56 < f 7) (f 56) (f 207) ∧ f 209 = sel (f 56 < f 208) (f 179) (f 56) ∧ f 210 = sel (f 56 < f 209) (f 52) (f 0) ∧ f 211 = sel (f 56 < f 209) (f 48) (f 1) ∧ f 212 = f 2 + f 55 ∧ f 213 = sel (f 56 < f 209) (f 212) (f 2) ∧ f 214 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ True := (k7 E).1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S7 E).1
theorem r191 (E : Eqs s u f) : f 191 = |f 9| := (S7 E).2.1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S7 E).2.2.1
theorem r193 (E : Eqs s u f) : f 193 = |f 10| := (S7 E).2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 11| := (S7 E).2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 12| := (S7 E).2.2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 13| := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 14| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 203 - f 202 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 56 < f 204) (f 26) (f 56) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = -f 7 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 56 < f 206) (f 56) (f 205) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 56 < f 7) (f 56) (f 207) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 56 < f 208) (f 179) (f 56) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = sel (f 56 < f 209) (f 52) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 56 < f 209) (f 48) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 2 + f 55 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = sel (f 56 < f 209) (f 212) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 215 = f 11 * f 214 ∧ f 216 = f 215 - f 52 ∧ f 217 = sel (f 56 < f 216) (f 3) (f 26) ∧ f 218 = sel (f 56 < f 209) (f 217) (f 3) ∧ f 219 = sel (f 56 < f 209) (f 22) (f 4) ∧ f 220 = sel (f 56 < f 209) (f 31) (f 5) ∧ f 221 = sel (f 56 < f 209) (f 32) (f 6) ∧ f 222 = sel (f 56 < f 209) (f 56) (f 26) ∧ f 223 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 224 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 225 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) ∧ f 226 = (((1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ f 227 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 228 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ True := a8 E
theorem r215 (E : Eqs s u f) : f 215 = f 11 * f 214 := (S8 E).1
theorem r216 (E : Eqs s u f) : f 216 = f 215 - f 52 := (S8 E).2.1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 56 < f 216) (f 3) (f 26) := (S8 E).2.2.1
theorem r218 (E : Eqs s u f) : f 218 = sel (f 56 < f 209) (f 217) (f 3) := (S8 E).2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = sel (f 56 < f 209) (f 22) (f 4) := (S8 E).2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = sel (f 56 < f 209) (f 31) (f 5) := (S8 E).2.2.2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = sel (f 56 < f 209) (f 32) (f 6) := (S8 E).2.2.2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = sel (f 56 < f 209) (f 56) (f 26) := (S8 E).2.2.2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = (((1152921504606847) : ℤ) : ℝ) / ((2305843009213693952 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = (((1152921504606847) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n15 (E : Eqs s u f) : f 15 = (1/2:ℝ) := lit_of (r15 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (1:ℝ) := lit_of (r26 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (2:ℝ) := lit_of (r29 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (0:ℝ) := lit_of (r56 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (1/50:ℝ) := lit_of (r60 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (-2:ℝ) := lit_of (r63 E) (by norm_num)
theorem n73 (E : Eqs s u f) : f 73 = (500:ℝ) := lit_of (r73 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (1/100:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (10:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (100:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (50000:ℝ) := lit_of (r95 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (200:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (1/2000:ℝ) := lit_of (r106 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (1/125:ℝ) := lit_of (r110 E) (by norm_num)
theorem n120 (E : Eqs s u f) : f 120 = (1/100000:ℝ) := lit_of (r120 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (1/200:ℝ) := lit_of (r124 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (-100:ℝ) := lit_of (r128 E) (by norm_num)
theorem n135 (E : Eqs s u f) : f 135 = (12/5:ℝ) := lit_of (r135 E) (by norm_num)
theorem n150 (E : Eqs s u f) : f 150 = (4:ℝ) := lit_of (r150 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (5:ℝ) := lit_of (r152 E) (by norm_num)
theorem n203 (E : Eqs s u f) : f 203 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r203 E) (by norm_num)
theorem n214 (E : Eqs s u f) : f 214 = (3/2:ℝ) := lit_of (r214 E) (by norm_num)
theorem n223 (E : Eqs s u f) : f 223 = (5764607523034235/288230376151711744:ℝ) := lit_of (r223 E) (by norm_num)
theorem n224 (E : Eqs s u f) : f 224 = (5764607523034235/576460752303423488:ℝ) := lit_of (r224 E) (by norm_num)
theorem n225 (E : Eqs s u f) : f 225 = (1152921504606847/2305843009213693952:ℝ) := lit_of (r225 E) (by norm_num)
theorem n226 (E : Eqs s u f) : f 226 = (1152921504606847/144115188075855872:ℝ) := lit_of (r226 E) (by norm_num)
theorem n227 (E : Eqs s u f) : f 227 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r227 E) (by norm_num)
theorem n228 (E : Eqs s u f) : f 228 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r228 E) (by norm_num)
def P58 (f : ℕ → ℝ) : Prop := (f 56 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n26 E) (n56 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n26 E) (b58 E)
def P62 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 61) ∧ P59 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and_not (r62 E) Iff.rfl (n56 E) (b59 E)
def P65 (f : ℕ → ℝ) : Prop := (f 56 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n26 E) (n56 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n26 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 67) ∧ P66 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and_not (r68 E) Iff.rfl (n56 E) (b66 E)
def P69 (f : ℕ → ℝ) : Prop := P62 f ∧ P68 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and (r69 E) ((gt_zero (n56 E) rfl).trans (says_pos (b62 E))) (b68 E) (n56 E)
def P71 (f : ℕ → ℝ) : Prop := (f 56 < f 70)
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_if (r71 E) (n26 E) (n56 E) Iff.rfl
def P72 (f : ℕ → ℝ) : Prop := ¬P71 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_not (r72 E) (n26 E) (b71 E)
def P75 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 74) ∧ P72 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n56 E) (b72 E)
def P76 (f : ℕ → ℝ) : Prop := P69 f ∧ P75 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and (r76 E) ((gt_zero (n56 E) rfl).trans (says_pos (b69 E))) (b75 E) (n56 E)
def P78 (f : ℕ → ℝ) : Prop := (f 56 < f 77)
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_if (r78 E) (n26 E) (n56 E) Iff.rfl
def P79 (f : ℕ → ℝ) : Prop := ¬P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_not (r79 E) (n26 E) (b78 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 80) ∧ P79 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n56 E) (b79 E)
def P82 (f : ℕ → ℝ) : Prop := P76 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n56 E) rfl).trans (says_pos (b76 E))) (b81 E) (n56 E)
def P85 (f : ℕ → ℝ) : Prop := (f 56 < f 84)
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_if (r85 E) (n26 E) (n56 E) Iff.rfl
def P86 (f : ℕ → ℝ) : Prop := ¬P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_not (r86 E) (n26 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 88) ∧ P86 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n56 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := P82 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n56 E) rfl).trans (says_pos (b82 E))) (b89 E) (n56 E)
def P93 (f : ℕ → ℝ) : Prop := (f 56 < f 92)
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_if (r93 E) (n26 E) (n56 E) Iff.rfl
def P94 (f : ℕ → ℝ) : Prop := ¬P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_not (r94 E) (n26 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 96) ∧ P94 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n56 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := P90 f ∧ P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and (r98 E) ((gt_zero (n56 E) rfl).trans (says_pos (b90 E))) (b97 E) (n56 E)
def P100 (f : ℕ → ℝ) : Prop := (f 56 < f 99)
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_if (r100 E) (n26 E) (n56 E) Iff.rfl
def P101 (f : ℕ → ℝ) : Prop := ¬P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_not (r101 E) (n26 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 103) ∧ P101 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n56 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := P98 f ∧ P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and (r105 E) ((gt_zero (n56 E) rfl).trans (says_pos (b98 E))) (b104 E) (n56 E)
def P108 (f : ℕ → ℝ) : Prop := (f 56 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n26 E) (n56 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n26 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 111) ∧ P109 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n56 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := P105 f ∧ P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and (r113 E) ((gt_zero (n56 E) rfl).trans (says_pos (b105 E))) (b112 E) (n56 E)
def P115 (f : ℕ → ℝ) : Prop := (f 56 < f 114)
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_if (r115 E) (n26 E) (n56 E) Iff.rfl
def P116 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_not (r116 E) (n26 E) (b115 E)
def P118 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 117) ∧ P116 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and_not (r118 E) Iff.rfl (n56 E) (b116 E)
def P119 (f : ℕ → ℝ) : Prop := P113 f ∧ P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and (r119 E) ((gt_zero (n56 E) rfl).trans (says_pos (b113 E))) (b118 E) (n56 E)
def P122 (f : ℕ → ℝ) : Prop := (f 56 < f 121)
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_if (r122 E) (n26 E) (n56 E) Iff.rfl
def P123 (f : ℕ → ℝ) : Prop := ¬P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_not (r123 E) (n26 E) (b122 E)
def P126 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 125) ∧ P123 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and_not (r126 E) Iff.rfl (n56 E) (b123 E)
def P127 (f : ℕ → ℝ) : Prop := P119 f ∧ P126 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and (r127 E) ((gt_zero (n56 E) rfl).trans (says_pos (b119 E))) (b126 E) (n56 E)
def P130 (f : ℕ → ℝ) : Prop := (f 56 < f 129)
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_if (r130 E) (n26 E) (n56 E) Iff.rfl
def P131 (f : ℕ → ℝ) : Prop := ¬P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_not (r131 E) (n26 E) (b130 E)
def P133 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 132) ∧ P131 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and_not (r133 E) Iff.rfl (n56 E) (b131 E)
def P134 (f : ℕ → ℝ) : Prop := P127 f ∧ P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and (r134 E) ((gt_zero (n56 E) rfl).trans (says_pos (b127 E))) (b133 E) (n56 E)
def P138 (f : ℕ → ℝ) : Prop := (f 56 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n26 E) (n56 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n26 E) (b138 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 140) ∧ P139 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n56 E) (b139 E)
def P143 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 142) ∧ P141 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and_not (r143 E) Iff.rfl (n56 E) (b141 E)
def P146 (f : ℕ → ℝ) : Prop := (f 56 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n26 E) (n56 E) Iff.rfl
def P147 (f : ℕ → ℝ) : Prop := ¬P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_not (r147 E) (n26 E) (b146 E)
def P148 (f : ℕ → ℝ) : Prop := P143 f ∧ P147 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and (r148 E) ((gt_zero (n56 E) rfl).trans (says_pos (b143 E))) (b147 E) (n56 E)
def P149 (f : ℕ → ℝ) : Prop := P134 f ∧ P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and (r149 E) ((gt_zero (n56 E) rfl).trans (says_pos (b134 E))) (b148 E) (n56 E)
def P158 (f : ℕ → ℝ) : Prop := (f 56 < f 157)
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_if (r158 E) (n26 E) (n56 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_not (r159 E) (n26 E) (b158 E)
def P160 (f : ℕ → ℝ) : Prop := P149 f ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and (r160 E) ((gt_zero (n56 E) rfl).trans (says_pos (b149 E))) (b159 E) (n56 E)
def P164 (f : ℕ → ℝ) : Prop := (f 56 < f 163)
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_if (r164 E) (n26 E) (n56 E) Iff.rfl
def P165 (f : ℕ → ℝ) : Prop := ¬P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_not (r165 E) (n26 E) (b164 E)
def P166 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 161) ∧ P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_and_not (r166 E) Iff.rfl (n56 E) (b165 E)
def P167 (f : ℕ → ℝ) : Prop := P160 f ∧ P166 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_and (r167 E) ((gt_zero (n56 E) rfl).trans (says_pos (b160 E))) (b166 E) (n56 E)
def P171 (f : ℕ → ℝ) : Prop := (f 56 < f 170)
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_if (r171 E) (n26 E) (n56 E) Iff.rfl
def P172 (f : ℕ → ℝ) : Prop := ¬P171 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_not (r172 E) (n26 E) (b171 E)
def P173 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 168) ∧ P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_and_not (r173 E) Iff.rfl (n56 E) (b172 E)
def P174 (f : ℕ → ℝ) : Prop := P167 f ∧ P173 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_and (r174 E) ((gt_zero (n56 E) rfl).trans (says_pos (b167 E))) (b173 E) (n56 E)
def P177 (f : ℕ → ℝ) : Prop := (f 56 < f 176)
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_if (r177 E) (n26 E) (n56 E) Iff.rfl
def P178 (f : ℕ → ℝ) : Prop := ¬P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_not (r178 E) (n26 E) (b177 E)
def P179 (f : ℕ → ℝ) : Prop := P174 f ∧ P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_and (r179 E) ((gt_zero (n56 E) rfl).trans (says_pos (b174 E))) (b178 E) (n56 E)
def P205 (f : ℕ → ℝ) : Prop := (f 56 < f 204)
theorem b205 (E : Eqs s u f) : Says (f 205) (P205 f) := says_if (r205 E) (n26 E) (n56 E) Iff.rfl
def P207 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 206) ∧ P205 f
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_and_not (r207 E) Iff.rfl (n56 E) (b205 E)
def P208 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 7) ∧ P207 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_and_not (r208 E) Iff.rfl (n56 E) (b207 E)
def P209 (f : ℕ → ℝ) : Prop := P208 f ∧ P179 f
theorem b209 (E : Eqs s u f) : Says (f 209) (P209 f) := says_and (r209 E) ((gt_zero (n56 E) rfl).trans (says_pos (b208 E))) (b179 E) (n56 E)
def P222 (f : ℕ → ℝ) : Prop := ¬P209 f
theorem b222 (E : Eqs s u f) : Says (f 222) (P222 f) := says_unless (r222 E) (n56 E) (n26 E) ((gt_zero (n56 E) rfl).trans (says_pos (b209 E)))
noncomputable def p57 (s u : ℕ → ℝ) : ℝ := (-(s 0))
theorem t57 (E : Eqs s u f) : f 57 = (p57 s u) := (neg_of (r57 E) (l0 E))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 56 < f 57) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((t57 E).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 56 < f 61) ↔ ((s 0) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r61 E) (l0 E) (n60 E))))
noncomputable def p64 (s u : ℕ → ℝ) : ℝ := ((-2:ℝ) - (s 1))
theorem t64 (E : Eqs s u f) : f 64 = (p64 s u) := (sub_of (r64 E) (n63 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 56 < f 64) ↔ ((-2:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (t64 E)))
theorem g3 (E : Eqs s u f) : ¬(f 56 < f 67) ↔ ((s 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r67 E) (l1 E) (n29 E))))
theorem g4 (E : Eqs s u f) : ¬(f 56 < f 70) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r70 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 56 < f 74) ↔ ((s 2) ≤ (500:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r74 E) (l2 E) (n73 E))))
theorem g6 (E : Eqs s u f) : ¬(f 56 < f 77) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r77 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 56 < f 80) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r80 E) (l3 E) (n26 E))))
theorem g8 (E : Eqs s u f) : ¬(f 56 < f 84) ↔ ((1/100:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r84 E) (n83 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 56 < f 88) ↔ ((u 0) ≤ (10:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r88 E) (l8 E) (n87 E))))
theorem g10 (E : Eqs s u f) : ¬(f 56 < f 92) ↔ ((100:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r92 E) (n91 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 56 < f 96) ↔ ((u 1) ≤ (50000:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r96 E) (l9 E) (n95 E))))
theorem g12 (E : Eqs s u f) : ¬(f 56 < f 99) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r99 E) (l10 E)).trans (e0 (u 2)))))
theorem g13 (E : Eqs s u f) : ¬(f 56 < f 103) ↔ ((u 2) ≤ (200:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r103 E) (l10 E) (n102 E))))
theorem g14 (E : Eqs s u f) : ¬(f 56 < f 107) ↔ ((1/2000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r107 E) (n106 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 56 < f 111) ↔ ((u 3) ≤ (1/125:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r111 E) (l11 E) (n110 E))))
theorem g16 (E : Eqs s u f) : ¬(f 56 < f 114) ↔ ((1/2:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r114 E) (n15 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 56 < f 117) ↔ ((u 4) ≤ (500:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r117 E) (l12 E) (n73 E))))
theorem g18 (E : Eqs s u f) : ¬(f 56 < f 121) ↔ ((1/100000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r121 E) (n120 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 56 < f 125) ↔ ((u 5) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r125 E) (l13 E) (n124 E))))
theorem g20 (E : Eqs s u f) : ¬(f 56 < f 129) ↔ ((-100:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r129 E) (n128 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 56 < f 132) ↔ ((u 6) ≤ (200:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r132 E) (l14 E) (n102 E))))
theorem g22 (E : Eqs s u f) : ¬(f 56 < f 206) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r206 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g23 (E : Eqs s u f) : ¬(f 56 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
noncomputable def p136 (s u : ℕ → ℝ) : ℝ := ((u 3) * (12/5:ℝ))
theorem t136 (E : Eqs s u f) : f 136 = (p136 s u) := (mul_of (r136 E) (l11 E) (n135 E))
theorem e2 (x0 x1 : ℝ) : (x0 - (x1 * (12/5:ℝ))) = (x0 - ((12/5:ℝ) * x1)) := by field_identity
theorem g24 (E : Eqs s u f) : ¬(f 56 < f 137) ↔ ((s 0) ≤ ((12/5:ℝ) * (u 3))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r137 E) (l0 E) (t136 E)).trans (e2 (s 0) (u 3)))))
noncomputable def p16 (s u : ℕ → ℝ) : ℝ := ((u 5) * (1/2:ℝ))
theorem t16 (E : Eqs s u f) : f 16 = (p16 s u) := (mul_of (r16 E) (l13 E) (n15 E))
theorem e3 (x0 x1 x2 : ℝ) : (x0 + (x1 * (x2 * (1/2:ℝ)))) = (x0 + (((1/2:ℝ) * x2) * x1)) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c0 s u) := ((add_of (r21 E) (l0 E) (mul_of (r20 E) (l1 E) (t16 E))).trans (e3 (s 0) (s 1) (u 5)))
theorem g25 (E : Eqs s u f) : ¬(f 56 < f 140) ↔ ((0:ℝ) ≤ (c0 s u)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r140 E) (t21 E)).trans (e0 (c0 s u)))))
theorem g26 (E : Eqs s u f) : ¬(f 56 < f 142) ↔ ((c0 s u) ≤ ((12/5:ℝ) * (u 3))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r142 E) (t21 E) (t136 E)).trans (e2 (c0 s u) (u 3)))))
theorem t22 (E : Eqs s u f) : f 22 = (c2 s u) := (mul_of (r22 E) (l9 E) (t21 E))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((u 3)⁻¹)
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (rcp_of (r23 E) (l11 E))
theorem e4 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t24 (E : Eqs s u f) : f 24 = (c1 s u) := ((mul_of (r24 E) (t21 E) (t23 E)).trans (e4 (c0 s u) (u 3)))
theorem t31 (E : Eqs s u f) : f 31 = (c3 s u) := (mul_of (r31 E) (mul_of (r28 E) (mul_of (r25 E) (l10 E) (t24 E)) (sub_of (r27 E) (n26 E) (t24 E))) (sub_of (r30 E) (n29 E) (t24 E)))
theorem t32 (E : Eqs s u f) : f 32 = (c4 s u) := (add_of (r32 E) (t22 E) (t31 E))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((u 5) * (u 5))
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (mul_of (r43 E) (l13 E) (l13 E))
theorem e5 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 * (x1 + (x2 * (x0 * (1/2:ℝ))))) * ((x3 - x4) - (x5 * x2))) * ((((x1 * x1) + (x0 * (x1 * x2))) + (((1/2:ℝ) * (x2 * x2)) * (x0 * x0)))⁻¹)) = (((x0 * (x1 + (((1/2:ℝ) * x0) * x2))) * ((x3 - x4) - (x2 * x5))) / (((x1 ^ 2) + ((x1 * x2) * x0)) + (((1/2:ℝ) * (x2 ^ 2)) * (x0 ^ 2)))) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c5 s u) := ((mul_of (r47 E) (mul_of (r36 E) (mul_of (r19 E) (l13 E) (add_of (r18 E) (l8 E) (mul_of (r17 E) (l12 E) (t16 E)))) (sub_of (r35 E) (sub_of (r33 E) (l14 E) (t32 E)) (mul_of (r34 E) (l1 E) (l12 E)))) (rcp_of (r46 E) (add_of (r45 E) (add_of (r40 E) (mul_of (r37 E) (l8 E) (l8 E)) (mul_of (r39 E) (l13 E) (mul_of (r38 E) (l8 E) (l12 E)))) (mul_of (r44 E) (mul_of (r42 E) (n15 E) (mul_of (r41 E) (l12 E) (l12 E))) (t43 E))))).trans (e5 (u 5) (u 0) (u 4) (u 6) (c4 s u) (s 1)))
theorem t48 (E : Eqs s u f) : f 48 = (c6 s u) := (add_of (r48 E) (l1 E) (t47 E))
theorem t50 (E : Eqs s u f) : f 50 = (c7 s u) := (mul_of (r50 E) (n15 E) (add_of (r49 E) (l1 E) (t48 E)))
theorem t51 (E : Eqs s u f) : f 51 = (c8 s u) := (mul_of (r51 E) (l13 E) (t50 E))
theorem e6 (x0 x1 x2 : ℝ) : (x0 - ((x1 * (12/5:ℝ)) - x2)) = (x0 - (((12/5:ℝ) * x1) - x2)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 56 < f 145) ↔ ((c8 s u) ≤ (((12/5:ℝ) * (u 3)) - (s 0))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r145 E) (t51 E) (sub_of (r144 E) (t136 E) (l0 E))).trans (e6 (c8 s u) (u 3) (s 0)))))
theorem e7 (x0 x1 x2 x3 x4 : ℝ) : ((((x0 * x0) * (4:ℝ)) * (x1 + ((x2⁻¹) * (x3 * (5:ℝ))))) - x4) = ((((4:ℝ) * (x0 ^ 2)) * (x1 + (((5:ℝ) * x3) / x2))) - x4) := by field_identity
theorem g28 (E : Eqs s u f) : ¬(f 56 < f 157) ↔ ((((4:ℝ) * ((u 5) ^ 2)) * ((u 1) + (((5:ℝ) * (u 2)) / (u 3)))) ≤ (u 0)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r157 E) (mul_of (r156 E) (mul_of (r151 E) (t43 E) (n150 E)) (add_of (r155 E) (l9 E) (mul_of (r154 E) (t23 E) (mul_of (r153 E) (l10 E) (n152 E))))) (l8 E)).trans (e7 (u 5) (u 1) (u 3) (u 2) (u 0)))))
theorem e8 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 56 < f 161) ↔ (((0:ℝ) - (s 0)) ≤ (c8 s u)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r161 E) (t57 E) (t51 E)).trans (e8 (s 0) (c8 s u)))))
theorem g30 (E : Eqs s u f) : ¬(f 56 < f 163) ↔ ((c8 s u) ≤ ((1/50:ℝ) - (s 0))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r163 E) (t51 E) (sub_of (r162 E) (n60 E) (l0 E)))))
theorem g31 (E : Eqs s u f) : ¬(f 56 < f 168) ↔ (((-2:ℝ) - (s 1)) ≤ (c5 s u)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r168 E) (t64 E) (t47 E))))
theorem g32 (E : Eqs s u f) : ¬(f 56 < f 170) ↔ ((c5 s u) ≤ ((2:ℝ) - (s 1))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r170 E) (t47 E) (sub_of (r169 E) (n29 E) (l1 E)))))
theorem e9 (x0 x1 x2 : ℝ) : ((x0 * x1) * (x2 * x2)) = ((x1 * x0) * (x2 ^ 2)) := by field_identity
theorem t55 (E : Eqs s u f) : f 55 = (c10 s u) := ((mul_of (r55 E) (mul_of (r53 E) (l12 E) (l13 E)) (mul_of (r54 E) (t50 E) (t50 E))).trans (e9 (u 4) (u 5) (c7 s u)))
theorem g33 (E : Eqs s u f) : ¬(f 56 < f 176) ↔ ((c10 s u) ≤ ((500:ℝ) - (s 2))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r176 E) (t55 E) (sub_of (r175 E) (n73 E) (l2 E)))))
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (1/50:ℝ) := abs_le_of (r180 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (2:ℝ) := abs_le_of (r181 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (101/50:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (500:ℝ) := abs_le_of (r183 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (25101/50:ℝ) := add_bound (r184 E) (m182 E h) (m183 E h) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (1:ℝ) := abs_le_of (r185 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (25151/50:ℝ) := add_bound (r186 E) (m184 E h) (m185 E h) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (0:ℝ) := abs_le_of (r187 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (25151/50:ℝ) := add_bound (r188 E) (m186 E h) (m187 E h) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (10:ℝ) := abs_le_of (r189 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (25651/50:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (50000:ℝ) := abs_le_of (r191 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (2525651/50:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (200:ℝ) := abs_le_of (r193 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (2535651/50:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (1/125:ℝ) := abs_le_of (r195 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (12678257/250:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (500:ℝ) := abs_le_of (r197 E) (l12 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (12803257/250:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (1/200:ℝ) := abs_le_of (r199 E) (l13 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (51213033/1000:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (200:ℝ) := abs_le_of (r201 E) (l14 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (51413033/1000:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P209 f) : Valid s u := by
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
  have q58 := q15.1
  have q59 := q15.2
  have q60 := q58.1
  have q61 := q58.2
  have q62 := q61.1
  have q63 := q61.2
  have q64 := q11.1
  have q65 := q11.2
  have q66 := q9.1
  have q67 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q37) (And.intro ((g1 E).1 q36) (And.intro ((g2 E).1 q39) (And.intro ((g3 E).1 q38) (And.intro ((g4 E).1 q41) (And.intro ((g5 E).1 q40) (And.intro ((g6 E).1 q43) ((g7 E).1 q42)))))))) (And.intro (And.intro ((g8 E).1 q45) (And.intro ((g9 E).1 q44) (And.intro ((g10 E).1 q47) (And.intro ((g11 E).1 q46) (And.intro ((g12 E).1 q49) (And.intro ((g13 E).1 q48) (And.intro ((g14 E).1 q51) ((g15 E).1 q50)))))))) (And.intro ((g16 E).1 q53) (And.intro ((g17 E).1 q52) (And.intro ((g18 E).1 q55) (And.intro ((g19 E).1 q54) (And.intro ((g20 E).1 q57) ((g21 E).1 q56)))))))) (And.intro (And.intro ((g22 E).1 q4) (And.intro ((g23 E).1 q2) (And.intro ((g24 E).1 q63) (And.intro ((g25 E).1 q62) (And.intro ((g26 E).1 q60) (And.intro ((g27 E).1 q59) (And.intro ((g28 E).1 q13) ((g29 E).1 q64)))))))) (And.intro ((g30 E).1 q65) (And.intro ((g31 E).1 q66) (And.intro ((g32 E).1 q67) ((g33 E).1 q7))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P209 f := by
  have v62 : P62 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v68 : P68 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v69 : P69 f := And.intro v62 v68
  have v75 : P75 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v76 : P76 f := And.intro v69 v75
  have v81 : P81 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v82 : P82 f := And.intro v76 v81
  have v89 : P89 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v90 : P90 f := And.intro v82 v89
  have v97 : P97 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v98 : P98 f := And.intro v90 v97
  have v104 : P104 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v105 : P105 f := And.intro v98 v104
  have v112 : P112 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v113 : P113 f := And.intro v105 v112
  have v118 : P118 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v119 : P119 f := And.intro v113 v118
  have v126 : P126 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v127 : P127 f := And.intro v119 v126
  have v133 : P133 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v134 : P134 f := And.intro v127 v133
  have v141 : P141 f := And.intro ((g25 E).2 h.2.1.2.2.2.1) ((g24 E).2 h.2.1.2.2.1)
  have v143 : P143 f := And.intro ((g26 E).2 h.2.1.2.2.2.2.1) v141
  have v148 : P148 f := And.intro v143 ((g27 E).2 h.2.1.2.2.2.2.2.1)
  have v149 : P149 f := And.intro v134 v148
  have v160 : P160 f := And.intro v149 ((g28 E).2 h.2.1.2.2.2.2.2.2.1)
  have v166 : P166 f := And.intro ((g29 E).2 h.2.1.2.2.2.2.2.2.2) ((g30 E).2 h.2.2.1)
  have v167 : P167 f := And.intro v160 v166
  have v173 : P173 f := And.intro ((g31 E).2 h.2.2.2.1) ((g32 E).2 h.2.2.2.2.1)
  have v174 : P174 f := And.intro v167 v173
  have v179 : P179 f := And.intro v174 ((g33 E).2 h.2.2.2.2.2)
  have v207 : P207 f := And.intro ((g22 E).2 h.2.1.1) ((gt_zero (n56 E) rfl).2 (fits (r204 E) (n203 E) (m202 E h) (by norm_num)))
  have v208 : P208 f := And.intro ((g23 E).2 h.2.1.2.1) v207
  have v209 : P209 f := And.intro v208 v179
  exact v209
theorem valid (E : Eqs s u f) : f 56 < f 209 ↔ Valid s u :=
  ((gt_zero (n56 E) rfl).trans (says_pos (b209 E))).trans ⟨back E, forth E⟩
theorem t52 (E : Eqs s u f) : f 52 = (c9 s u) := (add_of (r52 E) (l0 E) (t51 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 210 = (c12 s u) := (pick_yes (r210 E) (valid E) h).trans (t52 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 210 = (s 0) := (pick_no (r210 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 211 = (c13 s u) := (pick_yes (r211 E) (valid E) h).trans (t48 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 211 = (s 1) := (pick_no (r211 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t212 (E : Eqs s u f) : f 212 = (c11 s u) := (add_of (r212 E) (l2 E) (t55 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 213 = (c14 s u) := (pick_yes (r213 E) (valid E) h).trans (t212 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 213 = (s 2) := (pick_no (r213 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e10 (x0 x1 : ℝ) : ((x0 * (3/2:ℝ)) - x1) = (((3/2:ℝ) * x0) - x1) := by field_identity
theorem t217 (E : Eqs s u f) : f 217 = (c18 s u) := (unless_of (r217 E) ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r216 E) (mul_of (r215 E) (l11 E) (n214 E)) (t52 E)).trans (e10 (u 3) (c9 s u))))) (l3 E) (n26 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 218 = (c18 s u) := (pick_yes (r218 E) (valid E) h).trans (t217 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 218 = (s 3) := (pick_no (r218 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 219 = (c15 s u) := (pick_yes (r219 E) (valid E) h).trans (t22 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 219 = (s 4) := (pick_no (r219 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 220 = (c16 s u) := (pick_yes (r220 E) (valid E) h).trans (t31 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 220 = (s 5) := (pick_no (r220 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 221 = (c17 s u) := (pick_yes (r221 E) (valid E) h).trans (t32 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 221 = (s 6) := (pick_no (r221 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 222 = (0:ℝ) := (pick_yes (r222 E) (valid E) h).trans (n56 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 222 = (1:ℝ) := (pick_no (r222 E) (valid E) h).trans (n26 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 849318126986273748174156575596267755322942691180069894010695774601216 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 401503111986374274285812480543993523215787551214737601845136424960 k = true → prog.defR s u k := closed_sound (C := 401503111986374274285812480543993523215787551214737601845136424960) (K := []) (N := [11, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) h.1.2.1.2.2.2.2.2.2.1))) (And.intro (ne_of (add_of (r45 (eqs s u)) (add_of (r40 (eqs s u)) (mul_of (r37 (eqs s u)) (l8 (eqs s u)) (l8 (eqs s u))) (mul_of (r39 (eqs s u)) (l13 (eqs s u)) (mul_of (r38 (eqs s u)) (l8 (eqs s u)) (l12 (eqs s u))))) (mul_of (r44 (eqs s u)) (mul_of (r42 (eqs s u)) (n15 (eqs s u)) (mul_of (r41 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t43 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.1)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1)))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.1))))))) trivial)) trivial
theorem d149 (s u : ℕ → ℝ) : prog.defR s u 149 := (defR_ite (k := 134) (c := .gt) (a := 134) (b := 56) (x := 148) (y := 56) wf (by decide +kernel) (by decide +kernel) (dU s u 134 (by decide +kernel) (by decide +kernel)) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 713580290210014060405819672851557495525572608) (K := []) (N := [11, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.1.2.2)))) (And.intro (ne_of (add_of (r45 (eqs s u)) (add_of (r40 (eqs s u)) (mul_of (r37 (eqs s u)) (l8 (eqs s u)) (l8 (eqs s u))) (mul_of (r39 (eqs s u)) (l13 (eqs s u)) (mul_of (r38 (eqs s u)) (l8 (eqs s u)) (l12 (eqs s u))))) (mul_of (r44 (eqs s u)) (mul_of (r42 (eqs s u)) (n15 (eqs s u)) (mul_of (r41 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t43 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.2.2)))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.2.2)))))))) trivial)) trivial 148 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d160 (s u : ℕ → ℝ) : prog.defR s u 160 := (defR_ite (k := 145) (c := .gt) (a := 149) (b := 56) (x := 159) (y := 56) wf (by decide +kernel) (by decide +kernel) (d149 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1460074389638196958322626546746905590909756243968) (K := []) (N := [11]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b149 (eqs s u)))).1 t0).1.1.1.1.2.2)))) trivial) trivial 159 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d167 (s u : ℕ → ℝ) : prog.defR s u 167 := (defR_ite (k := 152) (c := .gt) (a := 160) (b := 56) (x := 166) (y := 56) wf (by decide +kernel) (by decide +kernel) (d160 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 184149206303693767693664288922253034074533848383488) (K := []) (N := [11, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r45 (eqs s u)) (add_of (r40 (eqs s u)) (mul_of (r37 (eqs s u)) (l8 (eqs s u)) (l8 (eqs s u))) (mul_of (r39 (eqs s u)) (l13 (eqs s u)) (mul_of (r38 (eqs s u)) (l8 (eqs s u)) (l12 (eqs s u))))) (mul_of (r44 (eqs s u)) (mul_of (r42 (eqs s u)) (n15 (eqs s u)) (mul_of (r41 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t43 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.1.2.2)))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.1.2.2)))))))) trivial)) trivial 166 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d174 (s u : ℕ → ℝ) : prog.defR s u 174 := (defR_ite (k := 159) (c := .gt) (a := 167) (b := 56) (x := 173) (y := 56) wf (by decide +kernel) (by decide +kernel) (d167 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 23571098406872802264789028982048240283466059632050176) (K := []) (N := [11, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r45 (eqs s u)) (add_of (r40 (eqs s u)) (mul_of (r37 (eqs s u)) (l8 (eqs s u)) (l8 (eqs s u))) (mul_of (r39 (eqs s u)) (l13 (eqs s u)) (mul_of (r38 (eqs s u)) (l8 (eqs s u)) (l12 (eqs s u))))) (mul_of (r44 (eqs s u)) (mul_of (r42 (eqs s u)) (n15 (eqs s u)) (mul_of (r41 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t43 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b167 (eqs s u)))).1 t0).1.1.1.1.2.2)))))))) trivial)) trivial 173 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d179 (s u : ℕ → ℝ) : prog.defR s u 179 := (defR_ite (k := 164) (c := .gt) (a := 174) (b := 56) (x := 178) (y := 56) wf (by decide +kernel) (by decide +kernel) (d174 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 718357284780885402355475168976716874691609491448758272) (K := []) (N := [11, 45]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r45 (eqs s u)) (add_of (r40 (eqs s u)) (mul_of (r37 (eqs s u)) (l8 (eqs s u)) (l8 (eqs s u))) (mul_of (r39 (eqs s u)) (l13 (eqs s u)) (mul_of (r38 (eqs s u)) (l8 (eqs s u)) (l12 (eqs s u))))) (mul_of (r44 (eqs s u)) (mul_of (r42 (eqs s u)) (n15 (eqs s u)) (mul_of (r41 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (t43 (eqs s u)))) (LT.lt.ne' (add_pos (add_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))) (show (0:ℝ) < (p43 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b174 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))))) trivial)) trivial 178 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d209 (s u : ℕ → ℝ) : prog.defR s u 209 := (defR_ite (k := 194) (c := .gt) (a := 208) (b := 56) (x := 179) (y := 56) wf (by decide +kernel) (by decide +kernel) (dU s u 208 (by decide +kernel) (by decide +kernel)) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (d179 s u)) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 195) (c := .gt) (a := 209) (b := 56) (x := 52) (y := 0) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 48 := dV h 48 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 196) (c := .gt) (a := 209) (b := 56) (x := 48) (y := 1) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 212 := dV h 212 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 198) (c := .gt) (a := 209) (b := 56) (x := 212) (y := 2) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 217 := dV h 217 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 203) (c := .gt) (a := 209) (b := 56) (x := 217) (y := 3) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 22 := dV h 22 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 204) (c := .gt) (a := 209) (b := 56) (x := 22) (y := 4) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 31 := dV h 31 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 205) (c := .gt) (a := 209) (b := 56) (x := 31) (y := 5) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 32 := dV h 32 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 206) (c := .gt) (a := 209) (b := 56) (x := 32) (y := 6) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 56 := dV h 56 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 207) (c := .gt) (a := 209) (b := 56) (x := 56) (y := 26) wf (by decide +kernel) (by decide +kernel) (d209 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 26 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 7 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 7 7 Valid next := judged

#print axioms verdict
