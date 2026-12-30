import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract swollen_bushing_interference_drag, SHA-256 9216ee34e26d4e3c0484207ac9bd18795b573f27c9f6d94e4bd2dcff26735fd2. `s j` are the states, `u k` the inputs:
(s 0) x_rod
(s 1) v_rod
(s 2) s_swell
(s 3) bushing_seized
(s 4) F_norm
(s 5) F_fric
(s 6) P_diss
(s 7) invalid
(u 0) m_rod
(u 1) c_rad0
(u 2) k_bush
(u 3) mu_bush
(u 4) F_side
(u 5) c_visc
(u 6) tau_swell
(u 7) c_stick
(u 8) dt
(u 9) F_push
(u 10) s_eq
-/

/-- r_sw -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 10) - (s 2)) / ((u 6) + (u 8)))
/-- s_next -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 8) * (c0 s u)))
/-- d_int -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (max (0:ℝ) ((c1 s u) - (u 1)))
/-- Fn_val -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 4) + ((u 2) * (c2 s u)))
/-- Fd_lim -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 3) * (c3 s u))
/-- R_imp -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + ((u 8) * (u 9)))
/-- F_st -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((u 7) * (c5 s u)) / ((u 0) + ((u 8) * ((u 5) + (u 7)))))
/-- Ff_val -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (min (c4 s u) (max (-(c4 s u)) (c6 s u)))
/-- r_v -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((((u 9) - (c7 s u)) - ((u 5) * (s 1))) / ((u 0) + ((u 8) * (u 5))))
/-- v_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 8) * (c8 s u)))
/-- r_x -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.x_rod -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 8) * (c10 s u)))
/-- next.v_rod -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 8) * (c8 s u)))
/-- next.s_swell -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 8) * (c0 s u)))
/-- next.F_norm -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.F_fric -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.P_diss -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (((c7 s u) * (c9 s u)) + ((u 5) * ((c9 s u) ^ 2)))
/-- next.bushing_seized -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (sel (((u 1) + (1/20000:ℝ)) ≤ (c13 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-3/10:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/10:ℝ)) ∧ ((-6/5:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (6/5:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1/1000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/5:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (30:ℝ)) ∧ ((1/50000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (3/5000:ℝ)) ∧ ((500000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (50000000:ℝ)) ∧ ((1/25:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (9/20:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((5:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (2000:ℝ)) ∧ ((1:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (300:ℝ)) ∧ ((1/2:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (5000:ℝ)) ∧ ((500:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (100000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1/20:ℝ)) ∧ ((-1500:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1500:ℝ)) ∧ ((0:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1/1000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ (((-3/10:ℝ) - (s 0)) ≤ ((u 8) * (c10 s u))) ∧ (((u 8) * (c10 s u)) ≤ ((3/10:ℝ) - (s 0))) ∧ (((-6/5:ℝ) - (s 1)) ≤ ((u 8) * (c8 s u))) ∧ (((u 8) * (c8 s u)) ≤ ((6/5:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c11 s u), (c12 s u), (c13 s u), (c17 s u), (c14 s u), (c15 s u), (c16 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 11, [
    .lit 0x0000000000000000 (0) 1,
    .bin .sub 18 2,
    .bin .add 14 16,
    .una .rcp 21,
    .bin .mul 20 22,
    .bin .mul 16 23,
    .bin .add 2 24,
    .bin .sub 25 9,
    .bin .max 26 19,
    .bin .mul 10 27,
    .bin .add 12 28,
    .bin .mul 11 29,
    .una .neg 30,
    .bin .mul 1 8,
    .bin .mul 16 17,
    .bin .add 32 33,
    .bin .mul 15 34,
    .bin .add 13 15,
    .bin .mul 16 36,
    .bin .add 8 37,
    .una .rcp 38,
    .bin .mul 35 39,
    .bin .sub 31 40,
    .ite .gt 41 19 31 40,
    .bin .sub 30 42,
    .ite .gt 43 19 42 30,
    .bin .sub 17 44,
    .bin .mul 1 13,
    .bin .sub 45 46,
    .bin .mul 13 16,
    .bin .add 8 48,
    .una .rcp 49,
    .bin .mul 47 50,
    .bin .mul 16 51,
    .bin .add 1 52,
    .bin .mul 16 53,
    .bin .add 0 54,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fd3333333333333 (3) 10,
    .lit 0xbfd3333333333333 (-3) 10,
    .bin .sub 58 0,
    .ite .gt 59 19 56 19,
    .bin .sub 56 60,
    .bin .sub 0 57,
    .ite .gt 62 19 19 61,
    .lit 0x3ff3333333333333 (6) 5,
    .lit 0xbff3333333333333 (-6) 5,
    .bin .sub 65 1,
    .ite .gt 66 19 56 19,
    .bin .sub 56 67,
    .bin .sub 1 64,
    .ite .gt 69 19 19 68,
    .ite .gt 63 19 70 19,
    .una .neg 2,
    .ite .gt 72 19 56 19,
    .bin .sub 56 73,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 2 75,
    .ite .gt 76 19 19 74,
    .ite .gt 71 19 77 19,
    .una .neg 3,
    .ite .gt 79 19 56 19,
    .bin .sub 56 80,
    .bin .sub 3 56,
    .ite .gt 82 19 19 81,
    .ite .gt 78 19 83 19,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 85 8,
    .ite .gt 86 19 56 19,
    .bin .sub 56 87,
    .lit 0x403e000000000000 (30) 1,
    .bin .sub 8 89,
    .ite .gt 90 19 19 88,
    .ite .gt 84 19 91 19,
    .lit 0x3ef4f8b588e368f1 (1) 50000,
    .bin .sub 93 9,
    .ite .gt 94 19 56 19,
    .bin .sub 56 95,
    .lit 0x3f43a92a30553261 (3) 5000,
    .bin .sub 9 97,
    .ite .gt 98 19 19 96,
    .ite .gt 92 19 99 19,
    .lit 0x411e848000000000 (500000) 1,
    .bin .sub 101 10,
    .ite .gt 102 19 56 19,
    .bin .sub 56 103,
    .lit 0x4187d78400000000 (50000000) 1,
    .bin .sub 10 105,
    .ite .gt 106 19 19 104,
    .ite .gt 100 19 107 19,
    .lit 0x3fa47ae147ae147b (1) 25,
    .bin .sub 109 11,
    .ite .gt 110 19 56 19,
    .bin .sub 56 111,
    .lit 0x3fdccccccccccccd (9) 20,
    .bin .sub 11 113,
    .ite .gt 114 19 19 112,
    .ite .gt 108 19 115 19,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 117 12,
    .ite .gt 118 19 56 19,
    .bin .sub 56 119,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 12 121,
    .ite .gt 122 19 19 120,
    .ite .gt 116 19 123 19,
    .bin .sub 56 13,
    .ite .gt 125 19 56 19,
    .bin .sub 56 126,
    .lit 0x4072c00000000000 (300) 1,
    .bin .sub 13 128,
    .ite .gt 129 19 19 127,
    .ite .gt 124 19 130 19,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 132 14,
    .ite .gt 133 19 56 19,
    .bin .sub 56 134,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 14 136,
    .ite .gt 137 19 19 135,
    .ite .gt 131 19 138 19,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 140 15,
    .ite .gt 141 19 56 19,
    .bin .sub 56 142,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 15 144,
    .ite .gt 145 19 19 143,
    .ite .gt 139 19 146 19,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 148 16,
    .ite .gt 149 19 56 19,
    .bin .sub 56 150,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 16 152,
    .ite .gt 153 19 19 151,
    .ite .gt 147 19 154 19,
    .lit 0x4097700000000000 (1500) 1,
    .lit 0xc097700000000000 (-1500) 1,
    .bin .sub 157 17,
    .ite .gt 158 19 56 19,
    .bin .sub 56 159,
    .bin .sub 17 156,
    .ite .gt 161 19 19 160,
    .ite .gt 155 19 162 19,
    .una .neg 18,
    .ite .gt 164 19 56 19,
    .bin .sub 56 165,
    .bin .sub 18 75,
    .ite .gt 167 19 19 166,
    .ite .gt 163 19 168 19,
    .bin .sub 59 54,
    .ite .gt 170 19 56 19,
    .bin .sub 56 171,
    .ite .gt 169 19 172 19,
    .bin .sub 57 0,
    .bin .sub 54 174,
    .ite .gt 175 19 56 19,
    .bin .sub 56 176,
    .ite .gt 173 19 177 19,
    .bin .sub 66 52,
    .ite .gt 179 19 56 19,
    .bin .sub 56 180,
    .ite .gt 178 19 181 19,
    .bin .sub 64 1,
    .bin .sub 52 183,
    .ite .gt 184 19 56 19,
    .bin .sub 56 185,
    .ite .gt 182 19 186 19,
    .una .abs 0,
    .una .abs 1,
    .bin .add 188 189,
    .una .abs 2,
    .bin .add 190 191,
    .una .abs 3,
    .bin .add 192 193,
    .una .abs 7,
    .bin .add 194 195,
    .una .abs 8,
    .bin .add 196 197,
    .una .abs 9,
    .bin .add 198 199,
    .una .abs 10,
    .bin .add 200 201,
    .una .abs 11,
    .bin .add 202 203,
    .una .abs 12,
    .bin .add 204 205,
    .una .abs 13,
    .bin .add 206 207,
    .una .abs 14,
    .bin .add 208 209,
    .una .abs 15,
    .bin .add 210 211,
    .una .abs 16,
    .bin .add 212 213,
    .una .abs 17,
    .bin .add 214 215,
    .una .abs 18,
    .bin .add 216 217,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 219 218,
    .ite .gt 220 19 56 19,
    .una .neg 7,
    .ite .gt 222 19 19 221,
    .ite .gt 7 19 19 223,
    .ite .gt 224 19 187 19,
    .ite .gt 225 19 55 0,
    .ite .gt 225 19 53 1,
    .ite .gt 225 19 25 2,
    .lit 0x3f0a36e2eb1c432d (1) 20000,
    .bin .add 9 229,
    .bin .sub 230 25,
    .ite .gt 231 19 3 56,
    .ite .gt 225 19 232 3,
    .ite .gt 225 19 29 4,
    .ite .gt 225 19 44 5,
    .bin .mul 44 53,
    .bin .mul 53 53,
    .bin .mul 13 237,
    .bin .add 236 238,
    .ite .gt 225 19 239 6,
    .ite .gt 225 19 19 56,
    .lit 0xbfd3333333333333 (-5404319552844595) 18014398509481984,
    .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984,
    .lit 0xbff3333333333333 (-5404319552844595) 4503599627370496,
    .lit 0x3ff3333333333333 (5404319552844595) 4503599627370496,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3ef4f8b588e368f1 (5902958103587057) 295147905179352825856,
    .lit 0x3f43a92a30553261 (5534023222112865) 9223372036854775808,
    .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872,
    .lit 0x3fdccccccccccccd (8106479329266893) 18014398509481984,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936],
  [226, 227, 228, 233, 234, 235, 240, 241], [⟨.ge, 0, 242⟩, ⟨.le, 0, 243⟩, ⟨.ge, 1, 244⟩, ⟨.le, 1, 245⟩, ⟨.ge, 2, 19⟩, ⟨.le, 2, 246⟩, ⟨.ge, 3, 19⟩, ⟨.le, 3, 56⟩, ⟨.ge, 7, 19⟩, ⟨.le, 7, 19⟩, ⟨.ge, 8, 247⟩, ⟨.le, 8, 89⟩, ⟨.ge, 9, 248⟩, ⟨.le, 9, 249⟩, ⟨.ge, 10, 101⟩, ⟨.le, 10, 105⟩, ⟨.ge, 11, 250⟩, ⟨.le, 11, 251⟩, ⟨.ge, 12, 117⟩, ⟨.le, 12, 121⟩, ⟨.ge, 13, 56⟩, ⟨.le, 13, 128⟩, ⟨.ge, 14, 132⟩, ⟨.le, 14, 136⟩, ⟨.ge, 15, 140⟩, ⟨.le, 15, 144⟩, ⟨.ge, 16, 252⟩, ⟨.le, 16, 253⟩, ⟨.ge, 17, 157⟩, ⟨.le, 17, 156⟩, ⟨.ge, 18, 19⟩, ⟨.le, 18, 246⟩]⟩

def B0 : List Node := [.lit 0x0000000000000000 (0) 1, .bin .sub 18 2, .bin .add 14 16, .una .rcp 21, .bin .mul 20 22, .bin .mul 16 23, .bin .add 2 24, .bin .sub 25 9, .bin .max 26 19, .bin .mul 10 27, .bin .add 12 28, .bin .mul 11 29, .una .neg 30, .bin .mul 1 8, .bin .mul 16 17, .bin .add 32 33, .bin .mul 15 34, .bin .add 13 15, .bin .mul 16 36, .bin .add 8 37, .una .rcp 38, .bin .mul 35 39, .bin .sub 31 40, .ite .gt 41 19 31 40, .bin .sub 30 42]
def B1 : List Node := [.ite .gt 43 19 42 30, .bin .sub 17 44, .bin .mul 1 13, .bin .sub 45 46, .bin .mul 13 16, .bin .add 8 48, .una .rcp 49, .bin .mul 47 50, .bin .mul 16 51, .bin .add 1 52, .bin .mul 16 53, .bin .add 0 54, .lit 0x3ff0000000000000 (1) 1, .lit 0x3fd3333333333333 (3) 10, .lit 0xbfd3333333333333 (-3) 10, .bin .sub 58 0, .ite .gt 59 19 56 19, .bin .sub 56 60, .bin .sub 0 57, .ite .gt 62 19 19 61, .lit 0x3ff3333333333333 (6) 5, .lit 0xbff3333333333333 (-6) 5, .bin .sub 65 1, .ite .gt 66 19 56 19, .bin .sub 56 67]
def B2 : List Node := [.bin .sub 1 64, .ite .gt 69 19 19 68, .ite .gt 63 19 70 19, .una .neg 2, .ite .gt 72 19 56 19, .bin .sub 56 73, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 2 75, .ite .gt 76 19 19 74, .ite .gt 71 19 77 19, .una .neg 3, .ite .gt 79 19 56 19, .bin .sub 56 80, .bin .sub 3 56, .ite .gt 82 19 19 81, .ite .gt 78 19 83 19, .lit 0x3fc999999999999a (1) 5, .bin .sub 85 8, .ite .gt 86 19 56 19, .bin .sub 56 87, .lit 0x403e000000000000 (30) 1, .bin .sub 8 89, .ite .gt 90 19 19 88, .ite .gt 84 19 91 19, .lit 0x3ef4f8b588e368f1 (1) 50000]
def B3 : List Node := [.bin .sub 93 9, .ite .gt 94 19 56 19, .bin .sub 56 95, .lit 0x3f43a92a30553261 (3) 5000, .bin .sub 9 97, .ite .gt 98 19 19 96, .ite .gt 92 19 99 19, .lit 0x411e848000000000 (500000) 1, .bin .sub 101 10, .ite .gt 102 19 56 19, .bin .sub 56 103, .lit 0x4187d78400000000 (50000000) 1, .bin .sub 10 105, .ite .gt 106 19 19 104, .ite .gt 100 19 107 19, .lit 0x3fa47ae147ae147b (1) 25, .bin .sub 109 11, .ite .gt 110 19 56 19, .bin .sub 56 111, .lit 0x3fdccccccccccccd (9) 20, .bin .sub 11 113, .ite .gt 114 19 19 112, .ite .gt 108 19 115 19, .lit 0x4014000000000000 (5) 1, .bin .sub 117 12]
def B4 : List Node := [.ite .gt 118 19 56 19, .bin .sub 56 119, .lit 0x409f400000000000 (2000) 1, .bin .sub 12 121, .ite .gt 122 19 19 120, .ite .gt 116 19 123 19, .bin .sub 56 13, .ite .gt 125 19 56 19, .bin .sub 56 126, .lit 0x4072c00000000000 (300) 1, .bin .sub 13 128, .ite .gt 129 19 19 127, .ite .gt 124 19 130 19, .lit 0x3fe0000000000000 (1) 2, .bin .sub 132 14, .ite .gt 133 19 56 19, .bin .sub 56 134, .lit 0x40b3880000000000 (5000) 1, .bin .sub 14 136, .ite .gt 137 19 19 135, .ite .gt 131 19 138 19, .lit 0x407f400000000000 (500) 1, .bin .sub 140 15, .ite .gt 141 19 56 19, .bin .sub 56 142]
def B5 : List Node := [.lit 0x40f86a0000000000 (100000) 1, .bin .sub 15 144, .ite .gt 145 19 19 143, .ite .gt 139 19 146 19, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 148 16, .ite .gt 149 19 56 19, .bin .sub 56 150, .lit 0x3fa999999999999a (1) 20, .bin .sub 16 152, .ite .gt 153 19 19 151, .ite .gt 147 19 154 19, .lit 0x4097700000000000 (1500) 1, .lit 0xc097700000000000 (-1500) 1, .bin .sub 157 17, .ite .gt 158 19 56 19, .bin .sub 56 159, .bin .sub 17 156, .ite .gt 161 19 19 160, .ite .gt 155 19 162 19, .una .neg 18, .ite .gt 164 19 56 19, .bin .sub 56 165, .bin .sub 18 75, .ite .gt 167 19 19 166]
def B6 : List Node := [.ite .gt 163 19 168 19, .bin .sub 59 54, .ite .gt 170 19 56 19, .bin .sub 56 171, .ite .gt 169 19 172 19, .bin .sub 57 0, .bin .sub 54 174, .ite .gt 175 19 56 19, .bin .sub 56 176, .ite .gt 173 19 177 19, .bin .sub 66 52, .ite .gt 179 19 56 19, .bin .sub 56 180, .ite .gt 178 19 181 19, .bin .sub 64 1, .bin .sub 52 183, .ite .gt 184 19 56 19, .bin .sub 56 185, .ite .gt 182 19 186 19, .una .abs 0, .una .abs 1, .bin .add 188 189, .una .abs 2, .bin .add 190 191, .una .abs 3]
def B7 : List Node := [.bin .add 192 193, .una .abs 7, .bin .add 194 195, .una .abs 8, .bin .add 196 197, .una .abs 9, .bin .add 198 199, .una .abs 10, .bin .add 200 201, .una .abs 11, .bin .add 202 203, .una .abs 12, .bin .add 204 205, .una .abs 13, .bin .add 206 207, .una .abs 14, .bin .add 208 209, .una .abs 15, .bin .add 210 211, .una .abs 16, .bin .add 212 213, .una .abs 17, .bin .add 214 215, .una .abs 18, .bin .add 216 217]
def B8 : List Node := [.lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 219 218, .ite .gt 220 19 56 19, .una .neg 7, .ite .gt 222 19 19 221, .ite .gt 7 19 19 223, .ite .gt 224 19 187 19, .ite .gt 225 19 55 0, .ite .gt 225 19 53 1, .ite .gt 225 19 25 2, .lit 0x3f0a36e2eb1c432d (1) 20000, .bin .add 9 229, .bin .sub 230 25, .ite .gt 231 19 3 56, .ite .gt 225 19 232 3, .ite .gt 225 19 29 4, .ite .gt 225 19 44 5, .bin .mul 44 53, .bin .mul 53 53, .bin .mul 13 237, .bin .add 236 238, .ite .gt 225 19 239 6, .ite .gt 225 19 19 56, .lit 0xbfd3333333333333 (-5404319552844595) 18014398509481984, .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984]
def B9 : List Node := [.lit 0xbff3333333333333 (-5404319552844595) 4503599627370496, .lit 0x3ff3333333333333 (5404319552844595) 4503599627370496, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3ef4f8b588e368f1 (5902958103587057) 295147905179352825856, .lit 0x3f43a92a30553261 (5534023222112865) 9223372036854775808, .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872, .lit 0x3fdccccccccccccd (8106479329266893) 18014398509481984, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936]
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
  state : ∀ k < 8, f k = s k
  input : ∀ k < 11, f (8 + k) = u k
  rows : Rows f T0 19
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 19 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 19 ∧ Rows f T1 44 := rows_append B0 T1 19 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 44 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 44 ∧ Rows f T2 69 := rows_append B1 T2 44 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 69 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 69 ∧ Rows f T3 94 := rows_append B2 T3 69 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 94 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 94 ∧ Rows f T4 119 := rows_append B3 T4 94 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 119 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 119 ∧ Rows f T5 144 := rows_append B4 T5 119 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 144 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 144 ∧ Rows f T6 169 := rows_append B5 T6 144 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 169 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 169 ∧ Rows f T7 194 := rows_append B6 T7 169 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 194 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 194 ∧ Rows f T8 219 := rows_append B7 T8 194 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 219 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 219 ∧ Rows f T9 244 := rows_append B8 T9 219 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 244 := (k8 E).2
theorem S0 (E : Eqs s u f) : f 19 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = f 18 - f 2 ∧ f 21 = f 14 + f 16 ∧ f 22 = (f 21)⁻¹ ∧ f 23 = f 20 * f 22 ∧ f 24 = f 16 * f 23 ∧ f 25 = f 2 + f 24 ∧ f 26 = f 25 - f 9 ∧ f 27 = max (f 26) (f 19) ∧ f 28 = f 10 * f 27 ∧ f 29 = f 12 + f 28 ∧ f 30 = f 11 * f 29 ∧ f 31 = -f 30 ∧ f 32 = f 1 * f 8 ∧ f 33 = f 16 * f 17 ∧ f 34 = f 32 + f 33 ∧ f 35 = f 15 * f 34 ∧ f 36 = f 13 + f 15 ∧ f 37 = f 16 * f 36 ∧ f 38 = f 8 + f 37 ∧ f 39 = (f 38)⁻¹ ∧ f 40 = f 35 * f 39 ∧ f 41 = f 31 - f 40 ∧ f 42 = sel (f 19 < f 41) (f 31) (f 40) ∧ f 43 = f 30 - f 42 ∧ True := (k0 E).1
theorem r19 (E : Eqs s u f) : f 19 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r20 (E : Eqs s u f) : f 20 = f 18 - f 2 := (S0 E).2.1
theorem r21 (E : Eqs s u f) : f 21 = f 14 + f 16 := (S0 E).2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (f 21)⁻¹ := (S0 E).2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 20 * f 22 := (S0 E).2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 16 * f 23 := (S0 E).2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 2 + f 24 := (S0 E).2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 - f 9 := (S0 E).2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = max (f 26) (f 19) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 10 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 12 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 11 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = -f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 1 * f 8 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 16 * f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 32 + f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 15 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 13 + f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 16 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 8 + f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = (f 38)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 35 * f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 31 - f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 19 < f 41) (f 31) (f 40) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 30 - f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 44 = sel (f 19 < f 43) (f 42) (f 30) ∧ f 45 = f 17 - f 44 ∧ f 46 = f 1 * f 13 ∧ f 47 = f 45 - f 46 ∧ f 48 = f 13 * f 16 ∧ f 49 = f 8 + f 48 ∧ f 50 = (f 49)⁻¹ ∧ f 51 = f 47 * f 50 ∧ f 52 = f 16 * f 51 ∧ f 53 = f 1 + f 52 ∧ f 54 = f 16 * f 53 ∧ f 55 = f 0 + f 54 ∧ f 56 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 57 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 58 = (((-3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 59 = f 58 - f 0 ∧ f 60 = sel (f 19 < f 59) (f 56) (f 19) ∧ f 61 = f 56 - f 60 ∧ f 62 = f 0 - f 57 ∧ f 63 = sel (f 19 < f 62) (f 19) (f 61) ∧ f 64 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 65 = (((-6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 66 = f 65 - f 1 ∧ f 67 = sel (f 19 < f 66) (f 56) (f 19) ∧ f 68 = f 56 - f 67 ∧ True := (k1 E).1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 19 < f 43) (f 42) (f 30) := (S1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 17 - f 44 := (S1 E).2.1
theorem r46 (E : Eqs s u f) : f 46 = f 1 * f 13 := (S1 E).2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 45 - f 46 := (S1 E).2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 13 * f 16 := (S1 E).2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 8 + f 48 := (S1 E).2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (f 49)⁻¹ := (S1 E).2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 47 * f 50 := (S1 E).2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 16 * f 51 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 1 + f 52 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 16 * f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 0 + f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((-3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 58 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 19 < f 59) (f 56) (f 19) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 56 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 0 - f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 19 < f 62) (f 19) (f 61) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = (((-6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 65 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 19 < f 66) (f 56) (f 19) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 56 - f 67 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 69 = f 1 - f 64 ∧ f 70 = sel (f 19 < f 69) (f 19) (f 68) ∧ f 71 = sel (f 19 < f 63) (f 70) (f 19) ∧ f 72 = -f 2 ∧ f 73 = sel (f 19 < f 72) (f 56) (f 19) ∧ f 74 = f 56 - f 73 ∧ f 75 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 76 = f 2 - f 75 ∧ f 77 = sel (f 19 < f 76) (f 19) (f 74) ∧ f 78 = sel (f 19 < f 71) (f 77) (f 19) ∧ f 79 = -f 3 ∧ f 80 = sel (f 19 < f 79) (f 56) (f 19) ∧ f 81 = f 56 - f 80 ∧ f 82 = f 3 - f 56 ∧ f 83 = sel (f 19 < f 82) (f 19) (f 81) ∧ f 84 = sel (f 19 < f 78) (f 83) (f 19) ∧ f 85 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 86 = f 85 - f 8 ∧ f 87 = sel (f 19 < f 86) (f 56) (f 19) ∧ f 88 = f 56 - f 87 ∧ f 89 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 90 = f 8 - f 89 ∧ f 91 = sel (f 19 < f 90) (f 19) (f 88) ∧ f 92 = sel (f 19 < f 84) (f 91) (f 19) ∧ f 93 = (((1) : ℤ) : ℝ) / ((50000 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r69 (E : Eqs s u f) : f 69 = f 1 - f 64 := (S2 E).1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 19 < f 69) (f 19) (f 68) := (S2 E).2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 19 < f 63) (f 70) (f 19) := (S2 E).2.2.1
theorem r72 (E : Eqs s u f) : f 72 = -f 2 := (S2 E).2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 19 < f 72) (f 56) (f 19) := (S2 E).2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 56 - f 73 := (S2 E).2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 2 - f 75 := (S2 E).2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 19 < f 76) (f 19) (f 74) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 19 < f 71) (f 77) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 19 < f 79) (f 56) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 56 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 3 - f 56 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 19 < f 82) (f 19) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 19 < f 78) (f 83) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 85 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 19 < f 86) (f 56) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 56 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 8 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 19 < f 90) (f 19) (f 88) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 19 < f 84) (f 91) (f 19) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = (((1) : ℤ) : ℝ) / ((50000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 94 = f 93 - f 9 ∧ f 95 = sel (f 19 < f 94) (f 56) (f 19) ∧ f 96 = f 56 - f 95 ∧ f 97 = (((3) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) ∧ f 98 = f 9 - f 97 ∧ f 99 = sel (f 19 < f 98) (f 19) (f 96) ∧ f 100 = sel (f 19 < f 92) (f 99) (f 19) ∧ f 101 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 102 = f 101 - f 10 ∧ f 103 = sel (f 19 < f 102) (f 56) (f 19) ∧ f 104 = f 56 - f 103 ∧ f 105 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 106 = f 10 - f 105 ∧ f 107 = sel (f 19 < f 106) (f 19) (f 104) ∧ f 108 = sel (f 19 < f 100) (f 107) (f 19) ∧ f 109 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 110 = f 109 - f 11 ∧ f 111 = sel (f 19 < f 110) (f 56) (f 19) ∧ f 112 = f 56 - f 111 ∧ f 113 = (((9) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 114 = f 11 - f 113 ∧ f 115 = sel (f 19 < f 114) (f 19) (f 112) ∧ f 116 = sel (f 19 < f 108) (f 115) (f 19) ∧ f 117 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 118 = f 117 - f 12 ∧ True := (k3 E).1
theorem r94 (E : Eqs s u f) : f 94 = f 93 - f 9 := (S3 E).1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 19 < f 94) (f 56) (f 19) := (S3 E).2.1
theorem r96 (E : Eqs s u f) : f 96 = f 56 - f 95 := (S3 E).2.2.1
theorem r97 (E : Eqs s u f) : f 97 = (((3) : ℤ) : ℝ) / ((5000 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 9 - f 97 := (S3 E).2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 19 < f 98) (f 19) (f 96) := (S3 E).2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 19 < f 92) (f 99) (f 19) := (S3 E).2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 101 - f 10 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 19 < f 102) (f 56) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 56 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 10 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 19 < f 106) (f 19) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 19 < f 100) (f 107) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 109 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 19 < f 110) (f 56) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 56 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((9) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 11 - f 113 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 19 < f 114) (f 19) (f 112) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 19 < f 108) (f 115) (f 19) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 117 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 119 = sel (f 19 < f 118) (f 56) (f 19) ∧ f 120 = f 56 - f 119 ∧ f 121 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 122 = f 12 - f 121 ∧ f 123 = sel (f 19 < f 122) (f 19) (f 120) ∧ f 124 = sel (f 19 < f 116) (f 123) (f 19) ∧ f 125 = f 56 - f 13 ∧ f 126 = sel (f 19 < f 125) (f 56) (f 19) ∧ f 127 = f 56 - f 126 ∧ f 128 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 129 = f 13 - f 128 ∧ f 130 = sel (f 19 < f 129) (f 19) (f 127) ∧ f 131 = sel (f 19 < f 124) (f 130) (f 19) ∧ f 132 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 133 = f 132 - f 14 ∧ f 134 = sel (f 19 < f 133) (f 56) (f 19) ∧ f 135 = f 56 - f 134 ∧ f 136 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 137 = f 14 - f 136 ∧ f 138 = sel (f 19 < f 137) (f 19) (f 135) ∧ f 139 = sel (f 19 < f 131) (f 138) (f 19) ∧ f 140 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 141 = f 140 - f 15 ∧ f 142 = sel (f 19 < f 141) (f 56) (f 19) ∧ f 143 = f 56 - f 142 ∧ True := (k4 E).1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 19 < f 118) (f 56) (f 19) := (S4 E).1
theorem r120 (E : Eqs s u f) : f 120 = f 56 - f 119 := (S4 E).2.1
theorem r121 (E : Eqs s u f) : f 121 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 12 - f 121 := (S4 E).2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 19 < f 122) (f 19) (f 120) := (S4 E).2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 19 < f 116) (f 123) (f 19) := (S4 E).2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 56 - f 13 := (S4 E).2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 19 < f 125) (f 56) (f 19) := (S4 E).2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 56 - f 126 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 13 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 19 < f 129) (f 19) (f 127) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 19 < f 124) (f 130) (f 19) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 132 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 19 < f 133) (f 56) (f 19) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 56 - f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 14 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 19 < f 137) (f 19) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 19 < f 131) (f 138) (f 19) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 140 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 19 < f 141) (f 56) (f 19) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 56 - f 142 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 144 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 145 = f 15 - f 144 ∧ f 146 = sel (f 19 < f 145) (f 19) (f 143) ∧ f 147 = sel (f 19 < f 139) (f 146) (f 19) ∧ f 148 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 149 = f 148 - f 16 ∧ f 150 = sel (f 19 < f 149) (f 56) (f 19) ∧ f 151 = f 56 - f 150 ∧ f 152 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 153 = f 16 - f 152 ∧ f 154 = sel (f 19 < f 153) (f 19) (f 151) ∧ f 155 = sel (f 19 < f 147) (f 154) (f 19) ∧ f 156 = (((1500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 157 = (((-1500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 158 = f 157 - f 17 ∧ f 159 = sel (f 19 < f 158) (f 56) (f 19) ∧ f 160 = f 56 - f 159 ∧ f 161 = f 17 - f 156 ∧ f 162 = sel (f 19 < f 161) (f 19) (f 160) ∧ f 163 = sel (f 19 < f 155) (f 162) (f 19) ∧ f 164 = -f 18 ∧ f 165 = sel (f 19 < f 164) (f 56) (f 19) ∧ f 166 = f 56 - f 165 ∧ f 167 = f 18 - f 75 ∧ f 168 = sel (f 19 < f 167) (f 19) (f 166) ∧ True := (k5 E).1
theorem r144 (E : Eqs s u f) : f 144 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).1
theorem r145 (E : Eqs s u f) : f 145 = f 15 - f 144 := (S5 E).2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 19 < f 145) (f 19) (f 143) := (S5 E).2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 19 < f 139) (f 146) (f 19) := (S5 E).2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S5 E).2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 148 - f 16 := (S5 E).2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 19 < f 149) (f 56) (f 19) := (S5 E).2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 56 - f 150 := (S5 E).2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 16 - f 152 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 19 < f 153) (f 19) (f 151) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 19 < f 147) (f 154) (f 19) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = (((1500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = (((-1500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 157 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 19 < f 158) (f 56) (f 19) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 56 - f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 17 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 19 < f 161) (f 19) (f 160) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 19 < f 155) (f 162) (f 19) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = -f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 19 < f 164) (f 56) (f 19) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 56 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 18 - f 75 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 19 < f 167) (f 19) (f 166) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 169 = sel (f 19 < f 163) (f 168) (f 19) ∧ f 170 = f 59 - f 54 ∧ f 171 = sel (f 19 < f 170) (f 56) (f 19) ∧ f 172 = f 56 - f 171 ∧ f 173 = sel (f 19 < f 169) (f 172) (f 19) ∧ f 174 = f 57 - f 0 ∧ f 175 = f 54 - f 174 ∧ f 176 = sel (f 19 < f 175) (f 56) (f 19) ∧ f 177 = f 56 - f 176 ∧ f 178 = sel (f 19 < f 173) (f 177) (f 19) ∧ f 179 = f 66 - f 52 ∧ f 180 = sel (f 19 < f 179) (f 56) (f 19) ∧ f 181 = f 56 - f 180 ∧ f 182 = sel (f 19 < f 178) (f 181) (f 19) ∧ f 183 = f 64 - f 1 ∧ f 184 = f 52 - f 183 ∧ f 185 = sel (f 19 < f 184) (f 56) (f 19) ∧ f 186 = f 56 - f 185 ∧ f 187 = sel (f 19 < f 182) (f 186) (f 19) ∧ f 188 = |f 0| ∧ f 189 = |f 1| ∧ f 190 = f 188 + f 189 ∧ f 191 = |f 2| ∧ f 192 = f 190 + f 191 ∧ f 193 = |f 3| ∧ True := (k6 E).1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 19 < f 163) (f 168) (f 19) := (S6 E).1
theorem r170 (E : Eqs s u f) : f 170 = f 59 - f 54 := (S6 E).2.1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 19 < f 170) (f 56) (f 19) := (S6 E).2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 56 - f 171 := (S6 E).2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 19 < f 169) (f 172) (f 19) := (S6 E).2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 57 - f 0 := (S6 E).2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 54 - f 174 := (S6 E).2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = sel (f 19 < f 175) (f 56) (f 19) := (S6 E).2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 56 - f 176 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 19 < f 173) (f 177) (f 19) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 66 - f 52 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = sel (f 19 < f 179) (f 56) (f 19) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 56 - f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 19 < f 178) (f 181) (f 19) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 64 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 52 - f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 19 < f 184) (f 56) (f 19) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 56 - f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 19 < f 182) (f 186) (f 19) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = |f 0| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 1| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 2| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = |f 3| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 194 = f 192 + f 193 ∧ f 195 = |f 7| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 8| ∧ f 198 = f 196 + f 197 ∧ f 199 = |f 9| ∧ f 200 = f 198 + f 199 ∧ f 201 = |f 10| ∧ f 202 = f 200 + f 201 ∧ f 203 = |f 11| ∧ f 204 = f 202 + f 203 ∧ f 205 = |f 12| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 13| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 14| ∧ f 210 = f 208 + f 209 ∧ f 211 = |f 15| ∧ f 212 = f 210 + f 211 ∧ f 213 = |f 16| ∧ f 214 = f 212 + f 213 ∧ f 215 = |f 17| ∧ f 216 = f 214 + f 215 ∧ f 217 = |f 18| ∧ f 218 = f 216 + f 217 ∧ True := (k7 E).1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).1
theorem r195 (E : Eqs s u f) : f 195 = |f 7| := (S7 E).2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 8| := (S7 E).2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 9| := (S7 E).2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 10| := (S7 E).2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 11| := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 12| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 13| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 14| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = |f 15| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 210 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 16| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 212 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = |f 17| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 214 + f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = |f 18| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = f 216 + f 217 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 219 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 220 = f 219 - f 218 ∧ f 221 = sel (f 19 < f 220) (f 56) (f 19) ∧ f 222 = -f 7 ∧ f 223 = sel (f 19 < f 222) (f 19) (f 221) ∧ f 224 = sel (f 19 < f 7) (f 19) (f 223) ∧ f 225 = sel (f 19 < f 224) (f 187) (f 19) ∧ f 226 = sel (f 19 < f 225) (f 55) (f 0) ∧ f 227 = sel (f 19 < f 225) (f 53) (f 1) ∧ f 228 = sel (f 19 < f 225) (f 25) (f 2) ∧ f 229 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 230 = f 9 + f 229 ∧ f 231 = f 230 - f 25 ∧ f 232 = sel (f 19 < f 231) (f 3) (f 56) ∧ f 233 = sel (f 19 < f 225) (f 232) (f 3) ∧ f 234 = sel (f 19 < f 225) (f 29) (f 4) ∧ f 235 = sel (f 19 < f 225) (f 44) (f 5) ∧ f 236 = f 44 * f 53 ∧ f 237 = f 53 * f 53 ∧ f 238 = f 13 * f 237 ∧ f 239 = f 236 + f 238 ∧ f 240 = sel (f 19 < f 225) (f 239) (f 6) ∧ f 241 = sel (f 19 < f 225) (f 19) (f 56) ∧ f 242 = (((-5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 243 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ True := (k8 E).1
theorem r219 (E : Eqs s u f) : f 219 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).1
theorem r220 (E : Eqs s u f) : f 220 = f 219 - f 218 := (S8 E).2.1
theorem r221 (E : Eqs s u f) : f 221 = sel (f 19 < f 220) (f 56) (f 19) := (S8 E).2.2.1
theorem r222 (E : Eqs s u f) : f 222 = -f 7 := (S8 E).2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 19 < f 222) (f 19) (f 221) := (S8 E).2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 19 < f 7) (f 19) (f 223) := (S8 E).2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 19 < f 224) (f 187) (f 19) := (S8 E).2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = sel (f 19 < f 225) (f 55) (f 0) := (S8 E).2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = sel (f 19 < f 225) (f 53) (f 1) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = sel (f 19 < f 225) (f 25) (f 2) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 9 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 230 - f 25 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = sel (f 19 < f 231) (f 3) (f 56) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = sel (f 19 < f 225) (f 232) (f 3) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = sel (f 19 < f 225) (f 29) (f 4) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = sel (f 19 < f 225) (f 44) (f 5) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = f 44 * f 53 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 53 * f 53 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = f 13 * f 237 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 236 + f 238 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = sel (f 19 < f 225) (f 239) (f 6) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = sel (f 19 < f 225) (f 19) (f 56) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = (((-5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 244 = (((-5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 245 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 246 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 247 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 248 = (((5902958103587057) : ℤ) : ℝ) / ((295147905179352825856 : ℕ) : ℝ) ∧ f 249 = (((5534023222112865) : ℤ) : ℝ) / ((9223372036854775808 : ℕ) : ℝ) ∧ f 250 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ f 251 = (((8106479329266893) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 252 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 253 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ True := a9 E
theorem r244 (E : Eqs s u f) : f 244 = (((-5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S9 E).1
theorem r245 (E : Eqs s u f) : f 245 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S9 E).2.1
theorem r246 (E : Eqs s u f) : f 246 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.1
theorem r247 (E : Eqs s u f) : f 247 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = (((5902958103587057) : ℤ) : ℝ) / ((295147905179352825856 : ℕ) : ℝ) := (S9 E).2.2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = (((5534023222112865) : ℤ) : ℝ) / ((9223372036854775808 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = (((8106479329266893) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.1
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
theorem l17 (E : Eqs s u f) : f 17 = (u 9) := E.input 9 (by decide)
theorem l18 (E : Eqs s u f) : f 18 = (u 10) := E.input 10 (by decide)
theorem n19 (E : Eqs s u f) : f 19 = (0:ℝ) := lit_of (r19 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (1:ℝ) := lit_of (r56 E) (by norm_num)
theorem n57 (E : Eqs s u f) : f 57 = (3/10:ℝ) := lit_of (r57 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (-3/10:ℝ) := lit_of (r58 E) (by norm_num)
theorem n64 (E : Eqs s u f) : f 64 = (6/5:ℝ) := lit_of (r64 E) (by norm_num)
theorem n65 (E : Eqs s u f) : f 65 = (-6/5:ℝ) := lit_of (r65 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (1/1000:ℝ) := lit_of (r75 E) (by norm_num)
theorem n85 (E : Eqs s u f) : f 85 = (1/5:ℝ) := lit_of (r85 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (30:ℝ) := lit_of (r89 E) (by norm_num)
theorem n93 (E : Eqs s u f) : f 93 = (1/50000:ℝ) := lit_of (r93 E) (by norm_num)
theorem n97 (E : Eqs s u f) : f 97 = (3/5000:ℝ) := lit_of (r97 E) (by norm_num)
theorem n101 (E : Eqs s u f) : f 101 = (500000:ℝ) := lit_of (r101 E) (by norm_num)
theorem n105 (E : Eqs s u f) : f 105 = (50000000:ℝ) := lit_of (r105 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (1/25:ℝ) := lit_of (r109 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (9/20:ℝ) := lit_of (r113 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (5:ℝ) := lit_of (r117 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (2000:ℝ) := lit_of (r121 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (300:ℝ) := lit_of (r128 E) (by norm_num)
theorem n132 (E : Eqs s u f) : f 132 = (1/2:ℝ) := lit_of (r132 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (5000:ℝ) := lit_of (r136 E) (by norm_num)
theorem n140 (E : Eqs s u f) : f 140 = (500:ℝ) := lit_of (r140 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (100000:ℝ) := lit_of (r144 E) (by norm_num)
theorem n148 (E : Eqs s u f) : f 148 = (1/100000:ℝ) := lit_of (r148 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (1/20:ℝ) := lit_of (r152 E) (by norm_num)
theorem n156 (E : Eqs s u f) : f 156 = (1500:ℝ) := lit_of (r156 E) (by norm_num)
theorem n157 (E : Eqs s u f) : f 157 = (-1500:ℝ) := lit_of (r157 E) (by norm_num)
theorem n219 (E : Eqs s u f) : f 219 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r219 E) (by norm_num)
theorem n229 (E : Eqs s u f) : f 229 = (1/20000:ℝ) := lit_of (r229 E) (by norm_num)
theorem n242 (E : Eqs s u f) : f 242 = (-5404319552844595/18014398509481984:ℝ) := lit_of (r242 E) (by norm_num)
theorem n243 (E : Eqs s u f) : f 243 = (5404319552844595/18014398509481984:ℝ) := lit_of (r243 E) (by norm_num)
theorem n244 (E : Eqs s u f) : f 244 = (-5404319552844595/4503599627370496:ℝ) := lit_of (r244 E) (by norm_num)
theorem n245 (E : Eqs s u f) : f 245 = (5404319552844595/4503599627370496:ℝ) := lit_of (r245 E) (by norm_num)
theorem n246 (E : Eqs s u f) : f 246 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r246 E) (by norm_num)
theorem n247 (E : Eqs s u f) : f 247 = (3602879701896397/18014398509481984:ℝ) := lit_of (r247 E) (by norm_num)
theorem n248 (E : Eqs s u f) : f 248 = (5902958103587057/295147905179352825856:ℝ) := lit_of (r248 E) (by norm_num)
theorem n249 (E : Eqs s u f) : f 249 = (5534023222112865/9223372036854775808:ℝ) := lit_of (r249 E) (by norm_num)
theorem n250 (E : Eqs s u f) : f 250 = (5764607523034235/144115188075855872:ℝ) := lit_of (r250 E) (by norm_num)
theorem n251 (E : Eqs s u f) : f 251 = (8106479329266893/18014398509481984:ℝ) := lit_of (r251 E) (by norm_num)
theorem n252 (E : Eqs s u f) : f 252 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r252 E) (by norm_num)
theorem n253 (E : Eqs s u f) : f 253 = (3602879701896397/72057594037927936:ℝ) := lit_of (r253 E) (by norm_num)
def P60 (f : ℕ → ℝ) : Prop := (f 19 < f 59)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n56 E) (n19 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n56 E) (b60 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 62) ∧ P61 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n19 E) (b61 E)
def P67 (f : ℕ → ℝ) : Prop := (f 19 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n56 E) (n19 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n56 E) (b67 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 69) ∧ P68 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n19 E) (b68 E)
def P71 (f : ℕ → ℝ) : Prop := P63 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n19 E) rfl).trans (says_pos (b63 E))) (b70 E) (n19 E)
def P73 (f : ℕ → ℝ) : Prop := (f 19 < f 72)
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_if (r73 E) (n56 E) (n19 E) Iff.rfl
def P74 (f : ℕ → ℝ) : Prop := ¬P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_not (r74 E) (n56 E) (b73 E)
def P77 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 76) ∧ P74 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and_not (r77 E) Iff.rfl (n19 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := P71 f ∧ P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and (r78 E) ((gt_zero (n19 E) rfl).trans (says_pos (b71 E))) (b77 E) (n19 E)
def P80 (f : ℕ → ℝ) : Prop := (f 19 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n56 E) (n19 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n56 E) (b80 E)
def P83 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 82) ∧ P81 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_and_not (r83 E) Iff.rfl (n19 E) (b81 E)
def P84 (f : ℕ → ℝ) : Prop := P78 f ∧ P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and (r84 E) ((gt_zero (n19 E) rfl).trans (says_pos (b78 E))) (b83 E) (n19 E)
def P87 (f : ℕ → ℝ) : Prop := (f 19 < f 86)
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_if (r87 E) (n56 E) (n19 E) Iff.rfl
def P88 (f : ℕ → ℝ) : Prop := ¬P87 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_not (r88 E) (n56 E) (b87 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 90) ∧ P88 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n19 E) (b88 E)
def P92 (f : ℕ → ℝ) : Prop := P84 f ∧ P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and (r92 E) ((gt_zero (n19 E) rfl).trans (says_pos (b84 E))) (b91 E) (n19 E)
def P95 (f : ℕ → ℝ) : Prop := (f 19 < f 94)
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_if (r95 E) (n56 E) (n19 E) Iff.rfl
def P96 (f : ℕ → ℝ) : Prop := ¬P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_not (r96 E) (n56 E) (b95 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 98) ∧ P96 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n19 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := P92 f ∧ P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and (r100 E) ((gt_zero (n19 E) rfl).trans (says_pos (b92 E))) (b99 E) (n19 E)
def P103 (f : ℕ → ℝ) : Prop := (f 19 < f 102)
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_if (r103 E) (n56 E) (n19 E) Iff.rfl
def P104 (f : ℕ → ℝ) : Prop := ¬P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_not (r104 E) (n56 E) (b103 E)
def P107 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 106) ∧ P104 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and_not (r107 E) Iff.rfl (n19 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := P100 f ∧ P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and (r108 E) ((gt_zero (n19 E) rfl).trans (says_pos (b100 E))) (b107 E) (n19 E)
def P111 (f : ℕ → ℝ) : Prop := (f 19 < f 110)
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_if (r111 E) (n56 E) (n19 E) Iff.rfl
def P112 (f : ℕ → ℝ) : Prop := ¬P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_not (r112 E) (n56 E) (b111 E)
def P115 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 114) ∧ P112 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and_not (r115 E) Iff.rfl (n19 E) (b112 E)
def P116 (f : ℕ → ℝ) : Prop := P108 f ∧ P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and (r116 E) ((gt_zero (n19 E) rfl).trans (says_pos (b108 E))) (b115 E) (n19 E)
def P119 (f : ℕ → ℝ) : Prop := (f 19 < f 118)
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_if (r119 E) (n56 E) (n19 E) Iff.rfl
def P120 (f : ℕ → ℝ) : Prop := ¬P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_not (r120 E) (n56 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 122) ∧ P120 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and_not (r123 E) Iff.rfl (n19 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := P116 f ∧ P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and (r124 E) ((gt_zero (n19 E) rfl).trans (says_pos (b116 E))) (b123 E) (n19 E)
def P126 (f : ℕ → ℝ) : Prop := (f 19 < f 125)
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_if (r126 E) (n56 E) (n19 E) Iff.rfl
def P127 (f : ℕ → ℝ) : Prop := ¬P126 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_not (r127 E) (n56 E) (b126 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 129) ∧ P127 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n19 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := P124 f ∧ P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and (r131 E) ((gt_zero (n19 E) rfl).trans (says_pos (b124 E))) (b130 E) (n19 E)
def P134 (f : ℕ → ℝ) : Prop := (f 19 < f 133)
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_if (r134 E) (n56 E) (n19 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_not (r135 E) (n56 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 137) ∧ P135 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n19 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := P131 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n19 E) rfl).trans (says_pos (b131 E))) (b138 E) (n19 E)
def P142 (f : ℕ → ℝ) : Prop := (f 19 < f 141)
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_if (r142 E) (n56 E) (n19 E) Iff.rfl
def P143 (f : ℕ → ℝ) : Prop := ¬P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_not (r143 E) (n56 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 145) ∧ P143 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n19 E) (b143 E)
def P147 (f : ℕ → ℝ) : Prop := P139 f ∧ P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and (r147 E) ((gt_zero (n19 E) rfl).trans (says_pos (b139 E))) (b146 E) (n19 E)
def P150 (f : ℕ → ℝ) : Prop := (f 19 < f 149)
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_if (r150 E) (n56 E) (n19 E) Iff.rfl
def P151 (f : ℕ → ℝ) : Prop := ¬P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_not (r151 E) (n56 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 153) ∧ P151 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and_not (r154 E) Iff.rfl (n19 E) (b151 E)
def P155 (f : ℕ → ℝ) : Prop := P147 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n19 E) rfl).trans (says_pos (b147 E))) (b154 E) (n19 E)
def P159 (f : ℕ → ℝ) : Prop := (f 19 < f 158)
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_if (r159 E) (n56 E) (n19 E) Iff.rfl
def P160 (f : ℕ → ℝ) : Prop := ¬P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_not (r160 E) (n56 E) (b159 E)
def P162 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 161) ∧ P160 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_and_not (r162 E) Iff.rfl (n19 E) (b160 E)
def P163 (f : ℕ → ℝ) : Prop := P155 f ∧ P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_and (r163 E) ((gt_zero (n19 E) rfl).trans (says_pos (b155 E))) (b162 E) (n19 E)
def P165 (f : ℕ → ℝ) : Prop := (f 19 < f 164)
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_if (r165 E) (n56 E) (n19 E) Iff.rfl
def P166 (f : ℕ → ℝ) : Prop := ¬P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_not (r166 E) (n56 E) (b165 E)
def P168 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 167) ∧ P166 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and_not (r168 E) Iff.rfl (n19 E) (b166 E)
def P169 (f : ℕ → ℝ) : Prop := P163 f ∧ P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and (r169 E) ((gt_zero (n19 E) rfl).trans (says_pos (b163 E))) (b168 E) (n19 E)
def P171 (f : ℕ → ℝ) : Prop := (f 19 < f 170)
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_if (r171 E) (n56 E) (n19 E) Iff.rfl
def P172 (f : ℕ → ℝ) : Prop := ¬P171 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_not (r172 E) (n56 E) (b171 E)
def P173 (f : ℕ → ℝ) : Prop := P169 f ∧ P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_and (r173 E) ((gt_zero (n19 E) rfl).trans (says_pos (b169 E))) (b172 E) (n19 E)
def P176 (f : ℕ → ℝ) : Prop := (f 19 < f 175)
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_if (r176 E) (n56 E) (n19 E) Iff.rfl
def P177 (f : ℕ → ℝ) : Prop := ¬P176 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_not (r177 E) (n56 E) (b176 E)
def P178 (f : ℕ → ℝ) : Prop := P173 f ∧ P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_and (r178 E) ((gt_zero (n19 E) rfl).trans (says_pos (b173 E))) (b177 E) (n19 E)
def P180 (f : ℕ → ℝ) : Prop := (f 19 < f 179)
theorem b180 (E : Eqs s u f) : Says (f 180) (P180 f) := says_if (r180 E) (n56 E) (n19 E) Iff.rfl
def P181 (f : ℕ → ℝ) : Prop := ¬P180 f
theorem b181 (E : Eqs s u f) : Says (f 181) (P181 f) := says_not (r181 E) (n56 E) (b180 E)
def P182 (f : ℕ → ℝ) : Prop := P178 f ∧ P181 f
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_and (r182 E) ((gt_zero (n19 E) rfl).trans (says_pos (b178 E))) (b181 E) (n19 E)
def P185 (f : ℕ → ℝ) : Prop := (f 19 < f 184)
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_if (r185 E) (n56 E) (n19 E) Iff.rfl
def P186 (f : ℕ → ℝ) : Prop := ¬P185 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_not (r186 E) (n56 E) (b185 E)
def P187 (f : ℕ → ℝ) : Prop := P182 f ∧ P186 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_and (r187 E) ((gt_zero (n19 E) rfl).trans (says_pos (b182 E))) (b186 E) (n19 E)
def P221 (f : ℕ → ℝ) : Prop := (f 19 < f 220)
theorem b221 (E : Eqs s u f) : Says (f 221) (P221 f) := says_if (r221 E) (n56 E) (n19 E) Iff.rfl
def P223 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 222) ∧ P221 f
theorem b223 (E : Eqs s u f) : Says (f 223) (P223 f) := says_and_not (r223 E) Iff.rfl (n19 E) (b221 E)
def P224 (f : ℕ → ℝ) : Prop := ¬(f 19 < f 7) ∧ P223 f
theorem b224 (E : Eqs s u f) : Says (f 224) (P224 f) := says_and_not (r224 E) Iff.rfl (n19 E) (b223 E)
def P225 (f : ℕ → ℝ) : Prop := P224 f ∧ P187 f
theorem b225 (E : Eqs s u f) : Says (f 225) (P225 f) := says_and (r225 E) ((gt_zero (n19 E) rfl).trans (says_pos (b224 E))) (b187 E) (n19 E)
def P241 (f : ℕ → ℝ) : Prop := ¬P225 f
theorem b241 (E : Eqs s u f) : Says (f 241) (P241 f) := says_unless (r241 E) (n19 E) (n56 E) ((gt_zero (n19 E) rfl).trans (says_pos (b225 E)))
noncomputable def p59 (s u : ℕ → ℝ) : ℝ := ((-3/10:ℝ) - (s 0))
theorem t59 (E : Eqs s u f) : f 59 = (p59 s u) := (sub_of (r59 E) (n58 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 19 < f 59) ↔ ((-3/10:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (t59 E)))
theorem g1 (E : Eqs s u f) : ¬(f 19 < f 62) ↔ ((s 0) ≤ (3/10:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r62 E) (l0 E) (n57 E))))
noncomputable def p66 (s u : ℕ → ℝ) : ℝ := ((-6/5:ℝ) - (s 1))
theorem t66 (E : Eqs s u f) : f 66 = (p66 s u) := (sub_of (r66 E) (n65 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 19 < f 66) ↔ ((-6/5:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (t66 E)))
theorem g3 (E : Eqs s u f) : ¬(f 19 < f 69) ↔ ((s 1) ≤ (6/5:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r69 E) (l1 E) (n64 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 19 < f 72) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r72 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 19 < f 76) ↔ ((s 2) ≤ (1/1000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r76 E) (l2 E) (n75 E))))
theorem g6 (E : Eqs s u f) : ¬(f 19 < f 79) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r79 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 19 < f 82) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r82 E) (l3 E) (n56 E))))
theorem g8 (E : Eqs s u f) : ¬(f 19 < f 86) ↔ ((1/5:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r86 E) (n85 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 19 < f 90) ↔ ((u 0) ≤ (30:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r90 E) (l8 E) (n89 E))))
theorem g10 (E : Eqs s u f) : ¬(f 19 < f 94) ↔ ((1/50000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r94 E) (n93 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 19 < f 98) ↔ ((u 1) ≤ (3/5000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r98 E) (l9 E) (n97 E))))
theorem g12 (E : Eqs s u f) : ¬(f 19 < f 102) ↔ ((500000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r102 E) (n101 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 19 < f 106) ↔ ((u 2) ≤ (50000000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r106 E) (l10 E) (n105 E))))
theorem g14 (E : Eqs s u f) : ¬(f 19 < f 110) ↔ ((1/25:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r110 E) (n109 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 19 < f 114) ↔ ((u 3) ≤ (9/20:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r114 E) (l11 E) (n113 E))))
theorem g16 (E : Eqs s u f) : ¬(f 19 < f 118) ↔ ((5:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r118 E) (n117 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 19 < f 122) ↔ ((u 4) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r122 E) (l12 E) (n121 E))))
theorem g18 (E : Eqs s u f) : ¬(f 19 < f 125) ↔ ((1:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r125 E) (n56 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 19 < f 129) ↔ ((u 5) ≤ (300:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r129 E) (l13 E) (n128 E))))
theorem g20 (E : Eqs s u f) : ¬(f 19 < f 133) ↔ ((1/2:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r133 E) (n132 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 19 < f 137) ↔ ((u 6) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r137 E) (l14 E) (n136 E))))
theorem g22 (E : Eqs s u f) : ¬(f 19 < f 141) ↔ ((500:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r141 E) (n140 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 19 < f 145) ↔ ((u 7) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r145 E) (l15 E) (n144 E))))
theorem g24 (E : Eqs s u f) : ¬(f 19 < f 149) ↔ ((1/100000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r149 E) (n148 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 19 < f 153) ↔ ((u 8) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r153 E) (l16 E) (n152 E))))
theorem g26 (E : Eqs s u f) : ¬(f 19 < f 158) ↔ ((-1500:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r158 E) (n157 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 19 < f 161) ↔ ((u 9) ≤ (1500:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r161 E) (l17 E) (n156 E))))
theorem g28 (E : Eqs s u f) : ¬(f 19 < f 164) ↔ ((0:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r164 E) (l18 E)).trans (e0 (u 10)))))
theorem g29 (E : Eqs s u f) : ¬(f 19 < f 167) ↔ ((u 10) ≤ (1/1000:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r167 E) (l18 E) (n75 E))))
theorem g30 (E : Eqs s u f) : ¬(f 19 < f 222) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((neg_of (r222 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 19 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem e2 (x0 x1 x2 x3 : ℝ) : ((x0 - x1) * ((x2 + x3)⁻¹)) = ((x0 - x1) / (x2 + x3)) := by field_identity
theorem t23 (E : Eqs s u f) : f 23 = (c0 s u) := ((mul_of (r23 E) (sub_of (r20 E) (l18 E) (l2 E)) (rcp_of (r22 E) (add_of (r21 E) (l14 E) (l16 E)))).trans (e2 (u 10) (s 2) (u 6) (u 8)))
theorem t25 (E : Eqs s u f) : f 25 = (c1 s u) := (add_of (r25 E) (l2 E) (mul_of (r24 E) (l16 E) (t23 E)))
theorem t27 (E : Eqs s u f) : f 27 = (c2 s u) := ((max_of (r27 E) (sub_of (r26 E) (t25 E) (l9 E)) (n19 E)).trans (max_comm _ _))
theorem t29 (E : Eqs s u f) : f 29 = (c3 s u) := (add_of (r29 E) (l12 E) (mul_of (r28 E) (l10 E) (t27 E)))
theorem t30 (E : Eqs s u f) : f 30 = (c4 s u) := (mul_of (r30 E) (l11 E) (t29 E))
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := (-(c4 s u))
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (neg_of (r31 E) (t30 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x2 * x3)) := by field_identity
theorem t34 (E : Eqs s u f) : f 34 = (c5 s u) := ((add_of (r34 E) (mul_of (r32 E) (l1 E) (l8 E)) (mul_of (r33 E) (l16 E) (l17 E))).trans (e3 (s 1) (u 0) (u 8) (u 9)))
theorem e4 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) * ((x2 + (x3 * (x4 + x0)))⁻¹)) = ((x0 * x1) / (x2 + (x3 * (x4 + x0)))) := by field_identity
theorem t40 (E : Eqs s u f) : f 40 = (c6 s u) := ((mul_of (r40 E) (mul_of (r35 E) (l15 E) (t34 E)) (rcp_of (r39 E) (add_of (r38 E) (l8 E) (mul_of (r37 E) (l16 E) (add_of (r36 E) (l13 E) (l15 E)))))).trans (e4 (u 7) (c5 s u) (u 0) (u 8) (u 5)))
theorem t42 (E : Eqs s u f) : f 42 = (max (-(c4 s u)) (c6 s u)) := ((max_sel (r42 E) (n19 E) (sub_of (r41 E) (t31 E) (t40 E)) (t31 E) (t40 E)))
theorem t44 (E : Eqs s u f) : f 44 = (c7 s u) := ((min_sel (r44 E) (n19 E) (sub_of (r43 E) (t30 E) (t42 E)) (t42 E) (t30 E)))
theorem e5 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 - x1) - (x2 * x3)) * ((x4 + (x3 * x5))⁻¹)) = (((x0 - x1) - (x3 * x2)) / (x4 + (x5 * x3))) := by field_identity
theorem t51 (E : Eqs s u f) : f 51 = (c8 s u) := ((mul_of (r51 E) (sub_of (r47 E) (sub_of (r45 E) (l17 E) (t44 E)) (mul_of (r46 E) (l1 E) (l13 E))) (rcp_of (r50 E) (add_of (r49 E) (l8 E) (mul_of (r48 E) (l13 E) (l16 E))))).trans (e5 (u 9) (c7 s u) (s 1) (u 5) (u 0) (u 8)))
noncomputable def p52 (s u : ℕ → ℝ) : ℝ := ((u 8) * (c8 s u))
theorem t52 (E : Eqs s u f) : f 52 = (p52 s u) := (mul_of (r52 E) (l16 E) (t51 E))
theorem t53 (E : Eqs s u f) : f 53 = (c9 s u) := (add_of (r53 E) (l1 E) (t52 E))
noncomputable def p54 (s u : ℕ → ℝ) : ℝ := ((u 8) * (c9 s u))
theorem t54 (E : Eqs s u f) : f 54 = (p54 s u) := (mul_of (r54 E) (l16 E) (t53 E))
theorem g32 (E : Eqs s u f) : ¬(f 19 < f 170) ↔ (((-3/10:ℝ) - (s 0)) ≤ ((u 8) * (c10 s u))) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r170 E) (t59 E) (t54 E))))
theorem g33 (E : Eqs s u f) : ¬(f 19 < f 175) ↔ (((u 8) * (c10 s u)) ≤ ((3/10:ℝ) - (s 0))) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r175 E) (t54 E) (sub_of (r174 E) (n57 E) (l0 E)))))
theorem g34 (E : Eqs s u f) : ¬(f 19 < f 179) ↔ (((-6/5:ℝ) - (s 1)) ≤ ((u 8) * (c8 s u))) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r179 E) (t66 E) (t52 E))))
theorem g35 (E : Eqs s u f) : ¬(f 19 < f 184) ↔ (((u 8) * (c8 s u)) ≤ ((6/5:ℝ) - (s 1))) := ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r184 E) (t52 E) (sub_of (r183 E) (n64 E) (l1 E)))))
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (3/10:ℝ) := abs_le_of (r188 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (6/5:ℝ) := abs_le_of (r189 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (3/2:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (1/1000:ℝ) := abs_le_of (r191 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (1501/1000:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (1:ℝ) := abs_le_of (r193 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (2501/1000:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (0:ℝ) := abs_le_of (r195 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (2501/1000:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (30:ℝ) := abs_le_of (r197 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (32501/1000:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (3/5000:ℝ) := abs_le_of (r199 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (40627/1250:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (50000000:ℝ) := abs_le_of (r201 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (62500040627/1250:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (9/20:ℝ) := abs_le_of (r203 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (125000082379/2500:ℝ) := add_bound (r204 E) (m202 E h) (m203 E h) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (2000:ℝ) := abs_le_of (r205 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (125005082379/2500:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (300:ℝ) := abs_le_of (r207 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (125005832379/2500:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (5000:ℝ) := abs_le_of (r209 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (125018332379/2500:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (100000:ℝ) := abs_le_of (r211 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (125268332379/2500:ℝ) := add_bound (r212 E) (m210 E h) (m211 E h) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (1/20:ℝ) := abs_le_of (r213 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (31317083126/625:ℝ) := add_bound (r214 E) (m212 E h) (m213 E h) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (1500:ℝ) := abs_le_of (r215 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (31318020626/625:ℝ) := add_bound (r216 E) (m214 E h) (m215 E h) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (1/1000:ℝ) := abs_le_of (r217 E) (l18 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (250544165013/5000:ℝ) := add_bound (r218 E) (m216 E h) (m217 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P225 f) : Valid s u := by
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
  have q68 := q17.1
  have q69 := q17.2
  have q70 := q15.1
  have q71 := q15.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q45) (And.intro ((g3 E).1 q44) (And.intro ((g4 E).1 q47) (And.intro ((g5 E).1 q46) (And.intro ((g6 E).1 q49) ((g7 E).1 q48)))))))) (And.intro (And.intro ((g8 E).1 q51) (And.intro ((g9 E).1 q50) (And.intro ((g10 E).1 q53) (And.intro ((g11 E).1 q52) (And.intro ((g12 E).1 q55) (And.intro ((g13 E).1 q54) (And.intro ((g14 E).1 q57) ((g15 E).1 q56)))))))) (And.intro (And.intro ((g16 E).1 q59) (And.intro ((g17 E).1 q58) (And.intro ((g18 E).1 q61) (And.intro ((g19 E).1 q60) (And.intro ((g20 E).1 q63) (And.intro ((g21 E).1 q62) (And.intro ((g22 E).1 q65) ((g23 E).1 q64)))))))) (And.intro ((g24 E).1 q67) (And.intro ((g25 E).1 q66) (And.intro ((g26 E).1 q69) (And.intro ((g27 E).1 q68) (And.intro ((g28 E).1 q71) ((g29 E).1 q70))))))))) (And.intro ((g30 E).1 q4) (And.intro ((g31 E).1 q2) (And.intro ((g32 E).1 q13) (And.intro ((g33 E).1 q11) (And.intro ((g34 E).1 q9) ((g35 E).1 q7)))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P225 f := by
  have v63 : P63 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v70 : P70 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v71 : P71 f := And.intro v63 v70
  have v77 : P77 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v78 : P78 f := And.intro v71 v77
  have v83 : P83 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v84 : P84 f := And.intro v78 v83
  have v91 : P91 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v92 : P92 f := And.intro v84 v91
  have v99 : P99 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v100 : P100 f := And.intro v92 v99
  have v107 : P107 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v108 : P108 f := And.intro v100 v107
  have v115 : P115 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v116 : P116 f := And.intro v108 v115
  have v123 : P123 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v124 : P124 f := And.intro v116 v123
  have v130 : P130 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v131 : P131 f := And.intro v124 v130
  have v138 : P138 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v139 : P139 f := And.intro v131 v138
  have v146 : P146 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v147 : P147 f := And.intro v139 v146
  have v154 : P154 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v155 : P155 f := And.intro v147 v154
  have v162 : P162 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v163 : P163 f := And.intro v155 v162
  have v168 : P168 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v169 : P169 f := And.intro v163 v168
  have v173 : P173 f := And.intro v169 ((g32 E).2 h.2.2.2.1)
  have v178 : P178 f := And.intro v173 ((g33 E).2 h.2.2.2.2.1)
  have v182 : P182 f := And.intro v178 ((g34 E).2 h.2.2.2.2.2.1)
  have v187 : P187 f := And.intro v182 ((g35 E).2 h.2.2.2.2.2.2)
  have v223 : P223 f := And.intro ((g30 E).2 h.2.1) ((gt_zero (n19 E) rfl).2 (fits (r220 E) (n219 E) (m218 E h) (by norm_num)))
  have v224 : P224 f := And.intro ((g31 E).2 h.2.2.1) v223
  have v225 : P225 f := And.intro v224 v187
  exact v225
theorem valid (E : Eqs s u f) : f 19 < f 225 ↔ Valid s u :=
  ((gt_zero (n19 E) rfl).trans (says_pos (b225 E))).trans ⟨back E, forth E⟩
theorem t55 (E : Eqs s u f) : f 55 = (c11 s u) := (add_of (r55 E) (l0 E) (t54 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 226 = (c11 s u) := (pick_yes (r226 E) (valid E) h).trans (t55 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 226 = (s 0) := (pick_no (r226 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 227 = (c12 s u) := (pick_yes (r227 E) (valid E) h).trans (t53 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 227 = (s 1) := (pick_no (r227 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 228 = (c13 s u) := (pick_yes (r228 E) (valid E) h).trans (t25 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 228 = (s 2) := (pick_no (r228 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t232 (E : Eqs s u f) : f 232 = (c17 s u) := (unless_of (r232 E) ((not_congr (gt_zero (n19 E) rfl)).trans (le_iff (sub_of (r231 E) (add_of (r230 E) (l9 E) (n229 E)) (t25 E)))) (l3 E) (n56 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 233 = (c17 s u) := (pick_yes (r233 E) (valid E) h).trans (t232 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 233 = (s 3) := (pick_no (r233 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 234 = (c14 s u) := (pick_yes (r234 E) (valid E) h).trans (t29 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 234 = (s 4) := (pick_no (r234 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 235 = (c15 s u) := (pick_yes (r235 E) (valid E) h).trans (t44 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 235 = (s 5) := (pick_no (r235 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e6 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t239 (E : Eqs s u f) : f 239 = (c16 s u) := ((add_of (r239 E) (mul_of (r236 E) (t44 E) (t53 E)) (mul_of (r238 E) (l13 E) (mul_of (r237 E) (t53 E) (t53 E)))).trans (e6 (c7 s u) (c9 s u) (u 5)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 240 = (c16 s u) := (pick_yes (r240 E) (valid E) h).trans (t239 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 240 = (s 6) := (pick_no (r240 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 241 = (0:ℝ) := (pick_yes (r241 E) (valid E) h).trans (n19 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 241 = (1:ℝ) := (pick_no (r241 E) (valid E) h).trans (n56 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 28940957563144708698957079487222246036663122274275083190525300451244192038912 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1669359897629967616085781574188255531311611982643712248174050734706786304 k = true → prog.defR s u k := closed_sound (C := 1669359897629967616085781574188255531311611982643712248174050734706786304) (K := []) (N := [21, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r21 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1)))) (And.intro (ne_of (add_of (r38 (eqs s u)) (l8 (eqs s u)) (mul_of (r37 (eqs s u)) (l16 (eqs s u)) (add_of (r36 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1)))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (l13 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.1))))) trivial))) trivial
theorem d173 (s u : ℕ → ℝ) : prog.defR s u 173 := (defR_ite (k := 154) (c := .gt) (a := 169) (b := 19) (x := 172) (y := 19) wf (by decide +kernel) (by decide +kernel) (dU s u 169 (by decide +kernel) (by decide +kernel)) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 10476043736387912117684012880910317657671243979554816) (K := []) (N := [21, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r21 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.2.2))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (l8 (eqs s u)) (mul_of (r37 (eqs s u)) (l16 (eqs s u)) (add_of (r36 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.1.2.2))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (l13 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b169 (eqs s u)))).1 t0).1.1.2.2)))))) trivial))) trivial 172 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 19 (by decide +kernel) (by decide +kernel))))
theorem d178 (s u : ℕ → ℝ) : prog.defR s u 178 := (defR_ite (k := 159) (c := .gt) (a := 173) (b := 19) (x := 177) (y := 19) wf (by decide +kernel) (by decide +kernel) (d173 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 359178642390442701177737584488353715162843560894005248) (K := []) (N := [21, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r21 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.2.2))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (l8 (eqs s u)) (mul_of (r37 (eqs s u)) (l16 (eqs s u)) (add_of (r36 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (l13 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b173 (eqs s u)))).1 t0).1.1.1.2.2)))))) trivial))) trivial 177 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 19 (by decide +kernel) (by decide +kernel))))
theorem d182 (s u : ℕ → ℝ) : prog.defR s u 182 := (defR_ite (k := 163) (c := .gt) (a := 178) (b := 19) (x := 181) (y := 19) wf (by decide +kernel) (by decide +kernel) (d178 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 5363734393030611004254214595026082253427116163192061952) (K := []) (N := [21, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r21 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.2.2))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (l8 (eqs s u)) (mul_of (r37 (eqs s u)) (l16 (eqs s u)) (add_of (r36 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (l13 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.1.1.1.2.2)))))) trivial))) trivial 181 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 19 (by decide +kernel) (by decide +kernel))))
theorem d187 (s u : ℕ → ℝ) : prog.defR s u 187 := (defR_ite (k := 168) (c := .gt) (a := 182) (b := 19) (x := 186) (y := 19) wf (by decide +kernel) (by decide +kernel) (d182 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 183899464903906663003001643258037102052776503529033957376) (K := []) (N := [21, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r21 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (l8 (eqs s u)) (mul_of (r37 (eqs s u)) (l16 (eqs s u)) (add_of (r36 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l8 (eqs s u)) (mul_of (r48 (eqs s u)) (l13 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n19 (eqs s u)) rfl).trans (says_pos (b182 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))) trivial))) trivial 186 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 19 (by decide +kernel) (by decide +kernel))))
theorem d225 (s u : ℕ → ℝ) : prog.defR s u 225 := (defR_ite (k := 206) (c := .gt) (a := 224) (b := 19) (x := 187) (y := 19) wf (by decide +kernel) (by decide +kernel) (dU s u 224 (by decide +kernel) (by decide +kernel)) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t0 => (d187 s u)) (fun t0 => (dU s u 19 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 55 := dV h 55 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 207) (c := .gt) (a := 225) (b := 19) (x := 55) (y := 0) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 53 := dV h 53 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 208) (c := .gt) (a := 225) (b := 19) (x := 53) (y := 1) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 25 := dV h 25 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 209) (c := .gt) (a := 225) (b := 19) (x := 25) (y := 2) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 232 := dV h 232 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 214) (c := .gt) (a := 225) (b := 19) (x := 232) (y := 3) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 29 := dV h 29 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 215) (c := .gt) (a := 225) (b := 19) (x := 29) (y := 4) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 216) (c := .gt) (a := 225) (b := 19) (x := 44) (y := 5) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 239 := dV h 239 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 221) (c := .gt) (a := 225) (b := 19) (x := 239) (y := 6) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 19 := dV h 19 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 222) (c := .gt) (a := 225) (b := 19) (x := 19) (y := 56) wf (by decide +kernel) (by decide +kernel) (d225 s u) (dU s u 19 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 56 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 11 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 11 7 Valid next := judged

#print axioms verdict
