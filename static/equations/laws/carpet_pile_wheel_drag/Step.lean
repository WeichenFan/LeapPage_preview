import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract carpet_pile_wheel_drag, SHA-256 2cfceb63e4123d2847275eefcf3e713e17636fd524e8f7a1b7a42e3604636e86. `s j` are the states, `u k` the inputs:
(s 0) s_base
(s 1) v_base
(s 2) z_pile
(s 3) carpet_bog_drag
(s 4) F_rr_lim
(s 5) F_rr
(s 6) P_diss
(s 7) invalid
(u 0) m_bot
(u 1) w_drive
(u 2) R_dw
(u 3) R_cas
(u 4) c_tile
(u 5) gamma_pile
(u 6) tau_pile
(u 7) c_tire
(u 8) c_stick
(u 9) dt
(u 10) tau_axle
(u 11) z_target
-/

/-- r_z -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 11) - (s 2)) / ((u 6) + (u 9)))
/-- z_next -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 9) * (c0 s u)))
/-- W_bot -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 0) * (981/100:ℝ))
/-- inv_R -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 1) / (u 2)) + (((1:ℝ) - (u 1)) / (u 3)))
/-- Frr_lim -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 4) * (c2 s u)) + ((((u 5) * (c1 s u)) * (c2 s u)) * (c3 s u)))
/-- F_drv -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((u 10) / (u 2))
/-- R_imp -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + ((u 9) * (c5 s u)))
/-- F_st -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((u 8) * (c6 s u)) / ((u 0) + ((u 9) * ((u 7) + (u 8)))))
/-- Frr_val -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (min (c4 s u) (max (-(c4 s u)) (c7 s u)))
/-- r_v -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((((c5 s u) - (c8 s u)) - ((u 7) * (s 1))) / ((u 0) + ((u 9) * (u 7))))
/-- v_next -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c9 s u)))
/-- r_s -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c10 s u)
/-- next.s_base -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c11 s u)))
/-- next.v_base -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c9 s u)))
/-- next.z_pile -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 9) * (c0 s u)))
/-- next.F_rr_lim -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.F_rr -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.P_diss -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (((c8 s u) * (c10 s u)) + ((u 7) * ((c10 s u) ^ 2)))
/-- next.carpet_bog_drag -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (sel ((20:ℝ) ≤ (c15 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-10:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (10:ℝ)) ∧ ((-5/2:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (5/2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (3/200:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((10:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (250:ℝ)) ∧ ((2/5:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (9/10:ℝ)) ∧ ((2/25:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (2/5:ℝ)) ∧ ((3/100:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/5:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((3/1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/25:ℝ)) ∧ ((1/20:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (4/5:ℝ)) ∧ ((1/20:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (5:ℝ)) ∧ ((1/5:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (50:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((500:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (100000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/20:ℝ)) ∧ ((-120:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (120:ℝ)) ∧ ((0:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (3/200:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((u 3) ≤ (u 2)) ∧ (((-10:ℝ) - (s 0)) ≤ ((u 9) * (c11 s u))) ∧ (((u 9) * (c11 s u)) ≤ ((10:ℝ) - (s 0))) ∧ (((-5/2:ℝ) - (s 1)) ≤ ((u 9) * (c9 s u))) ∧ (((u 9) * (c9 s u)) ≤ ((5/2:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c12 s u), (c13 s u), (c14 s u), (c18 s u), (c15 s u), (c16 s u), (c17 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 12, [
    .una .rcp 10,
    .bin .mul 18 20,
    .lit 0x40239eb851eb851f (981) 100,
    .bin .mul 8 22,
    .bin .mul 12 23,
    .bin .sub 19 2,
    .bin .add 14 17,
    .una .rcp 26,
    .bin .mul 25 27,
    .bin .mul 17 28,
    .bin .add 2 29,
    .bin .mul 13 30,
    .bin .mul 23 31,
    .bin .mul 9 20,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 34 9,
    .una .rcp 11,
    .bin .mul 35 36,
    .bin .add 33 37,
    .bin .mul 32 38,
    .bin .add 24 39,
    .una .neg 40,
    .bin .mul 1 8,
    .bin .mul 17 21,
    .bin .add 42 43,
    .bin .mul 16 44,
    .bin .add 15 16,
    .bin .mul 17 46,
    .bin .add 8 47,
    .una .rcp 48,
    .bin .mul 45 49,
    .bin .sub 41 50,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 51 52 41 50,
    .bin .sub 40 53,
    .ite .gt 54 52 53 40,
    .bin .sub 21 55,
    .bin .mul 1 15,
    .bin .sub 56 57,
    .bin .mul 15 17,
    .bin .add 8 59,
    .una .rcp 60,
    .bin .mul 58 61,
    .bin .mul 17 62,
    .bin .add 1 63,
    .bin .mul 17 64,
    .bin .add 0 65,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc024000000000000 (-10) 1,
    .bin .sub 68 0,
    .ite .gt 69 52 34 52,
    .bin .sub 34 70,
    .bin .sub 0 67,
    .ite .gt 72 52 52 71,
    .lit 0x4004000000000000 (5) 2,
    .lit 0xc004000000000000 (-5) 2,
    .bin .sub 75 1,
    .ite .gt 76 52 34 52,
    .bin .sub 34 77,
    .bin .sub 1 74,
    .ite .gt 79 52 52 78,
    .ite .gt 73 52 80 52,
    .una .neg 2,
    .ite .gt 82 52 34 52,
    .bin .sub 34 83,
    .lit 0x3f8eb851eb851eb8 (3) 200,
    .bin .sub 2 85,
    .ite .gt 86 52 52 84,
    .ite .gt 81 52 87 52,
    .una .neg 3,
    .ite .gt 89 52 34 52,
    .bin .sub 34 90,
    .bin .sub 3 34,
    .ite .gt 92 52 52 91,
    .ite .gt 88 52 93 52,
    .bin .sub 67 8,
    .ite .gt 95 52 34 52,
    .bin .sub 34 96,
    .lit 0x406f400000000000 (250) 1,
    .bin .sub 8 98,
    .ite .gt 99 52 52 97,
    .ite .gt 94 52 100 52,
    .lit 0x3fd999999999999a (2) 5,
    .bin .sub 102 9,
    .ite .gt 103 52 34 52,
    .bin .sub 34 104,
    .lit 0x3feccccccccccccd (9) 10,
    .bin .sub 9 106,
    .ite .gt 107 52 52 105,
    .ite .gt 101 52 108 52,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 110 10,
    .ite .gt 111 52 34 52,
    .bin .sub 34 112,
    .bin .sub 10 102,
    .ite .gt 114 52 52 113,
    .ite .gt 109 52 115 52,
    .lit 0x3f9eb851eb851eb8 (3) 100,
    .bin .sub 117 11,
    .ite .gt 118 52 34 52,
    .bin .sub 34 119,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 11 121,
    .ite .gt 122 52 52 120,
    .ite .gt 116 52 123 52,
    .lit 0x3f689374bc6a7efa (3) 1000,
    .bin .sub 125 12,
    .ite .gt 126 52 34 52,
    .bin .sub 34 127,
    .lit 0x3fa47ae147ae147b (1) 25,
    .bin .sub 12 129,
    .ite .gt 130 52 52 128,
    .ite .gt 124 52 131 52,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 133 13,
    .ite .gt 134 52 34 52,
    .bin .sub 34 135,
    .lit 0x3fe999999999999a (4) 5,
    .bin .sub 13 137,
    .ite .gt 138 52 52 136,
    .ite .gt 132 52 139 52,
    .bin .sub 133 14,
    .ite .gt 141 52 34 52,
    .bin .sub 34 142,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 14 144,
    .ite .gt 145 52 52 143,
    .ite .gt 140 52 146 52,
    .bin .sub 121 15,
    .ite .gt 148 52 34 52,
    .bin .sub 34 149,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 15 151,
    .ite .gt 152 52 52 150,
    .ite .gt 147 52 153 52,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 155 16,
    .ite .gt 156 52 34 52,
    .bin .sub 34 157,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 16 159,
    .ite .gt 160 52 52 158,
    .ite .gt 154 52 161 52,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 163 17,
    .ite .gt 164 52 34 52,
    .bin .sub 34 165,
    .bin .sub 17 133,
    .ite .gt 167 52 52 166,
    .ite .gt 162 52 168 52,
    .lit 0x405e000000000000 (120) 1,
    .lit 0xc05e000000000000 (-120) 1,
    .bin .sub 171 18,
    .ite .gt 172 52 34 52,
    .bin .sub 34 173,
    .bin .sub 18 170,
    .ite .gt 175 52 52 174,
    .ite .gt 169 52 176 52,
    .una .neg 19,
    .ite .gt 178 52 34 52,
    .bin .sub 34 179,
    .bin .sub 19 85,
    .ite .gt 181 52 52 180,
    .ite .gt 177 52 182 52,
    .bin .sub 11 10,
    .ite .gt 184 52 52 183,
    .bin .sub 69 65,
    .ite .gt 186 52 34 52,
    .bin .sub 34 187,
    .ite .gt 185 52 188 52,
    .bin .sub 67 0,
    .bin .sub 65 190,
    .ite .gt 191 52 34 52,
    .bin .sub 34 192,
    .ite .gt 189 52 193 52,
    .bin .sub 76 63,
    .ite .gt 195 52 34 52,
    .bin .sub 34 196,
    .ite .gt 194 52 197 52,
    .bin .sub 74 1,
    .bin .sub 63 199,
    .ite .gt 200 52 34 52,
    .bin .sub 34 201,
    .ite .gt 198 52 202 52,
    .una .abs 0,
    .una .abs 1,
    .bin .add 204 205,
    .una .abs 2,
    .bin .add 206 207,
    .una .abs 3,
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
    .una .abs 18,
    .bin .add 232 233,
    .una .abs 19,
    .bin .add 234 235,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 237 236,
    .ite .gt 238 52 34 52,
    .una .neg 7,
    .ite .gt 240 52 52 239,
    .ite .gt 7 52 52 241,
    .ite .gt 242 52 203 52,
    .ite .gt 243 52 66 0,
    .ite .gt 243 52 64 1,
    .ite .gt 243 52 30 2,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 247 40,
    .ite .gt 248 52 3 34,
    .ite .gt 243 52 249 3,
    .ite .gt 243 52 40 4,
    .ite .gt 243 52 55 5,
    .bin .mul 55 64,
    .bin .mul 64 64,
    .bin .mul 15 254,
    .bin .add 253 255,
    .ite .gt 243 52 256 6,
    .ite .gt 243 52 52 34,
    .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936,
    .lit 0x3fd999999999999a (3602879701896397) 9007199254740992,
    .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3f9eb851eb851eb8 (1080863910568919) 36028797018963968,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976,
    .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fe999999999999a (3602879701896397) 4503599627370496,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [244, 245, 246, 250, 251, 252, 257, 258], [⟨.ge, 0, 68⟩, ⟨.le, 0, 67⟩, ⟨.ge, 1, 75⟩, ⟨.le, 1, 74⟩, ⟨.ge, 2, 52⟩, ⟨.le, 2, 259⟩, ⟨.ge, 3, 52⟩, ⟨.le, 3, 34⟩, ⟨.ge, 7, 52⟩, ⟨.le, 7, 52⟩, ⟨.ge, 8, 67⟩, ⟨.le, 8, 98⟩, ⟨.ge, 9, 260⟩, ⟨.le, 9, 261⟩, ⟨.ge, 10, 262⟩, ⟨.le, 10, 260⟩, ⟨.ge, 11, 263⟩, ⟨.le, 11, 264⟩, ⟨.ge, 12, 265⟩, ⟨.le, 12, 266⟩, ⟨.ge, 13, 267⟩, ⟨.le, 13, 268⟩, ⟨.ge, 14, 267⟩, ⟨.le, 14, 144⟩, ⟨.ge, 15, 264⟩, ⟨.le, 15, 151⟩, ⟨.ge, 16, 155⟩, ⟨.le, 16, 159⟩, ⟨.ge, 17, 269⟩, ⟨.le, 17, 267⟩, ⟨.ge, 18, 171⟩, ⟨.le, 18, 170⟩, ⟨.ge, 19, 52⟩, ⟨.le, 19, 259⟩]⟩

def B0 : List Node := [.una .rcp 10, .bin .mul 18 20, .lit 0x40239eb851eb851f (981) 100, .bin .mul 8 22, .bin .mul 12 23, .bin .sub 19 2, .bin .add 14 17, .una .rcp 26, .bin .mul 25 27, .bin .mul 17 28, .bin .add 2 29, .bin .mul 13 30, .bin .mul 23 31, .bin .mul 9 20, .lit 0x3ff0000000000000 (1) 1, .bin .sub 34 9, .una .rcp 11, .bin .mul 35 36, .bin .add 33 37, .bin .mul 32 38, .bin .add 24 39, .una .neg 40, .bin .mul 1 8, .bin .mul 17 21, .bin .add 42 43]
def B1 : List Node := [.bin .mul 16 44, .bin .add 15 16, .bin .mul 17 46, .bin .add 8 47, .una .rcp 48, .bin .mul 45 49, .bin .sub 41 50, .lit 0x0000000000000000 (0) 1, .ite .gt 51 52 41 50, .bin .sub 40 53, .ite .gt 54 52 53 40, .bin .sub 21 55, .bin .mul 1 15, .bin .sub 56 57, .bin .mul 15 17, .bin .add 8 59, .una .rcp 60, .bin .mul 58 61, .bin .mul 17 62, .bin .add 1 63, .bin .mul 17 64, .bin .add 0 65, .lit 0x4024000000000000 (10) 1, .lit 0xc024000000000000 (-10) 1, .bin .sub 68 0]
def B2 : List Node := [.ite .gt 69 52 34 52, .bin .sub 34 70, .bin .sub 0 67, .ite .gt 72 52 52 71, .lit 0x4004000000000000 (5) 2, .lit 0xc004000000000000 (-5) 2, .bin .sub 75 1, .ite .gt 76 52 34 52, .bin .sub 34 77, .bin .sub 1 74, .ite .gt 79 52 52 78, .ite .gt 73 52 80 52, .una .neg 2, .ite .gt 82 52 34 52, .bin .sub 34 83, .lit 0x3f8eb851eb851eb8 (3) 200, .bin .sub 2 85, .ite .gt 86 52 52 84, .ite .gt 81 52 87 52, .una .neg 3, .ite .gt 89 52 34 52, .bin .sub 34 90, .bin .sub 3 34, .ite .gt 92 52 52 91, .ite .gt 88 52 93 52]
def B3 : List Node := [.bin .sub 67 8, .ite .gt 95 52 34 52, .bin .sub 34 96, .lit 0x406f400000000000 (250) 1, .bin .sub 8 98, .ite .gt 99 52 52 97, .ite .gt 94 52 100 52, .lit 0x3fd999999999999a (2) 5, .bin .sub 102 9, .ite .gt 103 52 34 52, .bin .sub 34 104, .lit 0x3feccccccccccccd (9) 10, .bin .sub 9 106, .ite .gt 107 52 52 105, .ite .gt 101 52 108 52, .lit 0x3fb47ae147ae147b (2) 25, .bin .sub 110 10, .ite .gt 111 52 34 52, .bin .sub 34 112, .bin .sub 10 102, .ite .gt 114 52 52 113, .ite .gt 109 52 115 52, .lit 0x3f9eb851eb851eb8 (3) 100, .bin .sub 117 11, .ite .gt 118 52 34 52]
def B4 : List Node := [.bin .sub 34 119, .lit 0x3fc999999999999a (1) 5, .bin .sub 11 121, .ite .gt 122 52 52 120, .ite .gt 116 52 123 52, .lit 0x3f689374bc6a7efa (3) 1000, .bin .sub 125 12, .ite .gt 126 52 34 52, .bin .sub 34 127, .lit 0x3fa47ae147ae147b (1) 25, .bin .sub 12 129, .ite .gt 130 52 52 128, .ite .gt 124 52 131 52, .lit 0x3fa999999999999a (1) 20, .bin .sub 133 13, .ite .gt 134 52 34 52, .bin .sub 34 135, .lit 0x3fe999999999999a (4) 5, .bin .sub 13 137, .ite .gt 138 52 52 136, .ite .gt 132 52 139 52, .bin .sub 133 14, .ite .gt 141 52 34 52, .bin .sub 34 142, .lit 0x4014000000000000 (5) 1]
def B5 : List Node := [.bin .sub 14 144, .ite .gt 145 52 52 143, .ite .gt 140 52 146 52, .bin .sub 121 15, .ite .gt 148 52 34 52, .bin .sub 34 149, .lit 0x4049000000000000 (50) 1, .bin .sub 15 151, .ite .gt 152 52 52 150, .ite .gt 147 52 153 52, .lit 0x407f400000000000 (500) 1, .bin .sub 155 16, .ite .gt 156 52 34 52, .bin .sub 34 157, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 16 159, .ite .gt 160 52 52 158, .ite .gt 154 52 161 52, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 163 17, .ite .gt 164 52 34 52, .bin .sub 34 165, .bin .sub 17 133, .ite .gt 167 52 52 166, .ite .gt 162 52 168 52]
def B6 : List Node := [.lit 0x405e000000000000 (120) 1, .lit 0xc05e000000000000 (-120) 1, .bin .sub 171 18, .ite .gt 172 52 34 52, .bin .sub 34 173, .bin .sub 18 170, .ite .gt 175 52 52 174, .ite .gt 169 52 176 52, .una .neg 19, .ite .gt 178 52 34 52, .bin .sub 34 179, .bin .sub 19 85, .ite .gt 181 52 52 180, .ite .gt 177 52 182 52, .bin .sub 11 10, .ite .gt 184 52 52 183, .bin .sub 69 65, .ite .gt 186 52 34 52, .bin .sub 34 187, .ite .gt 185 52 188 52, .bin .sub 67 0, .bin .sub 65 190, .ite .gt 191 52 34 52, .bin .sub 34 192, .ite .gt 189 52 193 52]
def B7 : List Node := [.bin .sub 76 63, .ite .gt 195 52 34 52, .bin .sub 34 196, .ite .gt 194 52 197 52, .bin .sub 74 1, .bin .sub 63 199, .ite .gt 200 52 34 52, .bin .sub 34 201, .ite .gt 198 52 202 52, .una .abs 0, .una .abs 1, .bin .add 204 205, .una .abs 2, .bin .add 206 207, .una .abs 3, .bin .add 208 209, .una .abs 7, .bin .add 210 211, .una .abs 8, .bin .add 212 213, .una .abs 9, .bin .add 214 215, .una .abs 10, .bin .add 216 217, .una .abs 11]
def B8 : List Node := [.bin .add 218 219, .una .abs 12, .bin .add 220 221, .una .abs 13, .bin .add 222 223, .una .abs 14, .bin .add 224 225, .una .abs 15, .bin .add 226 227, .una .abs 16, .bin .add 228 229, .una .abs 17, .bin .add 230 231, .una .abs 18, .bin .add 232 233, .una .abs 19, .bin .add 234 235, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 237 236, .ite .gt 238 52 34 52, .una .neg 7, .ite .gt 240 52 52 239, .ite .gt 7 52 52 241, .ite .gt 242 52 203 52, .ite .gt 243 52 66 0]
def B9 : List Node := [.ite .gt 243 52 64 1, .ite .gt 243 52 30 2, .lit 0x4034000000000000 (20) 1, .bin .sub 247 40, .ite .gt 248 52 3 34, .ite .gt 243 52 249 3, .ite .gt 243 52 40 4, .ite .gt 243 52 55 5, .bin .mul 55 64, .bin .mul 64 64, .bin .mul 15 254, .bin .add 253 255, .ite .gt 243 52 256 6, .ite .gt 243 52 52 34, .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936, .lit 0x3fd999999999999a (3602879701896397) 9007199254740992, .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3f9eb851eb851eb8 (1080863910568919) 36028797018963968, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976, .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fe999999999999a (3602879701896397) 4503599627370496, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
  input : ∀ k < 12, f (8 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 20 = (f 10)⁻¹ ∧ f 21 = f 18 * f 20 ∧ f 22 = (((981) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 23 = f 8 * f 22 ∧ f 24 = f 12 * f 23 ∧ f 25 = f 19 - f 2 ∧ f 26 = f 14 + f 17 ∧ f 27 = (f 26)⁻¹ ∧ f 28 = f 25 * f 27 ∧ f 29 = f 17 * f 28 ∧ f 30 = f 2 + f 29 ∧ f 31 = f 13 * f 30 ∧ f 32 = f 23 * f 31 ∧ f 33 = f 9 * f 20 ∧ f 34 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 35 = f 34 - f 9 ∧ f 36 = (f 11)⁻¹ ∧ f 37 = f 35 * f 36 ∧ f 38 = f 33 + f 37 ∧ f 39 = f 32 * f 38 ∧ f 40 = f 24 + f 39 ∧ f 41 = -f 40 ∧ f 42 = f 1 * f 8 ∧ f 43 = f 17 * f 21 ∧ f 44 = f 42 + f 43 ∧ True := (k0 E).1
theorem r20 (E : Eqs s u f) : f 20 = (f 10)⁻¹ := (S0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 18 * f 20 := (S0 E).2.1
theorem r22 (E : Eqs s u f) : f 22 = (((981) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 8 * f 22 := (S0 E).2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 12 * f 23 := (S0 E).2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 19 - f 2 := (S0 E).2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 14 + f 17 := (S0 E).2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (f 26)⁻¹ := (S0 E).2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 25 * f 27 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 17 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 2 + f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 13 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 23 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 9 * f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 34 - f 9 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (f 11)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 35 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 33 + f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 32 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 24 + f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = -f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 1 * f 8 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 17 * f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 42 + f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 45 = f 16 * f 44 ∧ f 46 = f 15 + f 16 ∧ f 47 = f 17 * f 46 ∧ f 48 = f 8 + f 47 ∧ f 49 = (f 48)⁻¹ ∧ f 50 = f 45 * f 49 ∧ f 51 = f 41 - f 50 ∧ f 52 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 53 = sel (f 52 < f 51) (f 41) (f 50) ∧ f 54 = f 40 - f 53 ∧ f 55 = sel (f 52 < f 54) (f 53) (f 40) ∧ f 56 = f 21 - f 55 ∧ f 57 = f 1 * f 15 ∧ f 58 = f 56 - f 57 ∧ f 59 = f 15 * f 17 ∧ f 60 = f 8 + f 59 ∧ f 61 = (f 60)⁻¹ ∧ f 62 = f 58 * f 61 ∧ f 63 = f 17 * f 62 ∧ f 64 = f 1 + f 63 ∧ f 65 = f 17 * f 64 ∧ f 66 = f 0 + f 65 ∧ f 67 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 68 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 69 = f 68 - f 0 ∧ True := (k1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 16 * f 44 := (S1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 15 + f 16 := (S1 E).2.1
theorem r47 (E : Eqs s u f) : f 47 = f 17 * f 46 := (S1 E).2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 8 + f 47 := (S1 E).2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (f 48)⁻¹ := (S1 E).2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 45 * f 49 := (S1 E).2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 41 - f 50 := (S1 E).2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 52 < f 51) (f 41) (f 50) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 40 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 52 < f 54) (f 53) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 21 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 1 * f 15 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 56 - f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 15 * f 17 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 8 + f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (f 60)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 58 * f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 17 * f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 1 + f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 17 * f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 0 + f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 68 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 70 = sel (f 52 < f 69) (f 34) (f 52) ∧ f 71 = f 34 - f 70 ∧ f 72 = f 0 - f 67 ∧ f 73 = sel (f 52 < f 72) (f 52) (f 71) ∧ f 74 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 75 = (((-5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 76 = f 75 - f 1 ∧ f 77 = sel (f 52 < f 76) (f 34) (f 52) ∧ f 78 = f 34 - f 77 ∧ f 79 = f 1 - f 74 ∧ f 80 = sel (f 52 < f 79) (f 52) (f 78) ∧ f 81 = sel (f 52 < f 73) (f 80) (f 52) ∧ f 82 = -f 2 ∧ f 83 = sel (f 52 < f 82) (f 34) (f 52) ∧ f 84 = f 34 - f 83 ∧ f 85 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 86 = f 2 - f 85 ∧ f 87 = sel (f 52 < f 86) (f 52) (f 84) ∧ f 88 = sel (f 52 < f 81) (f 87) (f 52) ∧ f 89 = -f 3 ∧ f 90 = sel (f 52 < f 89) (f 34) (f 52) ∧ f 91 = f 34 - f 90 ∧ f 92 = f 3 - f 34 ∧ f 93 = sel (f 52 < f 92) (f 52) (f 91) ∧ f 94 = sel (f 52 < f 88) (f 93) (f 52) ∧ True := (k2 E).1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 52 < f 69) (f 34) (f 52) := (S2 E).1
theorem r71 (E : Eqs s u f) : f 71 = f 34 - f 70 := (S2 E).2.1
theorem r72 (E : Eqs s u f) : f 72 = f 0 - f 67 := (S2 E).2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 52 < f 72) (f 52) (f 71) := (S2 E).2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = (((-5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 75 - f 1 := (S2 E).2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 52 < f 76) (f 34) (f 52) := (S2 E).2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 34 - f 77 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 1 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 52 < f 79) (f 52) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 52 < f 73) (f 80) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = -f 2 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 52 < f 82) (f 34) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 34 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 2 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 52 < f 86) (f 52) (f 84) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 52 < f 81) (f 87) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 52 < f 89) (f 34) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 34 - f 90 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 3 - f 34 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 52 < f 92) (f 52) (f 91) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 52 < f 88) (f 93) (f 52) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 95 = f 67 - f 8 ∧ f 96 = sel (f 52 < f 95) (f 34) (f 52) ∧ f 97 = f 34 - f 96 ∧ f 98 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 99 = f 8 - f 98 ∧ f 100 = sel (f 52 < f 99) (f 52) (f 97) ∧ f 101 = sel (f 52 < f 94) (f 100) (f 52) ∧ f 102 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 103 = f 102 - f 9 ∧ f 104 = sel (f 52 < f 103) (f 34) (f 52) ∧ f 105 = f 34 - f 104 ∧ f 106 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 107 = f 9 - f 106 ∧ f 108 = sel (f 52 < f 107) (f 52) (f 105) ∧ f 109 = sel (f 52 < f 101) (f 108) (f 52) ∧ f 110 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 111 = f 110 - f 10 ∧ f 112 = sel (f 52 < f 111) (f 34) (f 52) ∧ f 113 = f 34 - f 112 ∧ f 114 = f 10 - f 102 ∧ f 115 = sel (f 52 < f 114) (f 52) (f 113) ∧ f 116 = sel (f 52 < f 109) (f 115) (f 52) ∧ f 117 = (((3) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 118 = f 117 - f 11 ∧ f 119 = sel (f 52 < f 118) (f 34) (f 52) ∧ True := (k3 E).1
theorem r95 (E : Eqs s u f) : f 95 = f 67 - f 8 := (S3 E).1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 52 < f 95) (f 34) (f 52) := (S3 E).2.1
theorem r97 (E : Eqs s u f) : f 97 = f 34 - f 96 := (S3 E).2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 8 - f 98 := (S3 E).2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 52 < f 99) (f 52) (f 97) := (S3 E).2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 52 < f 94) (f 100) (f 52) := (S3 E).2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 102 - f 9 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 52 < f 103) (f 34) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 34 - f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 9 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 52 < f 107) (f 52) (f 105) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 52 < f 101) (f 108) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 110 - f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 52 < f 111) (f 34) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 34 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 10 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 52 < f 114) (f 52) (f 113) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 52 < f 109) (f 115) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = (((3) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 117 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 52 < f 118) (f 34) (f 52) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 120 = f 34 - f 119 ∧ f 121 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 122 = f 11 - f 121 ∧ f 123 = sel (f 52 < f 122) (f 52) (f 120) ∧ f 124 = sel (f 52 < f 116) (f 123) (f 52) ∧ f 125 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 126 = f 125 - f 12 ∧ f 127 = sel (f 52 < f 126) (f 34) (f 52) ∧ f 128 = f 34 - f 127 ∧ f 129 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 130 = f 12 - f 129 ∧ f 131 = sel (f 52 < f 130) (f 52) (f 128) ∧ f 132 = sel (f 52 < f 124) (f 131) (f 52) ∧ f 133 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 134 = f 133 - f 13 ∧ f 135 = sel (f 52 < f 134) (f 34) (f 52) ∧ f 136 = f 34 - f 135 ∧ f 137 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 138 = f 13 - f 137 ∧ f 139 = sel (f 52 < f 138) (f 52) (f 136) ∧ f 140 = sel (f 52 < f 132) (f 139) (f 52) ∧ f 141 = f 133 - f 14 ∧ f 142 = sel (f 52 < f 141) (f 34) (f 52) ∧ f 143 = f 34 - f 142 ∧ f 144 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k4 E).1
theorem r120 (E : Eqs s u f) : f 120 = f 34 - f 119 := (S4 E).1
theorem r121 (E : Eqs s u f) : f 121 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.1
theorem r122 (E : Eqs s u f) : f 122 = f 11 - f 121 := (S4 E).2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 52 < f 122) (f 52) (f 120) := (S4 E).2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 52 < f 116) (f 123) (f 52) := (S4 E).2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 125 - f 12 := (S4 E).2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 52 < f 126) (f 34) (f 52) := (S4 E).2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 34 - f 127 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 12 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 52 < f 130) (f 52) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 52 < f 124) (f 131) (f 52) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 133 - f 13 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 52 < f 134) (f 34) (f 52) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 34 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 13 - f 137 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 52 < f 138) (f 52) (f 136) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 52 < f 132) (f 139) (f 52) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 133 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 52 < f 141) (f 34) (f 52) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 34 - f 142 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 145 = f 14 - f 144 ∧ f 146 = sel (f 52 < f 145) (f 52) (f 143) ∧ f 147 = sel (f 52 < f 140) (f 146) (f 52) ∧ f 148 = f 121 - f 15 ∧ f 149 = sel (f 52 < f 148) (f 34) (f 52) ∧ f 150 = f 34 - f 149 ∧ f 151 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 152 = f 15 - f 151 ∧ f 153 = sel (f 52 < f 152) (f 52) (f 150) ∧ f 154 = sel (f 52 < f 147) (f 153) (f 52) ∧ f 155 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 156 = f 155 - f 16 ∧ f 157 = sel (f 52 < f 156) (f 34) (f 52) ∧ f 158 = f 34 - f 157 ∧ f 159 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 160 = f 16 - f 159 ∧ f 161 = sel (f 52 < f 160) (f 52) (f 158) ∧ f 162 = sel (f 52 < f 154) (f 161) (f 52) ∧ f 163 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 164 = f 163 - f 17 ∧ f 165 = sel (f 52 < f 164) (f 34) (f 52) ∧ f 166 = f 34 - f 165 ∧ f 167 = f 17 - f 133 ∧ f 168 = sel (f 52 < f 167) (f 52) (f 166) ∧ f 169 = sel (f 52 < f 162) (f 168) (f 52) ∧ True := (k5 E).1
theorem r145 (E : Eqs s u f) : f 145 = f 14 - f 144 := (S5 E).1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 52 < f 145) (f 52) (f 143) := (S5 E).2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 52 < f 140) (f 146) (f 52) := (S5 E).2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 121 - f 15 := (S5 E).2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 52 < f 148) (f 34) (f 52) := (S5 E).2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 34 - f 149 := (S5 E).2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 15 - f 151 := (S5 E).2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 52 < f 152) (f 52) (f 150) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 52 < f 147) (f 153) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 155 - f 16 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 52 < f 156) (f 34) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 34 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 16 - f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 52 < f 160) (f 52) (f 158) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 52 < f 154) (f 161) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 163 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 52 < f 164) (f 34) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 34 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 17 - f 133 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 52 < f 167) (f 52) (f 166) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 52 < f 162) (f 168) (f 52) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 170 = (((120) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 171 = (((-120) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 172 = f 171 - f 18 ∧ f 173 = sel (f 52 < f 172) (f 34) (f 52) ∧ f 174 = f 34 - f 173 ∧ f 175 = f 18 - f 170 ∧ f 176 = sel (f 52 < f 175) (f 52) (f 174) ∧ f 177 = sel (f 52 < f 169) (f 176) (f 52) ∧ f 178 = -f 19 ∧ f 179 = sel (f 52 < f 178) (f 34) (f 52) ∧ f 180 = f 34 - f 179 ∧ f 181 = f 19 - f 85 ∧ f 182 = sel (f 52 < f 181) (f 52) (f 180) ∧ f 183 = sel (f 52 < f 177) (f 182) (f 52) ∧ f 184 = f 11 - f 10 ∧ f 185 = sel (f 52 < f 184) (f 52) (f 183) ∧ f 186 = f 69 - f 65 ∧ f 187 = sel (f 52 < f 186) (f 34) (f 52) ∧ f 188 = f 34 - f 187 ∧ f 189 = sel (f 52 < f 185) (f 188) (f 52) ∧ f 190 = f 67 - f 0 ∧ f 191 = f 65 - f 190 ∧ f 192 = sel (f 52 < f 191) (f 34) (f 52) ∧ f 193 = f 34 - f 192 ∧ f 194 = sel (f 52 < f 189) (f 193) (f 52) ∧ True := (k6 E).1
theorem r170 (E : Eqs s u f) : f 170 = (((120) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).1
theorem r171 (E : Eqs s u f) : f 171 = (((-120) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.1
theorem r172 (E : Eqs s u f) : f 172 = f 171 - f 18 := (S6 E).2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 52 < f 172) (f 34) (f 52) := (S6 E).2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 34 - f 173 := (S6 E).2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 18 - f 170 := (S6 E).2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = sel (f 52 < f 175) (f 52) (f 174) := (S6 E).2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 52 < f 169) (f 176) (f 52) := (S6 E).2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = -f 19 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 52 < f 178) (f 34) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 34 - f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 19 - f 85 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 52 < f 181) (f 52) (f 180) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 52 < f 177) (f 182) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 11 - f 10 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 52 < f 184) (f 52) (f 183) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 69 - f 65 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 52 < f 186) (f 34) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 34 - f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 52 < f 185) (f 188) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 67 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 65 - f 190 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 52 < f 191) (f 34) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 34 - f 192 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 52 < f 189) (f 193) (f 52) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 195 = f 76 - f 63 ∧ f 196 = sel (f 52 < f 195) (f 34) (f 52) ∧ f 197 = f 34 - f 196 ∧ f 198 = sel (f 52 < f 194) (f 197) (f 52) ∧ f 199 = f 74 - f 1 ∧ f 200 = f 63 - f 199 ∧ f 201 = sel (f 52 < f 200) (f 34) (f 52) ∧ f 202 = f 34 - f 201 ∧ f 203 = sel (f 52 < f 198) (f 202) (f 52) ∧ f 204 = |f 0| ∧ f 205 = |f 1| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 2| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 3| ∧ f 210 = f 208 + f 209 ∧ f 211 = |f 7| ∧ f 212 = f 210 + f 211 ∧ f 213 = |f 8| ∧ f 214 = f 212 + f 213 ∧ f 215 = |f 9| ∧ f 216 = f 214 + f 215 ∧ f 217 = |f 10| ∧ f 218 = f 216 + f 217 ∧ f 219 = |f 11| ∧ True := (k7 E).1
theorem r195 (E : Eqs s u f) : f 195 = f 76 - f 63 := (S7 E).1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 52 < f 195) (f 34) (f 52) := (S7 E).2.1
theorem r197 (E : Eqs s u f) : f 197 = f 34 - f 196 := (S7 E).2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 52 < f 194) (f 197) (f 52) := (S7 E).2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 74 - f 1 := (S7 E).2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 63 - f 199 := (S7 E).2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 52 < f 200) (f 34) (f 52) := (S7 E).2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 34 - f 201 := (S7 E).2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 52 < f 198) (f 202) (f 52) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 210 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 212 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 214 + f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = f 216 + f 217 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = |f 11| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 220 = f 218 + f 219 ∧ f 221 = |f 12| ∧ f 222 = f 220 + f 221 ∧ f 223 = |f 13| ∧ f 224 = f 222 + f 223 ∧ f 225 = |f 14| ∧ f 226 = f 224 + f 225 ∧ f 227 = |f 15| ∧ f 228 = f 226 + f 227 ∧ f 229 = |f 16| ∧ f 230 = f 228 + f 229 ∧ f 231 = |f 17| ∧ f 232 = f 230 + f 231 ∧ f 233 = |f 18| ∧ f 234 = f 232 + f 233 ∧ f 235 = |f 19| ∧ f 236 = f 234 + f 235 ∧ f 237 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 238 = f 237 - f 236 ∧ f 239 = sel (f 52 < f 238) (f 34) (f 52) ∧ f 240 = -f 7 ∧ f 241 = sel (f 52 < f 240) (f 52) (f 239) ∧ f 242 = sel (f 52 < f 7) (f 52) (f 241) ∧ f 243 = sel (f 52 < f 242) (f 203) (f 52) ∧ f 244 = sel (f 52 < f 243) (f 66) (f 0) ∧ True := (k8 E).1
theorem r220 (E : Eqs s u f) : f 220 = f 218 + f 219 := (S8 E).1
theorem r221 (E : Eqs s u f) : f 221 = |f 12| := (S8 E).2.1
theorem r222 (E : Eqs s u f) : f 222 = f 220 + f 221 := (S8 E).2.2.1
theorem r223 (E : Eqs s u f) : f 223 = |f 13| := (S8 E).2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = f 222 + f 223 := (S8 E).2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = |f 14| := (S8 E).2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 224 + f 225 := (S8 E).2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = |f 15| := (S8 E).2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 226 + f 227 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = |f 16| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 228 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = |f 17| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = f 230 + f 231 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = |f 18| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = f 232 + f 233 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = |f 19| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = f 234 + f 235 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = f 237 - f 236 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = sel (f 52 < f 238) (f 34) (f 52) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = -f 7 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = sel (f 52 < f 240) (f 52) (f 239) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = sel (f 52 < f 7) (f 52) (f 241) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = sel (f 52 < f 242) (f 203) (f 52) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 52 < f 243) (f 66) (f 0) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 245 = sel (f 52 < f 243) (f 64) (f 1) ∧ f 246 = sel (f 52 < f 243) (f 30) (f 2) ∧ f 247 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 248 = f 247 - f 40 ∧ f 249 = sel (f 52 < f 248) (f 3) (f 34) ∧ f 250 = sel (f 52 < f 243) (f 249) (f 3) ∧ f 251 = sel (f 52 < f 243) (f 40) (f 4) ∧ f 252 = sel (f 52 < f 243) (f 55) (f 5) ∧ f 253 = f 55 * f 64 ∧ f 254 = f 64 * f 64 ∧ f 255 = f 15 * f 254 ∧ f 256 = f 253 + f 255 ∧ f 257 = sel (f 52 < f 243) (f 256) (f 6) ∧ f 258 = sel (f 52 < f 243) (f 52) (f 34) ∧ f 259 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 260 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 261 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 262 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 263 = (((1080863910568919) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 264 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 265 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 266 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ f 267 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 268 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 269 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a9 E
theorem r245 (E : Eqs s u f) : f 245 = sel (f 52 < f 243) (f 64) (f 1) := (S9 E).1
theorem r246 (E : Eqs s u f) : f 246 = sel (f 52 < f 243) (f 30) (f 2) := (S9 E).2.1
theorem r247 (E : Eqs s u f) : f 247 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).2.2.1
theorem r248 (E : Eqs s u f) : f 248 = f 247 - f 40 := (S9 E).2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = sel (f 52 < f 248) (f 3) (f 34) := (S9 E).2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = sel (f 52 < f 243) (f 249) (f 3) := (S9 E).2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = sel (f 52 < f 243) (f 40) (f 4) := (S9 E).2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 52 < f 243) (f 55) (f 5) := (S9 E).2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = f 55 * f 64 := (S9 E).2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = f 64 * f 64 := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = f 15 * f 254 := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = f 253 + f 255 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = sel (f 52 < f 243) (f 256) (f 6) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = sel (f 52 < f 243) (f 52) (f 34) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = (((1080863910568919) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l19 (E : Eqs s u f) : f 19 = (u 11) := E.input 11 (by decide)
theorem n22 (E : Eqs s u f) : f 22 = (981/100:ℝ) := lit_of (r22 E) (by norm_num)
theorem n34 (E : Eqs s u f) : f 34 = (1:ℝ) := lit_of (r34 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (0:ℝ) := lit_of (r52 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (10:ℝ) := lit_of (r67 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (-10:ℝ) := lit_of (r68 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (5/2:ℝ) := lit_of (r74 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (-5/2:ℝ) := lit_of (r75 E) (by norm_num)
theorem n85 (E : Eqs s u f) : f 85 = (3/200:ℝ) := lit_of (r85 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (250:ℝ) := lit_of (r98 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (2/5:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (9/10:ℝ) := lit_of (r106 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (2/25:ℝ) := lit_of (r110 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (3/100:ℝ) := lit_of (r117 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (1/5:ℝ) := lit_of (r121 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (3/1000:ℝ) := lit_of (r125 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (1/25:ℝ) := lit_of (r129 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (1/20:ℝ) := lit_of (r133 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (4/5:ℝ) := lit_of (r137 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (5:ℝ) := lit_of (r144 E) (by norm_num)
theorem n151 (E : Eqs s u f) : f 151 = (50:ℝ) := lit_of (r151 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (500:ℝ) := lit_of (r155 E) (by norm_num)
theorem n159 (E : Eqs s u f) : f 159 = (100000:ℝ) := lit_of (r159 E) (by norm_num)
theorem n163 (E : Eqs s u f) : f 163 = (1/100000:ℝ) := lit_of (r163 E) (by norm_num)
theorem n170 (E : Eqs s u f) : f 170 = (120:ℝ) := lit_of (r170 E) (by norm_num)
theorem n171 (E : Eqs s u f) : f 171 = (-120:ℝ) := lit_of (r171 E) (by norm_num)
theorem n237 (E : Eqs s u f) : f 237 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r237 E) (by norm_num)
theorem n247 (E : Eqs s u f) : f 247 = (20:ℝ) := lit_of (r247 E) (by norm_num)
theorem n259 (E : Eqs s u f) : f 259 = (1080863910568919/72057594037927936:ℝ) := lit_of (r259 E) (by norm_num)
theorem n260 (E : Eqs s u f) : f 260 = (3602879701896397/9007199254740992:ℝ) := lit_of (r260 E) (by norm_num)
theorem n261 (E : Eqs s u f) : f 261 = (8106479329266893/9007199254740992:ℝ) := lit_of (r261 E) (by norm_num)
theorem n262 (E : Eqs s u f) : f 262 = (5764607523034235/72057594037927936:ℝ) := lit_of (r262 E) (by norm_num)
theorem n263 (E : Eqs s u f) : f 263 = (1080863910568919/36028797018963968:ℝ) := lit_of (r263 E) (by norm_num)
theorem n264 (E : Eqs s u f) : f 264 = (3602879701896397/18014398509481984:ℝ) := lit_of (r264 E) (by norm_num)
theorem n265 (E : Eqs s u f) : f 265 = (3458764513820541/1152921504606846976:ℝ) := lit_of (r265 E) (by norm_num)
theorem n266 (E : Eqs s u f) : f 266 = (5764607523034235/144115188075855872:ℝ) := lit_of (r266 E) (by norm_num)
theorem n267 (E : Eqs s u f) : f 267 = (3602879701896397/72057594037927936:ℝ) := lit_of (r267 E) (by norm_num)
theorem n268 (E : Eqs s u f) : f 268 = (3602879701896397/4503599627370496:ℝ) := lit_of (r268 E) (by norm_num)
theorem n269 (E : Eqs s u f) : f 269 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r269 E) (by norm_num)
def P70 (f : ℕ → ℝ) : Prop := (f 52 < f 69)
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_if (r70 E) (n34 E) (n52 E) Iff.rfl
def P71 (f : ℕ → ℝ) : Prop := ¬P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_not (r71 E) (n34 E) (b70 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n52 E) (b71 E)
def P77 (f : ℕ → ℝ) : Prop := (f 52 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n34 E) (n52 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n34 E) (b77 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 79) ∧ P78 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n52 E) (b78 E)
def P81 (f : ℕ → ℝ) : Prop := P73 f ∧ P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and (r81 E) ((gt_zero (n52 E) rfl).trans (says_pos (b73 E))) (b80 E) (n52 E)
def P83 (f : ℕ → ℝ) : Prop := (f 52 < f 82)
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_if (r83 E) (n34 E) (n52 E) Iff.rfl
def P84 (f : ℕ → ℝ) : Prop := ¬P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_not (r84 E) (n34 E) (b83 E)
def P87 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 86) ∧ P84 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and_not (r87 E) Iff.rfl (n52 E) (b84 E)
def P88 (f : ℕ → ℝ) : Prop := P81 f ∧ P87 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and (r88 E) ((gt_zero (n52 E) rfl).trans (says_pos (b81 E))) (b87 E) (n52 E)
def P90 (f : ℕ → ℝ) : Prop := (f 52 < f 89)
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_if (r90 E) (n34 E) (n52 E) Iff.rfl
def P91 (f : ℕ → ℝ) : Prop := ¬P90 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_not (r91 E) (n34 E) (b90 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 92) ∧ P91 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n52 E) (b91 E)
def P94 (f : ℕ → ℝ) : Prop := P88 f ∧ P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and (r94 E) ((gt_zero (n52 E) rfl).trans (says_pos (b88 E))) (b93 E) (n52 E)
def P96 (f : ℕ → ℝ) : Prop := (f 52 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n34 E) (n52 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n34 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n52 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := P94 f ∧ P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and (r101 E) ((gt_zero (n52 E) rfl).trans (says_pos (b94 E))) (b100 E) (n52 E)
def P104 (f : ℕ → ℝ) : Prop := (f 52 < f 103)
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_if (r104 E) (n34 E) (n52 E) Iff.rfl
def P105 (f : ℕ → ℝ) : Prop := ¬P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_not (r105 E) (n34 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 107) ∧ P105 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n52 E) (b105 E)
def P109 (f : ℕ → ℝ) : Prop := P101 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n52 E) rfl).trans (says_pos (b101 E))) (b108 E) (n52 E)
def P112 (f : ℕ → ℝ) : Prop := (f 52 < f 111)
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_if (r112 E) (n34 E) (n52 E) Iff.rfl
def P113 (f : ℕ → ℝ) : Prop := ¬P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_not (r113 E) (n34 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 114) ∧ P113 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and_not (r115 E) Iff.rfl (n52 E) (b113 E)
def P116 (f : ℕ → ℝ) : Prop := P109 f ∧ P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and (r116 E) ((gt_zero (n52 E) rfl).trans (says_pos (b109 E))) (b115 E) (n52 E)
def P119 (f : ℕ → ℝ) : Prop := (f 52 < f 118)
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_if (r119 E) (n34 E) (n52 E) Iff.rfl
def P120 (f : ℕ → ℝ) : Prop := ¬P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_not (r120 E) (n34 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 122) ∧ P120 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and_not (r123 E) Iff.rfl (n52 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := P116 f ∧ P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and (r124 E) ((gt_zero (n52 E) rfl).trans (says_pos (b116 E))) (b123 E) (n52 E)
def P127 (f : ℕ → ℝ) : Prop := (f 52 < f 126)
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_if (r127 E) (n34 E) (n52 E) Iff.rfl
def P128 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_not (r128 E) (n34 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 130) ∧ P128 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and_not (r131 E) Iff.rfl (n52 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := P124 f ∧ P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and (r132 E) ((gt_zero (n52 E) rfl).trans (says_pos (b124 E))) (b131 E) (n52 E)
def P135 (f : ℕ → ℝ) : Prop := (f 52 < f 134)
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_if (r135 E) (n34 E) (n52 E) Iff.rfl
def P136 (f : ℕ → ℝ) : Prop := ¬P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_not (r136 E) (n34 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 138) ∧ P136 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and_not (r139 E) Iff.rfl (n52 E) (b136 E)
def P140 (f : ℕ → ℝ) : Prop := P132 f ∧ P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and (r140 E) ((gt_zero (n52 E) rfl).trans (says_pos (b132 E))) (b139 E) (n52 E)
def P142 (f : ℕ → ℝ) : Prop := (f 52 < f 141)
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_if (r142 E) (n34 E) (n52 E) Iff.rfl
def P143 (f : ℕ → ℝ) : Prop := ¬P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_not (r143 E) (n34 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 145) ∧ P143 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n52 E) (b143 E)
def P147 (f : ℕ → ℝ) : Prop := P140 f ∧ P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and (r147 E) ((gt_zero (n52 E) rfl).trans (says_pos (b140 E))) (b146 E) (n52 E)
def P149 (f : ℕ → ℝ) : Prop := (f 52 < f 148)
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_if (r149 E) (n34 E) (n52 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_not (r150 E) (n34 E) (b149 E)
def P153 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 152) ∧ P150 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and_not (r153 E) Iff.rfl (n52 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := P147 f ∧ P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and (r154 E) ((gt_zero (n52 E) rfl).trans (says_pos (b147 E))) (b153 E) (n52 E)
def P157 (f : ℕ → ℝ) : Prop := (f 52 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n34 E) (n52 E) Iff.rfl
def P158 (f : ℕ → ℝ) : Prop := ¬P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_not (r158 E) (n34 E) (b157 E)
def P161 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 160) ∧ P158 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and_not (r161 E) Iff.rfl (n52 E) (b158 E)
def P162 (f : ℕ → ℝ) : Prop := P154 f ∧ P161 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_and (r162 E) ((gt_zero (n52 E) rfl).trans (says_pos (b154 E))) (b161 E) (n52 E)
def P165 (f : ℕ → ℝ) : Prop := (f 52 < f 164)
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_if (r165 E) (n34 E) (n52 E) Iff.rfl
def P166 (f : ℕ → ℝ) : Prop := ¬P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_not (r166 E) (n34 E) (b165 E)
def P168 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 167) ∧ P166 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and_not (r168 E) Iff.rfl (n52 E) (b166 E)
def P169 (f : ℕ → ℝ) : Prop := P162 f ∧ P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and (r169 E) ((gt_zero (n52 E) rfl).trans (says_pos (b162 E))) (b168 E) (n52 E)
def P173 (f : ℕ → ℝ) : Prop := (f 52 < f 172)
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_if (r173 E) (n34 E) (n52 E) Iff.rfl
def P174 (f : ℕ → ℝ) : Prop := ¬P173 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_not (r174 E) (n34 E) (b173 E)
def P176 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 175) ∧ P174 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_and_not (r176 E) Iff.rfl (n52 E) (b174 E)
def P177 (f : ℕ → ℝ) : Prop := P169 f ∧ P176 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_and (r177 E) ((gt_zero (n52 E) rfl).trans (says_pos (b169 E))) (b176 E) (n52 E)
def P179 (f : ℕ → ℝ) : Prop := (f 52 < f 178)
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_if (r179 E) (n34 E) (n52 E) Iff.rfl
def P180 (f : ℕ → ℝ) : Prop := ¬P179 f
theorem b180 (E : Eqs s u f) : Says (f 180) (P180 f) := says_not (r180 E) (n34 E) (b179 E)
def P182 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 181) ∧ P180 f
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_and_not (r182 E) Iff.rfl (n52 E) (b180 E)
def P183 (f : ℕ → ℝ) : Prop := P177 f ∧ P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_and (r183 E) ((gt_zero (n52 E) rfl).trans (says_pos (b177 E))) (b182 E) (n52 E)
def P185 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 184) ∧ P183 f
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_and_not (r185 E) Iff.rfl (n52 E) (b183 E)
def P187 (f : ℕ → ℝ) : Prop := (f 52 < f 186)
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_if (r187 E) (n34 E) (n52 E) Iff.rfl
def P188 (f : ℕ → ℝ) : Prop := ¬P187 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_not (r188 E) (n34 E) (b187 E)
def P189 (f : ℕ → ℝ) : Prop := P185 f ∧ P188 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_and (r189 E) ((gt_zero (n52 E) rfl).trans (says_pos (b185 E))) (b188 E) (n52 E)
def P192 (f : ℕ → ℝ) : Prop := (f 52 < f 191)
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_if (r192 E) (n34 E) (n52 E) Iff.rfl
def P193 (f : ℕ → ℝ) : Prop := ¬P192 f
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_not (r193 E) (n34 E) (b192 E)
def P194 (f : ℕ → ℝ) : Prop := P189 f ∧ P193 f
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_and (r194 E) ((gt_zero (n52 E) rfl).trans (says_pos (b189 E))) (b193 E) (n52 E)
def P196 (f : ℕ → ℝ) : Prop := (f 52 < f 195)
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_if (r196 E) (n34 E) (n52 E) Iff.rfl
def P197 (f : ℕ → ℝ) : Prop := ¬P196 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_not (r197 E) (n34 E) (b196 E)
def P198 (f : ℕ → ℝ) : Prop := P194 f ∧ P197 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_and (r198 E) ((gt_zero (n52 E) rfl).trans (says_pos (b194 E))) (b197 E) (n52 E)
def P201 (f : ℕ → ℝ) : Prop := (f 52 < f 200)
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_if (r201 E) (n34 E) (n52 E) Iff.rfl
def P202 (f : ℕ → ℝ) : Prop := ¬P201 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_not (r202 E) (n34 E) (b201 E)
def P203 (f : ℕ → ℝ) : Prop := P198 f ∧ P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_and (r203 E) ((gt_zero (n52 E) rfl).trans (says_pos (b198 E))) (b202 E) (n52 E)
def P239 (f : ℕ → ℝ) : Prop := (f 52 < f 238)
theorem b239 (E : Eqs s u f) : Says (f 239) (P239 f) := says_if (r239 E) (n34 E) (n52 E) Iff.rfl
def P241 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 240) ∧ P239 f
theorem b241 (E : Eqs s u f) : Says (f 241) (P241 f) := says_and_not (r241 E) Iff.rfl (n52 E) (b239 E)
def P242 (f : ℕ → ℝ) : Prop := ¬(f 52 < f 7) ∧ P241 f
theorem b242 (E : Eqs s u f) : Says (f 242) (P242 f) := says_and_not (r242 E) Iff.rfl (n52 E) (b241 E)
def P243 (f : ℕ → ℝ) : Prop := P242 f ∧ P203 f
theorem b243 (E : Eqs s u f) : Says (f 243) (P243 f) := says_and (r243 E) ((gt_zero (n52 E) rfl).trans (says_pos (b242 E))) (b203 E) (n52 E)
def P258 (f : ℕ → ℝ) : Prop := ¬P243 f
theorem b258 (E : Eqs s u f) : Says (f 258) (P258 f) := says_unless (r258 E) (n52 E) (n34 E) ((gt_zero (n52 E) rfl).trans (says_pos (b243 E)))
noncomputable def p69 (s u : ℕ → ℝ) : ℝ := ((-10:ℝ) - (s 0))
theorem t69 (E : Eqs s u f) : f 69 = (p69 s u) := (sub_of (r69 E) (n68 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 52 < f 69) ↔ ((-10:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (t69 E)))
theorem g1 (E : Eqs s u f) : ¬(f 52 < f 72) ↔ ((s 0) ≤ (10:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r72 E) (l0 E) (n67 E))))
noncomputable def p76 (s u : ℕ → ℝ) : ℝ := ((-5/2:ℝ) - (s 1))
theorem t76 (E : Eqs s u f) : f 76 = (p76 s u) := (sub_of (r76 E) (n75 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 52 < f 76) ↔ ((-5/2:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (t76 E)))
theorem g3 (E : Eqs s u f) : ¬(f 52 < f 79) ↔ ((s 1) ≤ (5/2:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r79 E) (l1 E) (n74 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 52 < f 82) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r82 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 52 < f 86) ↔ ((s 2) ≤ (3/200:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r86 E) (l2 E) (n85 E))))
theorem g6 (E : Eqs s u f) : ¬(f 52 < f 89) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r89 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 52 < f 92) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r92 E) (l3 E) (n34 E))))
theorem g8 (E : Eqs s u f) : ¬(f 52 < f 95) ↔ ((10:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r95 E) (n67 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 52 < f 99) ↔ ((u 0) ≤ (250:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r99 E) (l8 E) (n98 E))))
theorem g10 (E : Eqs s u f) : ¬(f 52 < f 103) ↔ ((2/5:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r103 E) (n102 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 52 < f 107) ↔ ((u 1) ≤ (9/10:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r107 E) (l9 E) (n106 E))))
theorem g12 (E : Eqs s u f) : ¬(f 52 < f 111) ↔ ((2/25:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r111 E) (n110 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 52 < f 114) ↔ ((u 2) ≤ (2/5:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r114 E) (l10 E) (n102 E))))
theorem g14 (E : Eqs s u f) : ¬(f 52 < f 118) ↔ ((3/100:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r118 E) (n117 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 52 < f 122) ↔ ((u 3) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r122 E) (l11 E) (n121 E))))
theorem g16 (E : Eqs s u f) : ¬(f 52 < f 126) ↔ ((3/1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r126 E) (n125 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 52 < f 130) ↔ ((u 4) ≤ (1/25:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r130 E) (l12 E) (n129 E))))
theorem g18 (E : Eqs s u f) : ¬(f 52 < f 134) ↔ ((1/20:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r134 E) (n133 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 52 < f 138) ↔ ((u 5) ≤ (4/5:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r138 E) (l13 E) (n137 E))))
theorem g20 (E : Eqs s u f) : ¬(f 52 < f 141) ↔ ((1/20:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r141 E) (n133 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 52 < f 145) ↔ ((u 6) ≤ (5:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r145 E) (l14 E) (n144 E))))
theorem g22 (E : Eqs s u f) : ¬(f 52 < f 148) ↔ ((1/5:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r148 E) (n121 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 52 < f 152) ↔ ((u 7) ≤ (50:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r152 E) (l15 E) (n151 E))))
theorem g24 (E : Eqs s u f) : ¬(f 52 < f 156) ↔ ((500:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r156 E) (n155 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 52 < f 160) ↔ ((u 8) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r160 E) (l16 E) (n159 E))))
theorem g26 (E : Eqs s u f) : ¬(f 52 < f 164) ↔ ((1/100000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r164 E) (n163 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 52 < f 167) ↔ ((u 9) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r167 E) (l17 E) (n133 E))))
theorem g28 (E : Eqs s u f) : ¬(f 52 < f 172) ↔ ((-120:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r172 E) (n171 E) (l18 E))))
theorem g29 (E : Eqs s u f) : ¬(f 52 < f 175) ↔ ((u 10) ≤ (120:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r175 E) (l18 E) (n170 E))))
theorem g30 (E : Eqs s u f) : ¬(f 52 < f 178) ↔ ((0:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r178 E) (l19 E)).trans (e0 (u 11)))))
theorem g31 (E : Eqs s u f) : ¬(f 52 < f 181) ↔ ((u 11) ≤ (3/200:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r181 E) (l19 E) (n85 E))))
theorem g32 (E : Eqs s u f) : ¬(f 52 < f 240) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((neg_of (r240 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 52 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem g34 (E : Eqs s u f) : ¬(f 52 < f 184) ↔ ((u 3) ≤ (u 2)) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r184 E) (l11 E) (l10 E))))
noncomputable def p20 (s u : ℕ → ℝ) : ℝ := ((u 2)⁻¹)
theorem t20 (E : Eqs s u f) : f 20 = (p20 s u) := (rcp_of (r20 E) (l10 E))
theorem e2 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c5 s u) := ((mul_of (r21 E) (l18 E) (t20 E)).trans (e2 (u 10) (u 2)))
theorem t23 (E : Eqs s u f) : f 23 = (c2 s u) := (mul_of (r23 E) (l8 E) (n22 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 - x1) * ((x2 + x3)⁻¹)) = ((x0 - x1) / (x2 + x3)) := by field_identity
theorem t28 (E : Eqs s u f) : f 28 = (c0 s u) := ((mul_of (r28 E) (sub_of (r25 E) (l19 E) (l2 E)) (rcp_of (r27 E) (add_of (r26 E) (l14 E) (l17 E)))).trans (e3 (u 11) (s 2) (u 6) (u 9)))
theorem t30 (E : Eqs s u f) : f 30 = (c1 s u) := (add_of (r30 E) (l2 E) (mul_of (r29 E) (l17 E) (t28 E)))
theorem e4 (x0 x1 x2 : ℝ) : ((x0 * (x1⁻¹)) + (((1:ℝ) - x0) * (x2⁻¹))) = ((x0 / x1) + (((1:ℝ) - x0) / x2)) := by field_identity
theorem t38 (E : Eqs s u f) : f 38 = (c3 s u) := ((add_of (r38 E) (mul_of (r33 E) (l9 E) (t20 E)) (mul_of (r37 E) (sub_of (r35 E) (n34 E) (l9 E)) (rcp_of (r36 E) (l11 E)))).trans (e4 (u 1) (u 2) (u 3)))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) + ((x1 * (x2 * x3)) * x4)) = ((x0 * x1) + (((x2 * x3) * x1) * x4)) := by field_identity
theorem t40 (E : Eqs s u f) : f 40 = (c4 s u) := ((add_of (r40 E) (mul_of (r24 E) (l12 E) (t23 E)) (mul_of (r39 E) (mul_of (r32 E) (t23 E) (mul_of (r31 E) (l13 E) (t30 E))) (t38 E))).trans (e5 (u 4) (c2 s u) (u 5) (c1 s u) (c3 s u)))
noncomputable def p41 (s u : ℕ → ℝ) : ℝ := (-(c4 s u))
theorem t41 (E : Eqs s u f) : f 41 = (p41 s u) := (neg_of (r41 E) (t40 E))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x2 * x3)) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c6 s u) := ((add_of (r44 E) (mul_of (r42 E) (l1 E) (l8 E)) (mul_of (r43 E) (l17 E) (t21 E))).trans (e6 (s 1) (u 0) (u 9) (c5 s u)))
theorem e7 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) * ((x2 + (x3 * (x4 + x0)))⁻¹)) = ((x0 * x1) / (x2 + (x3 * (x4 + x0)))) := by field_identity
theorem t50 (E : Eqs s u f) : f 50 = (c7 s u) := ((mul_of (r50 E) (mul_of (r45 E) (l16 E) (t44 E)) (rcp_of (r49 E) (add_of (r48 E) (l8 E) (mul_of (r47 E) (l17 E) (add_of (r46 E) (l15 E) (l16 E)))))).trans (e7 (u 8) (c6 s u) (u 0) (u 9) (u 7)))
theorem t53 (E : Eqs s u f) : f 53 = (max (-(c4 s u)) (c7 s u)) := ((max_sel (r53 E) (n52 E) (sub_of (r51 E) (t41 E) (t50 E)) (t41 E) (t50 E)))
theorem t55 (E : Eqs s u f) : f 55 = (c8 s u) := ((min_sel (r55 E) (n52 E) (sub_of (r54 E) (t40 E) (t53 E)) (t53 E) (t40 E)))
theorem e8 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 - x1) - (x2 * x3)) * ((x4 + (x3 * x5))⁻¹)) = (((x0 - x1) - (x3 * x2)) / (x4 + (x5 * x3))) := by field_identity
theorem t62 (E : Eqs s u f) : f 62 = (c9 s u) := ((mul_of (r62 E) (sub_of (r58 E) (sub_of (r56 E) (t21 E) (t55 E)) (mul_of (r57 E) (l1 E) (l15 E))) (rcp_of (r61 E) (add_of (r60 E) (l8 E) (mul_of (r59 E) (l15 E) (l17 E))))).trans (e8 (c5 s u) (c8 s u) (s 1) (u 7) (u 0) (u 9)))
noncomputable def p63 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c9 s u))
theorem t63 (E : Eqs s u f) : f 63 = (p63 s u) := (mul_of (r63 E) (l17 E) (t62 E))
theorem t64 (E : Eqs s u f) : f 64 = (c10 s u) := (add_of (r64 E) (l1 E) (t63 E))
noncomputable def p65 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c10 s u))
theorem t65 (E : Eqs s u f) : f 65 = (p65 s u) := (mul_of (r65 E) (l17 E) (t64 E))
theorem g35 (E : Eqs s u f) : ¬(f 52 < f 186) ↔ (((-10:ℝ) - (s 0)) ≤ ((u 9) * (c11 s u))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r186 E) (t69 E) (t65 E))))
theorem g36 (E : Eqs s u f) : ¬(f 52 < f 191) ↔ (((u 9) * (c11 s u)) ≤ ((10:ℝ) - (s 0))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r191 E) (t65 E) (sub_of (r190 E) (n67 E) (l0 E)))))
theorem g37 (E : Eqs s u f) : ¬(f 52 < f 195) ↔ (((-5/2:ℝ) - (s 1)) ≤ ((u 9) * (c9 s u))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r195 E) (t76 E) (t63 E))))
theorem g38 (E : Eqs s u f) : ¬(f 52 < f 200) ↔ (((u 9) * (c9 s u)) ≤ ((5/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r200 E) (t63 E) (sub_of (r199 E) (n74 E) (l1 E)))))
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (10:ℝ) := abs_le_of (r204 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (5/2:ℝ) := abs_le_of (r205 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (25/2:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (3/200:ℝ) := abs_le_of (r207 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (2503/200:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (1:ℝ) := abs_le_of (r209 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (2703/200:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (0:ℝ) := abs_le_of (r211 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (2703/200:ℝ) := add_bound (r212 E) (m210 E h) (m211 E h) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (250:ℝ) := abs_le_of (r213 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (52703/200:ℝ) := add_bound (r214 E) (m212 E h) (m213 E h) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (9/10:ℝ) := abs_le_of (r215 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (52883/200:ℝ) := add_bound (r216 E) (m214 E h) (m215 E h) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (2/5:ℝ) := abs_le_of (r217 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (52963/200:ℝ) := add_bound (r218 E) (m216 E h) (m217 E h) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (1/5:ℝ) := abs_le_of (r219 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (53003/200:ℝ) := add_bound (r220 E) (m218 E h) (m219 E h) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (1/25:ℝ) := abs_le_of (r221 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (53011/200:ℝ) := add_bound (r222 E) (m220 E h) (m221 E h) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (4/5:ℝ) := abs_le_of (r223 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (53171/200:ℝ) := add_bound (r224 E) (m222 E h) (m223 E h) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (5:ℝ) := abs_le_of (r225 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (54171/200:ℝ) := add_bound (r226 E) (m224 E h) (m225 E h) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (50:ℝ) := abs_le_of (r227 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (64171/200:ℝ) := add_bound (r228 E) (m226 E h) (m227 E h) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (100000:ℝ) := abs_le_of (r229 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (20064171/200:ℝ) := add_bound (r230 E) (m228 E h) (m229 E h) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (1/20:ℝ) := abs_le_of (r231 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (20064181/200:ℝ) := add_bound (r232 E) (m230 E h) (m231 E h) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (120:ℝ) := abs_le_of (r233 E) (l18 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (20088181/200:ℝ) := add_bound (r234 E) (m232 E h) (m233 E h) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (3/200:ℝ) := abs_le_of (r235 E) (l19 E) h.1.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (2511023/25:ℝ) := add_bound (r236 E) (m234 E h) (m235 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P243 f) : Valid s u := by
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
  have q74 := q19.1
  have q75 := q19.2
  have q76 := q17.1
  have q77 := q17.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q49) (And.intro ((g3 E).1 q48) (And.intro ((g4 E).1 q51) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q53) ((g7 E).1 q52)))))))) (And.intro (And.intro ((g8 E).1 q55) (And.intro ((g9 E).1 q54) (And.intro ((g10 E).1 q57) (And.intro ((g11 E).1 q56) (And.intro ((g12 E).1 q59) (And.intro ((g13 E).1 q58) (And.intro ((g14 E).1 q61) ((g15 E).1 q60)))))))) (And.intro (And.intro ((g16 E).1 q63) (And.intro ((g17 E).1 q62) (And.intro ((g18 E).1 q65) (And.intro ((g19 E).1 q64) (And.intro ((g20 E).1 q67) (And.intro ((g21 E).1 q66) (And.intro ((g22 E).1 q69) ((g23 E).1 q68)))))))) (And.intro ((g24 E).1 q71) (And.intro ((g25 E).1 q70) (And.intro ((g26 E).1 q73) (And.intro ((g27 E).1 q72) (And.intro ((g28 E).1 q75) (And.intro ((g29 E).1 q74) (And.intro ((g30 E).1 q77) ((g31 E).1 q76))))))))))) (And.intro ((g32 E).1 q4) (And.intro ((g33 E).1 q2) (And.intro ((g34 E).1 q14) (And.intro ((g35 E).1 q13) (And.intro ((g36 E).1 q11) (And.intro ((g37 E).1 q9) ((g38 E).1 q7))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P243 f := by
  have v73 : P73 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v80 : P80 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v81 : P81 f := And.intro v73 v80
  have v87 : P87 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v88 : P88 f := And.intro v81 v87
  have v93 : P93 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v94 : P94 f := And.intro v88 v93
  have v100 : P100 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v101 : P101 f := And.intro v94 v100
  have v108 : P108 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v109 : P109 f := And.intro v101 v108
  have v115 : P115 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v116 : P116 f := And.intro v109 v115
  have v123 : P123 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v124 : P124 f := And.intro v116 v123
  have v131 : P131 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v132 : P132 f := And.intro v124 v131
  have v139 : P139 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v140 : P140 f := And.intro v132 v139
  have v146 : P146 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v147 : P147 f := And.intro v140 v146
  have v153 : P153 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v154 : P154 f := And.intro v147 v153
  have v161 : P161 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v162 : P162 f := And.intro v154 v161
  have v168 : P168 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v169 : P169 f := And.intro v162 v168
  have v176 : P176 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v177 : P177 f := And.intro v169 v176
  have v182 : P182 f := And.intro ((g31 E).2 h.1.2.2.2.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.2.2.2.2.2.2.1)
  have v183 : P183 f := And.intro v177 v182
  have v185 : P185 f := And.intro ((g34 E).2 h.2.2.2.1) v183
  have v189 : P189 f := And.intro v185 ((g35 E).2 h.2.2.2.2.1)
  have v194 : P194 f := And.intro v189 ((g36 E).2 h.2.2.2.2.2.1)
  have v198 : P198 f := And.intro v194 ((g37 E).2 h.2.2.2.2.2.2.1)
  have v203 : P203 f := And.intro v198 ((g38 E).2 h.2.2.2.2.2.2.2)
  have v241 : P241 f := And.intro ((g32 E).2 h.2.1) ((gt_zero (n52 E) rfl).2 (fits (r238 E) (n237 E) (m236 E h) (by norm_num)))
  have v242 : P242 f := And.intro ((g33 E).2 h.2.2.1) v241
  have v243 : P243 f := And.intro v242 v203
  exact v243
theorem valid (E : Eqs s u f) : f 52 < f 243 ↔ Valid s u :=
  ((gt_zero (n52 E) rfl).trans (says_pos (b243 E))).trans ⟨back E, forth E⟩
theorem t66 (E : Eqs s u f) : f 66 = (c12 s u) := (add_of (r66 E) (l0 E) (t65 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 244 = (c12 s u) := (pick_yes (r244 E) (valid E) h).trans (t66 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 244 = (s 0) := (pick_no (r244 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 245 = (c13 s u) := (pick_yes (r245 E) (valid E) h).trans (t64 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 245 = (s 1) := (pick_no (r245 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 246 = (c14 s u) := (pick_yes (r246 E) (valid E) h).trans (t30 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 246 = (s 2) := (pick_no (r246 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t249 (E : Eqs s u f) : f 249 = (c18 s u) := (unless_of (r249 E) ((not_congr (gt_zero (n52 E) rfl)).trans (le_iff (sub_of (r248 E) (n247 E) (t40 E)))) (l3 E) (n34 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 250 = (c18 s u) := (pick_yes (r250 E) (valid E) h).trans (t249 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 250 = (s 3) := (pick_no (r250 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 251 = (c15 s u) := (pick_yes (r251 E) (valid E) h).trans (t40 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 251 = (s 4) := (pick_no (r251 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 252 = (c16 s u) := (pick_yes (r252 E) (valid E) h).trans (t55 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 252 = (s 5) := (pick_no (r252 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e9 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t256 (E : Eqs s u f) : f 256 = (c17 s u) := ((add_of (r256 E) (mul_of (r253 E) (t55 E) (t64 E)) (mul_of (r255 E) (l15 E) (mul_of (r254 E) (t64 E) (t64 E)))).trans (e9 (c8 s u) (c10 s u) (u 7)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 257 = (c17 s u) := (pick_yes (r257 E) (valid E) h).trans (t256 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 257 = (s 6) := (pick_no (r257 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 258 = (0:ℝ) := (pick_yes (r258 E) (valid E) h).trans (n52 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 258 = (1:ℝ) := (pick_no (r258 E) (valid E) h).trans (n34 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1896211493641490826091761401499867392858244902872617370991633185341105919454347264 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 218693262290009298778502231451955482215062646819676612160607503123784980758528 k = true → prog.defR s u k := closed_sound (C := 218693262290009298778502231451955482215062646819676612160607503123784980758528) (K := []) (N := [10, 11, 26, 48, 60]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2/25:ℝ)) h.1.2.1.2.2.2.2.1))) (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) h.1.2.1.2.2.2.2.2.2.1))) (And.intro (ne_of (add_of (r26 (eqs s u)) (l14 (eqs s u)) (l17 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1)))) (And.intro (ne_of (add_of (r48 (eqs s u)) (l8 (eqs s u)) (mul_of (r47 (eqs s u)) (l17 (eqs s u)) (add_of (r46 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.2.2.1)))))) (And.intro (ne_of (add_of (r60 (eqs s u)) (l8 (eqs s u)) (mul_of (r59 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.2.2.2.1))))) trivial))))) trivial
theorem d189 (s u : ℕ → ℝ) : prog.defR s u 189 := (defR_ite (k := 169) (c := .gt) (a := 185) (b := 52) (x := 188) (y := 52) wf (by decide +kernel) (by decide +kernel) (dU s u 185 (by decide +kernel) (by decide +kernel)) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 686558002307918208544539468163338515220425818571149410304) (K := []) (N := [10, 11, 26, 48, 60]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.2.2)) ((g34 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).1)))) (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r26 (eqs s u)) (l14 (eqs s u)) (l17 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.2.2))))) (And.intro (ne_of (add_of (r48 (eqs s u)) (l8 (eqs s u)) (mul_of (r47 (eqs s u)) (l17 (eqs s u)) (add_of (r46 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r60 (eqs s u)) (l8 (eqs s u)) (mul_of (r59 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).2.1.1.2.2)))))) trivial))))) trivial 188 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem d194 (s u : ℕ → ℝ) : prog.defR s u 194 := (defR_ite (k := 174) (c := .gt) (a := 189) (b := 52) (x := 193) (y := 52) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 23539131507700052864384210337028749060605193845624642994176) (K := []) (N := [10, 11, 26, 48, 60]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) ((g34 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.1)))) (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r26 (eqs s u)) (l14 (eqs s u)) (l17 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.2.2))))) (And.intro (ne_of (add_of (r48 (eqs s u)) (l8 (eqs s u)) (mul_of (r47 (eqs s u)) (l17 (eqs s u)) (add_of (r46 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r60 (eqs s u)) (l8 (eqs s u)) (mul_of (r59 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b189 (eqs s u)))).1 t0).1.2.1.1.2.2)))))) trivial))))) trivial 193 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem d198 (s u : ℕ → ℝ) : prog.defR s u 198 := (defR_ite (k := 178) (c := .gt) (a := 194) (b := 52) (x := 197) (y := 52) wf (by decide +kernel) (by decide +kernel) (d194 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 351517697181654122774804207699629319415087147222931126353920) (K := []) (N := [10, 11, 26, 48, 60]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) ((g34 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.1)))) (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r26 (eqs s u)) (l14 (eqs s u)) (l17 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.2.2))))) (And.intro (ne_of (add_of (r48 (eqs s u)) (l8 (eqs s u)) (mul_of (r47 (eqs s u)) (l17 (eqs s u)) (add_of (r46 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r60 (eqs s u)) (l8 (eqs s u)) (mul_of (r59 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b194 (eqs s u)))).1 t0).1.1.2.1.1.2.2)))))) trivial))))) trivial 197 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem d203 (s u : ℕ → ℝ) : prog.defR s u 203 := (defR_ite (k := 183) (c := .gt) (a := 198) (b := 52) (x := 202) (y := 52) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 12052035331942427066564715692558719518935430366046498554118144) (K := []) (N := [10, 11, 26, 48, 60]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.2.2)) ((g34 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.1)))) (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r26 (eqs s u)) (l14 (eqs s u)) (l17 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2))))) (And.intro (ne_of (add_of (r48 (eqs s u)) (l8 (eqs s u)) (mul_of (r47 (eqs s u)) (l17 (eqs s u)) (add_of (r46 (eqs s u)) (l15 (eqs s u)) (l16 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r60 (eqs s u)) (l8 (eqs s u)) (mul_of (r59 (eqs s u)) (l15 (eqs s u)) (l17 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n52 (eqs s u)) rfl).trans (says_pos (b198 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)))))) trivial))))) trivial 202 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem d243 (s u : ℕ → ℝ) : prog.defR s u 243 := (defR_ite (k := 223) (c := .gt) (a := 242) (b := 52) (x := 203) (y := 52) wf (by decide +kernel) (by decide +kernel) (dU s u 242 (by decide +kernel) (by decide +kernel)) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t0 => (d203 s u)) (fun t0 => (dU s u 52 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 66 := dV h 66 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 224) (c := .gt) (a := 243) (b := 52) (x := 66) (y := 0) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 64 := dV h 64 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 225) (c := .gt) (a := 243) (b := 52) (x := 64) (y := 1) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 30 := dV h 30 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 226) (c := .gt) (a := 243) (b := 52) (x := 30) (y := 2) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 249 := dV h 249 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 230) (c := .gt) (a := 243) (b := 52) (x := 249) (y := 3) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 40 := dV h 40 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 231) (c := .gt) (a := 243) (b := 52) (x := 40) (y := 4) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 55 := dV h 55 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 232) (c := .gt) (a := 243) (b := 52) (x := 55) (y := 5) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 256 := dV h 256 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 237) (c := .gt) (a := 243) (b := 52) (x := 256) (y := 6) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 238) (c := .gt) (a := 243) (b := 52) (x := 52) (y := 34) wf (by decide +kernel) (by decide +kernel) (d243 s u) (dU s u 52 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 34 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 12 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 12 7 Valid next := judged

#print axioms verdict
