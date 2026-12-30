import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract wood_screw_pullout, SHA-256 474fee4577911f3a75c2fc2886fac3e6f8372958c4d86b83a3aea444dc131c28. `s j` are the states, `u k` the inputs:
(s 0) u_pull
(s 1) v_pull
(s 2) E_dissip
(s 3) pullout_alarm
(s 4) W_cap
(s 5) F_resist
(s 6) invalid
(u 0) m_joint
(u 1) L_emb
(u 2) f_shank
(u 3) eta_end
(u 4) f_thread
(u 5) r_half
(u 6) chi_L
(u 7) c_vis
(u 8) F_warn
(u 9) dt
(u 10) F_pull
(u 11) d_major
(u 12) d_minor
(u 13) c_grain
-/

/-- c2 -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 13) ^ 2)
/-- r_th -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 11) - (u 12)) / (u 11))
/-- phi_th -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((c1 s u) ^ 2) / (((c1 s u) ^ 2) + ((u 5) ^ 2)))
/-- W_sh -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 2) * (u 11)) * ((1:ℝ) - ((u 3) * (c0 s u))))
/-- W_th -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((((u 4) * (u 11)) * (c2 s u)) / ((1:ℝ) + ((u 6) * (c0 s u))))
/-- W_line -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((c3 s u) + (c4 s u))
/-- L_rem -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((u 1) - (s 0))
/-- dv -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((u 9) * (((u 10) - ((c5 s u) * (c6 s u))) - ((u 7) * (s 1)))) / ((u 0) + ((u 9) * (u 7))))
/-- v_next -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c7 s u))
/-- du -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c8 s u))
/-- u_next -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c9 s u))
/-- F_res -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (((c5 s u) * (c6 s u)) + ((u 7) * (c8 s u)))
/-- dE -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (((u 9) * (c11 s u)) * (c8 s u))
/-- E_next -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c12 s u))
/-- next.u_pull -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c10 s u)
/-- next.v_pull -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.E_dissip -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c13 s u)
/-- next.W_cap -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.F_resist -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.pullout_alarm -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (sel ((u 8) ≤ (c18 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/50:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (5/2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (2000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (25:ℝ)) ∧ ((3/200:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (2/25:ℝ)) ∧ ((500000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (8000000:ℝ)) ∧ ((0:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/2:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((5000000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (80000000:ℝ)) ∧ ((1/20:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (9/20:ℝ)) ∧ ((0:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (3/2:ℝ)) ∧ ((1:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((100:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (8000:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/50:ℝ)) ∧ ((0:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (8000:ℝ)) ∧ ((1/500:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (7/500:ℝ))
def Ranges4 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 12)) ∧ ((u 12) ≤ (7/500:ℝ)) ∧ ((0:ℝ) ≤ (u 13)) ∧ ((u 13) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u ∧ Ranges4 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((1/2:ℝ) * (u 11)) ≤ (u 12)) ∧ ((u 12) ≤ (u 11)) ∧ ((c9 s u) ≤ (((u 1) - (1/500:ℝ)) - (s 0))) ∧ ((((u 9) ^ 2) * (c5 s u)) ≤ (u 0)) ∧ ((c9 s u) ≤ ((3/50:ℝ) - (s 0))) ∧ (((0:ℝ) - (s 1)) ≤ (c7 s u))
def Requires1 (s u : ℕ → ℝ) : Prop := ((c7 s u) ≤ ((5/2:ℝ) - (s 1))) ∧ ((c12 s u) ≤ ((2000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c14 s u), (c15 s u), (c16 s u), (c19 s u), (c17 s u), (c18 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 14, [
    .bin .mul 9 18,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .mul 20 20,
    .bin .mul 10 23,
    .bin .sub 22 24,
    .bin .mul 21 25,
    .bin .mul 11 18,
    .bin .sub 18 19,
    .una .rcp 18,
    .bin .mul 28 29,
    .bin .mul 30 30,
    .bin .mul 12 12,
    .bin .add 31 32,
    .una .rcp 33,
    .bin .mul 31 34,
    .bin .mul 27 35,
    .bin .mul 13 23,
    .bin .add 22 37,
    .una .rcp 38,
    .bin .mul 36 39,
    .bin .add 26 40,
    .bin .sub 8 0,
    .bin .mul 41 42,
    .bin .sub 17 43,
    .bin .mul 1 14,
    .bin .sub 44 45,
    .bin .mul 16 46,
    .bin .mul 14 16,
    .bin .add 7 48,
    .una .rcp 49,
    .bin .mul 47 50,
    .bin .add 1 51,
    .bin .mul 16 52,
    .bin .add 0 53,
    .bin .mul 14 52,
    .bin .add 43 55,
    .bin .mul 16 56,
    .bin .mul 52 57,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 60 59 22 59,
    .bin .sub 22 61,
    .lit 0x3faeb851eb851eb8 (3) 50,
    .bin .sub 0 63,
    .ite .gt 64 59 59 62,
    .una .neg 1,
    .ite .gt 66 59 22 59,
    .bin .sub 22 67,
    .lit 0x4004000000000000 (5) 2,
    .bin .sub 1 69,
    .ite .gt 70 59 59 68,
    .ite .gt 65 59 71 59,
    .una .neg 2,
    .ite .gt 73 59 22 59,
    .bin .sub 22 74,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 2 76,
    .ite .gt 77 59 59 75,
    .ite .gt 72 59 78 59,
    .una .neg 3,
    .ite .gt 80 59 22 59,
    .bin .sub 22 81,
    .bin .sub 3 22,
    .ite .gt 83 59 59 82,
    .ite .gt 79 59 84 59,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 86 7,
    .ite .gt 87 59 22 59,
    .bin .sub 22 88,
    .lit 0x4039000000000000 (25) 1,
    .bin .sub 7 90,
    .ite .gt 91 59 59 89,
    .ite .gt 85 59 92 59,
    .lit 0x3f8eb851eb851eb8 (3) 200,
    .bin .sub 94 8,
    .ite .gt 95 59 22 59,
    .bin .sub 22 96,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 8 98,
    .ite .gt 99 59 59 97,
    .ite .gt 93 59 100 59,
    .lit 0x411e848000000000 (500000) 1,
    .bin .sub 102 9,
    .ite .gt 103 59 22 59,
    .bin .sub 22 104,
    .lit 0x415e848000000000 (8000000) 1,
    .bin .sub 9 106,
    .ite .gt 107 59 59 105,
    .ite .gt 101 59 108 59,
    .una .neg 10,
    .ite .gt 110 59 22 59,
    .bin .sub 22 111,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 10 113,
    .ite .gt 114 59 59 112,
    .ite .gt 109 59 115 59,
    .lit 0x415312d000000000 (5000000) 1,
    .bin .sub 117 11,
    .ite .gt 118 59 22 59,
    .bin .sub 22 119,
    .lit 0x419312d000000000 (80000000) 1,
    .bin .sub 11 121,
    .ite .gt 122 59 59 120,
    .ite .gt 116 59 123 59,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 125 12,
    .ite .gt 126 59 22 59,
    .bin .sub 22 127,
    .lit 0x3fdccccccccccccd (9) 20,
    .bin .sub 12 129,
    .ite .gt 130 59 59 128,
    .ite .gt 124 59 131 59,
    .una .neg 13,
    .ite .gt 133 59 22 59,
    .bin .sub 22 134,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .sub 13 136,
    .ite .gt 137 59 59 135,
    .ite .gt 132 59 138 59,
    .bin .sub 22 14,
    .ite .gt 140 59 22 59,
    .bin .sub 22 141,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 14 143,
    .ite .gt 144 59 59 142,
    .ite .gt 139 59 145 59,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 147 15,
    .ite .gt 148 59 22 59,
    .bin .sub 22 149,
    .lit 0x40bf400000000000 (8000) 1,
    .bin .sub 15 151,
    .ite .gt 152 59 59 150,
    .ite .gt 146 59 153 59,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 155 16,
    .ite .gt 156 59 22 59,
    .bin .sub 22 157,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 16 159,
    .ite .gt 160 59 59 158,
    .ite .gt 154 59 161 59,
    .una .neg 17,
    .ite .gt 163 59 22 59,
    .bin .sub 22 164,
    .bin .sub 17 151,
    .ite .gt 166 59 59 165,
    .ite .gt 162 59 167 59,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 169 18,
    .ite .gt 170 59 22 59,
    .bin .sub 22 171,
    .lit 0x3f8cac083126e979 (7) 500,
    .bin .sub 18 173,
    .ite .gt 174 59 59 172,
    .ite .gt 168 59 175 59,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 177 19,
    .ite .gt 178 59 22 59,
    .bin .sub 22 179,
    .bin .sub 19 173,
    .ite .gt 181 59 59 180,
    .ite .gt 176 59 182 59,
    .una .neg 20,
    .ite .gt 184 59 22 59,
    .bin .sub 22 185,
    .bin .sub 20 22,
    .ite .gt 187 59 59 186,
    .ite .gt 183 59 188 59,
    .bin .mul 18 113,
    .bin .sub 190 19,
    .ite .gt 191 59 22 59,
    .bin .sub 22 192,
    .bin .sub 19 18,
    .ite .gt 194 59 59 193,
    .ite .gt 189 59 195 59,
    .bin .sub 8 169,
    .bin .sub 197 0,
    .bin .sub 53 198,
    .ite .gt 199 59 22 59,
    .bin .sub 22 200,
    .ite .gt 196 59 201 59,
    .bin .mul 16 16,
    .bin .mul 41 203,
    .bin .sub 204 7,
    .ite .gt 205 59 22 59,
    .bin .sub 22 206,
    .ite .gt 202 59 207 59,
    .bin .sub 63 0,
    .bin .sub 53 209,
    .ite .gt 210 59 22 59,
    .bin .sub 22 211,
    .ite .gt 208 59 212 59,
    .bin .sub 66 51,
    .bin .sub 69 1,
    .bin .sub 51 215,
    .ite .gt 216 59 22 59,
    .bin .sub 22 217,
    .ite .gt 214 59 59 218,
    .ite .gt 213 59 219 59,
    .bin .sub 76 2,
    .bin .sub 58 221,
    .ite .gt 222 59 22 59,
    .bin .sub 22 223,
    .ite .gt 220 59 224 59,
    .una .abs 0,
    .una .abs 1,
    .bin .add 226 227,
    .una .abs 2,
    .bin .add 228 229,
    .una .abs 3,
    .bin .add 230 231,
    .una .abs 6,
    .bin .add 232 233,
    .una .abs 7,
    .bin .add 234 235,
    .una .abs 8,
    .bin .add 236 237,
    .una .abs 9,
    .bin .add 238 239,
    .una .abs 10,
    .bin .add 240 241,
    .una .abs 11,
    .bin .add 242 243,
    .una .abs 12,
    .bin .add 244 245,
    .una .abs 13,
    .bin .add 246 247,
    .una .abs 14,
    .bin .add 248 249,
    .una .abs 15,
    .bin .add 250 251,
    .una .abs 16,
    .bin .add 252 253,
    .una .abs 17,
    .bin .add 254 255,
    .una .abs 18,
    .bin .add 256 257,
    .una .abs 19,
    .bin .add 258 259,
    .una .abs 20,
    .bin .add 260 261,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 263 262,
    .ite .gt 264 59 22 59,
    .una .neg 6,
    .ite .gt 266 59 59 265,
    .ite .gt 6 59 59 267,
    .ite .gt 268 59 225 59,
    .ite .gt 269 59 54 0,
    .ite .gt 269 59 52 1,
    .bin .add 2 58,
    .ite .gt 269 59 272 2,
    .bin .sub 15 56,
    .ite .gt 274 59 3 22,
    .ite .gt 269 59 275 3,
    .ite .gt 269 59 41 4,
    .ite .gt 269 59 56 5,
    .ite .gt 269 59 59 22,
    .lit 0x3faeb851eb851eb8 (1080863910568919) 18014398509481984,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fdccccccccccccd (8106479329266893) 18014398509481984,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3f8cac083126e979 (8070450532247929) 576460752303423488,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976],
  [270, 271, 273, 276, 277, 278, 279], [⟨.ge, 0, 59⟩, ⟨.le, 0, 280⟩, ⟨.ge, 1, 59⟩, ⟨.le, 1, 69⟩, ⟨.ge, 2, 59⟩, ⟨.le, 2, 76⟩, ⟨.ge, 3, 59⟩, ⟨.le, 3, 22⟩, ⟨.ge, 6, 59⟩, ⟨.le, 6, 59⟩, ⟨.ge, 7, 281⟩, ⟨.le, 7, 90⟩, ⟨.ge, 8, 282⟩, ⟨.le, 8, 283⟩, ⟨.ge, 9, 102⟩, ⟨.le, 9, 106⟩, ⟨.ge, 10, 59⟩, ⟨.le, 10, 113⟩, ⟨.ge, 11, 117⟩, ⟨.le, 11, 121⟩, ⟨.ge, 12, 284⟩, ⟨.le, 12, 285⟩, ⟨.ge, 13, 59⟩, ⟨.le, 13, 136⟩, ⟨.ge, 14, 22⟩, ⟨.le, 14, 143⟩, ⟨.ge, 15, 147⟩, ⟨.le, 15, 151⟩, ⟨.ge, 16, 286⟩, ⟨.le, 16, 287⟩, ⟨.ge, 17, 59⟩, ⟨.le, 17, 151⟩, ⟨.ge, 18, 288⟩, ⟨.le, 18, 289⟩, ⟨.ge, 19, 290⟩, ⟨.le, 19, 289⟩, ⟨.ge, 20, 59⟩, ⟨.le, 20, 22⟩]⟩

def B0 : List Node := [.bin .mul 9 18, .lit 0x3ff0000000000000 (1) 1, .bin .mul 20 20, .bin .mul 10 23, .bin .sub 22 24, .bin .mul 21 25, .bin .mul 11 18, .bin .sub 18 19, .una .rcp 18, .bin .mul 28 29, .bin .mul 30 30, .bin .mul 12 12, .bin .add 31 32, .una .rcp 33, .bin .mul 31 34, .bin .mul 27 35, .bin .mul 13 23, .bin .add 22 37, .una .rcp 38, .bin .mul 36 39, .bin .add 26 40, .bin .sub 8 0, .bin .mul 41 42, .bin .sub 17 43, .bin .mul 1 14]
def B1 : List Node := [.bin .sub 44 45, .bin .mul 16 46, .bin .mul 14 16, .bin .add 7 48, .una .rcp 49, .bin .mul 47 50, .bin .add 1 51, .bin .mul 16 52, .bin .add 0 53, .bin .mul 14 52, .bin .add 43 55, .bin .mul 16 56, .bin .mul 52 57, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 60 59 22 59, .bin .sub 22 61, .lit 0x3faeb851eb851eb8 (3) 50, .bin .sub 0 63, .ite .gt 64 59 59 62, .una .neg 1, .ite .gt 66 59 22 59, .bin .sub 22 67, .lit 0x4004000000000000 (5) 2, .bin .sub 1 69]
def B2 : List Node := [.ite .gt 70 59 59 68, .ite .gt 65 59 71 59, .una .neg 2, .ite .gt 73 59 22 59, .bin .sub 22 74, .lit 0x409f400000000000 (2000) 1, .bin .sub 2 76, .ite .gt 77 59 59 75, .ite .gt 72 59 78 59, .una .neg 3, .ite .gt 80 59 22 59, .bin .sub 22 81, .bin .sub 3 22, .ite .gt 83 59 59 82, .ite .gt 79 59 84 59, .lit 0x3fb999999999999a (1) 10, .bin .sub 86 7, .ite .gt 87 59 22 59, .bin .sub 22 88, .lit 0x4039000000000000 (25) 1, .bin .sub 7 90, .ite .gt 91 59 59 89, .ite .gt 85 59 92 59, .lit 0x3f8eb851eb851eb8 (3) 200, .bin .sub 94 8]
def B3 : List Node := [.ite .gt 95 59 22 59, .bin .sub 22 96, .lit 0x3fb47ae147ae147b (2) 25, .bin .sub 8 98, .ite .gt 99 59 59 97, .ite .gt 93 59 100 59, .lit 0x411e848000000000 (500000) 1, .bin .sub 102 9, .ite .gt 103 59 22 59, .bin .sub 22 104, .lit 0x415e848000000000 (8000000) 1, .bin .sub 9 106, .ite .gt 107 59 59 105, .ite .gt 101 59 108 59, .una .neg 10, .ite .gt 110 59 22 59, .bin .sub 22 111, .lit 0x3fe0000000000000 (1) 2, .bin .sub 10 113, .ite .gt 114 59 59 112, .ite .gt 109 59 115 59, .lit 0x415312d000000000 (5000000) 1, .bin .sub 117 11, .ite .gt 118 59 22 59, .bin .sub 22 119]
def B4 : List Node := [.lit 0x419312d000000000 (80000000) 1, .bin .sub 11 121, .ite .gt 122 59 59 120, .ite .gt 116 59 123 59, .lit 0x3fa999999999999a (1) 20, .bin .sub 125 12, .ite .gt 126 59 22 59, .bin .sub 22 127, .lit 0x3fdccccccccccccd (9) 20, .bin .sub 12 129, .ite .gt 130 59 59 128, .ite .gt 124 59 131 59, .una .neg 13, .ite .gt 133 59 22 59, .bin .sub 22 134, .lit 0x3ff8000000000000 (3) 2, .bin .sub 13 136, .ite .gt 137 59 59 135, .ite .gt 132 59 138 59, .bin .sub 22 14, .ite .gt 140 59 22 59, .bin .sub 22 141, .lit 0x408f400000000000 (1000) 1, .bin .sub 14 143, .ite .gt 144 59 59 142]
def B5 : List Node := [.ite .gt 139 59 145 59, .lit 0x4059000000000000 (100) 1, .bin .sub 147 15, .ite .gt 148 59 22 59, .bin .sub 22 149, .lit 0x40bf400000000000 (8000) 1, .bin .sub 15 151, .ite .gt 152 59 59 150, .ite .gt 146 59 153 59, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 155 16, .ite .gt 156 59 22 59, .bin .sub 22 157, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 16 159, .ite .gt 160 59 59 158, .ite .gt 154 59 161 59, .una .neg 17, .ite .gt 163 59 22 59, .bin .sub 22 164, .bin .sub 17 151, .ite .gt 166 59 59 165, .ite .gt 162 59 167 59, .lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 169 18]
def B6 : List Node := [.ite .gt 170 59 22 59, .bin .sub 22 171, .lit 0x3f8cac083126e979 (7) 500, .bin .sub 18 173, .ite .gt 174 59 59 172, .ite .gt 168 59 175 59, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 177 19, .ite .gt 178 59 22 59, .bin .sub 22 179, .bin .sub 19 173, .ite .gt 181 59 59 180, .ite .gt 176 59 182 59, .una .neg 20, .ite .gt 184 59 22 59, .bin .sub 22 185, .bin .sub 20 22, .ite .gt 187 59 59 186, .ite .gt 183 59 188 59, .bin .mul 18 113, .bin .sub 190 19, .ite .gt 191 59 22 59, .bin .sub 22 192, .bin .sub 19 18, .ite .gt 194 59 59 193]
def B7 : List Node := [.ite .gt 189 59 195 59, .bin .sub 8 169, .bin .sub 197 0, .bin .sub 53 198, .ite .gt 199 59 22 59, .bin .sub 22 200, .ite .gt 196 59 201 59, .bin .mul 16 16, .bin .mul 41 203, .bin .sub 204 7, .ite .gt 205 59 22 59, .bin .sub 22 206, .ite .gt 202 59 207 59, .bin .sub 63 0, .bin .sub 53 209, .ite .gt 210 59 22 59, .bin .sub 22 211, .ite .gt 208 59 212 59, .bin .sub 66 51, .bin .sub 69 1, .bin .sub 51 215, .ite .gt 216 59 22 59, .bin .sub 22 217, .ite .gt 214 59 59 218, .ite .gt 213 59 219 59]
def B8 : List Node := [.bin .sub 76 2, .bin .sub 58 221, .ite .gt 222 59 22 59, .bin .sub 22 223, .ite .gt 220 59 224 59, .una .abs 0, .una .abs 1, .bin .add 226 227, .una .abs 2, .bin .add 228 229, .una .abs 3, .bin .add 230 231, .una .abs 6, .bin .add 232 233, .una .abs 7, .bin .add 234 235, .una .abs 8, .bin .add 236 237, .una .abs 9, .bin .add 238 239, .una .abs 10, .bin .add 240 241, .una .abs 11, .bin .add 242 243, .una .abs 12]
def B9 : List Node := [.bin .add 244 245, .una .abs 13, .bin .add 246 247, .una .abs 14, .bin .add 248 249, .una .abs 15, .bin .add 250 251, .una .abs 16, .bin .add 252 253, .una .abs 17, .bin .add 254 255, .una .abs 18, .bin .add 256 257, .una .abs 19, .bin .add 258 259, .una .abs 20, .bin .add 260 261, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 263 262, .ite .gt 264 59 22 59, .una .neg 6, .ite .gt 266 59 59 265, .ite .gt 6 59 59 267, .ite .gt 268 59 225 59, .ite .gt 269 59 54 0]
def B10 : List Node := [.ite .gt 269 59 52 1, .bin .add 2 58, .ite .gt 269 59 272 2, .bin .sub 15 56, .ite .gt 274 59 3 22, .ite .gt 269 59 275 3, .ite .gt 269 59 41 4, .ite .gt 269 59 56 5, .ite .gt 269 59 59 22, .lit 0x3faeb851eb851eb8 (1080863910568919) 18014398509481984, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3f8eb851eb851eb8 (1080863910568919) 72057594037927936, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fdccccccccccccd (8106479329266893) 18014398509481984, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3f8cac083126e979 (8070450532247929) 576460752303423488, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976]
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
  state : ∀ k < 7, f k = s k
  input : ∀ k < 14, f (7 + k) = u k
  rows : Rows f T0 21
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 21 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 21 ∧ Rows f T1 46 := rows_append B0 T1 21 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 46 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 46 ∧ Rows f T2 71 := rows_append B1 T2 46 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 71 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 71 ∧ Rows f T3 96 := rows_append B2 T3 71 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 96 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 96 ∧ Rows f T4 121 := rows_append B3 T4 96 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 121 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 121 ∧ Rows f T5 146 := rows_append B4 T5 121 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 146 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 146 ∧ Rows f T6 171 := rows_append B5 T6 146 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 171 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 171 ∧ Rows f T7 196 := rows_append B6 T7 171 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 196 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 196 ∧ Rows f T8 221 := rows_append B7 T8 196 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 221 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 221 ∧ Rows f T9 246 := rows_append B8 T9 221 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 246 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 246 ∧ Rows f T10 271 := rows_append B9 T10 246 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 271 := (k9 E).2
theorem S0 (E : Eqs s u f) : f 21 = f 9 * f 18 ∧ f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = f 20 * f 20 ∧ f 24 = f 10 * f 23 ∧ f 25 = f 22 - f 24 ∧ f 26 = f 21 * f 25 ∧ f 27 = f 11 * f 18 ∧ f 28 = f 18 - f 19 ∧ f 29 = (f 18)⁻¹ ∧ f 30 = f 28 * f 29 ∧ f 31 = f 30 * f 30 ∧ f 32 = f 12 * f 12 ∧ f 33 = f 31 + f 32 ∧ f 34 = (f 33)⁻¹ ∧ f 35 = f 31 * f 34 ∧ f 36 = f 27 * f 35 ∧ f 37 = f 13 * f 23 ∧ f 38 = f 22 + f 37 ∧ f 39 = (f 38)⁻¹ ∧ f 40 = f 36 * f 39 ∧ f 41 = f 26 + f 40 ∧ f 42 = f 8 - f 0 ∧ f 43 = f 41 * f 42 ∧ f 44 = f 17 - f 43 ∧ f 45 = f 1 * f 14 ∧ True := (k0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 9 * f 18 := (S0 E).1
theorem r22 (E : Eqs s u f) : f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.1
theorem r23 (E : Eqs s u f) : f 23 = f 20 * f 20 := (S0 E).2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 10 * f 23 := (S0 E).2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 22 - f 24 := (S0 E).2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 21 * f 25 := (S0 E).2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 11 * f 18 := (S0 E).2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 18 - f 19 := (S0 E).2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (f 18)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 28 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 30 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 12 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 31 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 33)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 31 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 27 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 13 * f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 22 + f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = (f 38)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 36 * f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 26 + f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 8 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 41 * f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 17 - f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 1 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 46 = f 44 - f 45 ∧ f 47 = f 16 * f 46 ∧ f 48 = f 14 * f 16 ∧ f 49 = f 7 + f 48 ∧ f 50 = (f 49)⁻¹ ∧ f 51 = f 47 * f 50 ∧ f 52 = f 1 + f 51 ∧ f 53 = f 16 * f 52 ∧ f 54 = f 0 + f 53 ∧ f 55 = f 14 * f 52 ∧ f 56 = f 43 + f 55 ∧ f 57 = f 16 * f 56 ∧ f 58 = f 52 * f 57 ∧ f 59 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 60 = -f 0 ∧ f 61 = sel (f 59 < f 60) (f 22) (f 59) ∧ f 62 = f 22 - f 61 ∧ f 63 = (((3) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 64 = f 0 - f 63 ∧ f 65 = sel (f 59 < f 64) (f 59) (f 62) ∧ f 66 = -f 1 ∧ f 67 = sel (f 59 < f 66) (f 22) (f 59) ∧ f 68 = f 22 - f 67 ∧ f 69 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 70 = f 1 - f 69 ∧ True := (k1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 44 - f 45 := (S1 E).1
theorem r47 (E : Eqs s u f) : f 47 = f 16 * f 46 := (S1 E).2.1
theorem r48 (E : Eqs s u f) : f 48 = f 14 * f 16 := (S1 E).2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 7 + f 48 := (S1 E).2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (f 49)⁻¹ := (S1 E).2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 47 * f 50 := (S1 E).2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 1 + f 51 := (S1 E).2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 16 * f 52 := (S1 E).2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 0 + f 53 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 14 * f 52 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 43 + f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 16 * f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 52 * f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 59 < f 60) (f 22) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 22 - f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((3) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 0 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 59 < f 64) (f 59) (f 62) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 59 < f 66) (f 22) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 22 - f 67 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = (((5) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 1 - f 69 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 71 = sel (f 59 < f 70) (f 59) (f 68) ∧ f 72 = sel (f 59 < f 65) (f 71) (f 59) ∧ f 73 = -f 2 ∧ f 74 = sel (f 59 < f 73) (f 22) (f 59) ∧ f 75 = f 22 - f 74 ∧ f 76 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = f 2 - f 76 ∧ f 78 = sel (f 59 < f 77) (f 59) (f 75) ∧ f 79 = sel (f 59 < f 72) (f 78) (f 59) ∧ f 80 = -f 3 ∧ f 81 = sel (f 59 < f 80) (f 22) (f 59) ∧ f 82 = f 22 - f 81 ∧ f 83 = f 3 - f 22 ∧ f 84 = sel (f 59 < f 83) (f 59) (f 82) ∧ f 85 = sel (f 59 < f 79) (f 84) (f 59) ∧ f 86 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 87 = f 86 - f 7 ∧ f 88 = sel (f 59 < f 87) (f 22) (f 59) ∧ f 89 = f 22 - f 88 ∧ f 90 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 91 = f 7 - f 90 ∧ f 92 = sel (f 59 < f 91) (f 59) (f 89) ∧ f 93 = sel (f 59 < f 85) (f 92) (f 59) ∧ f 94 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 95 = f 94 - f 8 ∧ True := (k2 E).1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 59 < f 70) (f 59) (f 68) := (S2 E).1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 59 < f 65) (f 71) (f 59) := (S2 E).2.1
theorem r73 (E : Eqs s u f) : f 73 = -f 2 := (S2 E).2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 59 < f 73) (f 22) (f 59) := (S2 E).2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 22 - f 74 := (S2 E).2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 2 - f 76 := (S2 E).2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 59 < f 77) (f 59) (f 75) := (S2 E).2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 59 < f 72) (f 78) (f 59) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = -f 3 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 59 < f 80) (f 22) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 22 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 3 - f 22 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 59 < f 83) (f 59) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 59 < f 79) (f 84) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 86 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 59 < f 87) (f 22) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 22 - f 88 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = (((25) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 7 - f 90 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 59 < f 91) (f 59) (f 89) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 59 < f 85) (f 92) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = (((3) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 94 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 96 = sel (f 59 < f 95) (f 22) (f 59) ∧ f 97 = f 22 - f 96 ∧ f 98 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 99 = f 8 - f 98 ∧ f 100 = sel (f 59 < f 99) (f 59) (f 97) ∧ f 101 = sel (f 59 < f 93) (f 100) (f 59) ∧ f 102 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 103 = f 102 - f 9 ∧ f 104 = sel (f 59 < f 103) (f 22) (f 59) ∧ f 105 = f 22 - f 104 ∧ f 106 = (((8000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 107 = f 9 - f 106 ∧ f 108 = sel (f 59 < f 107) (f 59) (f 105) ∧ f 109 = sel (f 59 < f 101) (f 108) (f 59) ∧ f 110 = -f 10 ∧ f 111 = sel (f 59 < f 110) (f 22) (f 59) ∧ f 112 = f 22 - f 111 ∧ f 113 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 114 = f 10 - f 113 ∧ f 115 = sel (f 59 < f 114) (f 59) (f 112) ∧ f 116 = sel (f 59 < f 109) (f 115) (f 59) ∧ f 117 = (((5000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 118 = f 117 - f 11 ∧ f 119 = sel (f 59 < f 118) (f 22) (f 59) ∧ f 120 = f 22 - f 119 ∧ True := (k3 E).1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 59 < f 95) (f 22) (f 59) := (S3 E).1
theorem r97 (E : Eqs s u f) : f 97 = f 22 - f 96 := (S3 E).2.1
theorem r98 (E : Eqs s u f) : f 98 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 8 - f 98 := (S3 E).2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 59 < f 99) (f 59) (f 97) := (S3 E).2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 59 < f 93) (f 100) (f 59) := (S3 E).2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((500000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 102 - f 9 := (S3 E).2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 59 < f 103) (f 22) (f 59) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 22 - f 104 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((8000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 9 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 59 < f 107) (f 59) (f 105) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 59 < f 101) (f 108) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = -f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 59 < f 110) (f 22) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 22 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 10 - f 113 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 59 < f 114) (f 59) (f 112) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 59 < f 109) (f 115) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = (((5000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 117 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 59 < f 118) (f 22) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 22 - f 119 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 121 = (((80000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 122 = f 11 - f 121 ∧ f 123 = sel (f 59 < f 122) (f 59) (f 120) ∧ f 124 = sel (f 59 < f 116) (f 123) (f 59) ∧ f 125 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 126 = f 125 - f 12 ∧ f 127 = sel (f 59 < f 126) (f 22) (f 59) ∧ f 128 = f 22 - f 127 ∧ f 129 = (((9) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 130 = f 12 - f 129 ∧ f 131 = sel (f 59 < f 130) (f 59) (f 128) ∧ f 132 = sel (f 59 < f 124) (f 131) (f 59) ∧ f 133 = -f 13 ∧ f 134 = sel (f 59 < f 133) (f 22) (f 59) ∧ f 135 = f 22 - f 134 ∧ f 136 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 137 = f 13 - f 136 ∧ f 138 = sel (f 59 < f 137) (f 59) (f 135) ∧ f 139 = sel (f 59 < f 132) (f 138) (f 59) ∧ f 140 = f 22 - f 14 ∧ f 141 = sel (f 59 < f 140) (f 22) (f 59) ∧ f 142 = f 22 - f 141 ∧ f 143 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 144 = f 14 - f 143 ∧ f 145 = sel (f 59 < f 144) (f 59) (f 142) ∧ True := (k4 E).1
theorem r121 (E : Eqs s u f) : f 121 = (((80000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).1
theorem r122 (E : Eqs s u f) : f 122 = f 11 - f 121 := (S4 E).2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 59 < f 122) (f 59) (f 120) := (S4 E).2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 59 < f 116) (f 123) (f 59) := (S4 E).2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 125 - f 12 := (S4 E).2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 59 < f 126) (f 22) (f 59) := (S4 E).2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 22 - f 127 := (S4 E).2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((9) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 12 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 59 < f 130) (f 59) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 59 < f 124) (f 131) (f 59) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = -f 13 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 59 < f 133) (f 22) (f 59) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 22 - f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 13 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 59 < f 137) (f 59) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 59 < f 132) (f 138) (f 59) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 22 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 59 < f 140) (f 22) (f 59) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 22 - f 141 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 14 - f 143 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 59 < f 144) (f 59) (f 142) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 146 = sel (f 59 < f 139) (f 145) (f 59) ∧ f 147 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 148 = f 147 - f 15 ∧ f 149 = sel (f 59 < f 148) (f 22) (f 59) ∧ f 150 = f 22 - f 149 ∧ f 151 = (((8000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 152 = f 15 - f 151 ∧ f 153 = sel (f 59 < f 152) (f 59) (f 150) ∧ f 154 = sel (f 59 < f 146) (f 153) (f 59) ∧ f 155 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 156 = f 155 - f 16 ∧ f 157 = sel (f 59 < f 156) (f 22) (f 59) ∧ f 158 = f 22 - f 157 ∧ f 159 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 160 = f 16 - f 159 ∧ f 161 = sel (f 59 < f 160) (f 59) (f 158) ∧ f 162 = sel (f 59 < f 154) (f 161) (f 59) ∧ f 163 = -f 17 ∧ f 164 = sel (f 59 < f 163) (f 22) (f 59) ∧ f 165 = f 22 - f 164 ∧ f 166 = f 17 - f 151 ∧ f 167 = sel (f 59 < f 166) (f 59) (f 165) ∧ f 168 = sel (f 59 < f 162) (f 167) (f 59) ∧ f 169 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 170 = f 169 - f 18 ∧ True := (k5 E).1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 59 < f 139) (f 145) (f 59) := (S5 E).1
theorem r147 (E : Eqs s u f) : f 147 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.1
theorem r148 (E : Eqs s u f) : f 148 = f 147 - f 15 := (S5 E).2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 59 < f 148) (f 22) (f 59) := (S5 E).2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 22 - f 149 := (S5 E).2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (((8000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 15 - f 151 := (S5 E).2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 59 < f 152) (f 59) (f 150) := (S5 E).2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 59 < f 146) (f 153) (f 59) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 155 - f 16 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 59 < f 156) (f 22) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 22 - f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 16 - f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 59 < f 160) (f 59) (f 158) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 59 < f 154) (f 161) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = -f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 59 < f 163) (f 22) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 22 - f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 17 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 59 < f 166) (f 59) (f 165) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 59 < f 162) (f 167) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 169 - f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 171 = sel (f 59 < f 170) (f 22) (f 59) ∧ f 172 = f 22 - f 171 ∧ f 173 = (((7) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 174 = f 18 - f 173 ∧ f 175 = sel (f 59 < f 174) (f 59) (f 172) ∧ f 176 = sel (f 59 < f 168) (f 175) (f 59) ∧ f 177 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 178 = f 177 - f 19 ∧ f 179 = sel (f 59 < f 178) (f 22) (f 59) ∧ f 180 = f 22 - f 179 ∧ f 181 = f 19 - f 173 ∧ f 182 = sel (f 59 < f 181) (f 59) (f 180) ∧ f 183 = sel (f 59 < f 176) (f 182) (f 59) ∧ f 184 = -f 20 ∧ f 185 = sel (f 59 < f 184) (f 22) (f 59) ∧ f 186 = f 22 - f 185 ∧ f 187 = f 20 - f 22 ∧ f 188 = sel (f 59 < f 187) (f 59) (f 186) ∧ f 189 = sel (f 59 < f 183) (f 188) (f 59) ∧ f 190 = f 18 * f 113 ∧ f 191 = f 190 - f 19 ∧ f 192 = sel (f 59 < f 191) (f 22) (f 59) ∧ f 193 = f 22 - f 192 ∧ f 194 = f 19 - f 18 ∧ f 195 = sel (f 59 < f 194) (f 59) (f 193) ∧ True := (k6 E).1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 59 < f 170) (f 22) (f 59) := (S6 E).1
theorem r172 (E : Eqs s u f) : f 172 = f 22 - f 171 := (S6 E).2.1
theorem r173 (E : Eqs s u f) : f 173 = (((7) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S6 E).2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 18 - f 173 := (S6 E).2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 59 < f 174) (f 59) (f 172) := (S6 E).2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = sel (f 59 < f 168) (f 175) (f 59) := (S6 E).2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 177 - f 19 := (S6 E).2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 59 < f 178) (f 22) (f 59) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 22 - f 179 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 19 - f 173 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 59 < f 181) (f 59) (f 180) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 59 < f 176) (f 182) (f 59) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = -f 20 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 59 < f 184) (f 22) (f 59) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 22 - f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 20 - f 22 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 59 < f 187) (f 59) (f 186) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 59 < f 183) (f 188) (f 59) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 18 * f 113 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 190 - f 19 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 59 < f 191) (f 22) (f 59) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 22 - f 192 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 19 - f 18 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 59 < f 194) (f 59) (f 193) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 196 = sel (f 59 < f 189) (f 195) (f 59) ∧ f 197 = f 8 - f 169 ∧ f 198 = f 197 - f 0 ∧ f 199 = f 53 - f 198 ∧ f 200 = sel (f 59 < f 199) (f 22) (f 59) ∧ f 201 = f 22 - f 200 ∧ f 202 = sel (f 59 < f 196) (f 201) (f 59) ∧ f 203 = f 16 * f 16 ∧ f 204 = f 41 * f 203 ∧ f 205 = f 204 - f 7 ∧ f 206 = sel (f 59 < f 205) (f 22) (f 59) ∧ f 207 = f 22 - f 206 ∧ f 208 = sel (f 59 < f 202) (f 207) (f 59) ∧ f 209 = f 63 - f 0 ∧ f 210 = f 53 - f 209 ∧ f 211 = sel (f 59 < f 210) (f 22) (f 59) ∧ f 212 = f 22 - f 211 ∧ f 213 = sel (f 59 < f 208) (f 212) (f 59) ∧ f 214 = f 66 - f 51 ∧ f 215 = f 69 - f 1 ∧ f 216 = f 51 - f 215 ∧ f 217 = sel (f 59 < f 216) (f 22) (f 59) ∧ f 218 = f 22 - f 217 ∧ f 219 = sel (f 59 < f 214) (f 59) (f 218) ∧ f 220 = sel (f 59 < f 213) (f 219) (f 59) ∧ True := (k7 E).1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 59 < f 189) (f 195) (f 59) := (S7 E).1
theorem r197 (E : Eqs s u f) : f 197 = f 8 - f 169 := (S7 E).2.1
theorem r198 (E : Eqs s u f) : f 198 = f 197 - f 0 := (S7 E).2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 53 - f 198 := (S7 E).2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 59 < f 199) (f 22) (f 59) := (S7 E).2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 22 - f 200 := (S7 E).2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 59 < f 196) (f 201) (f 59) := (S7 E).2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 16 * f 16 := (S7 E).2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 41 * f 203 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 204 - f 7 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 59 < f 205) (f 22) (f 59) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 22 - f 206 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 59 < f 202) (f 207) (f 59) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 63 - f 0 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 53 - f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 59 < f 210) (f 22) (f 59) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 22 - f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = sel (f 59 < f 208) (f 212) (f 59) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 66 - f 51 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 69 - f 1 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 51 - f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 59 < f 216) (f 22) (f 59) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = f 22 - f 217 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = sel (f 59 < f 214) (f 59) (f 218) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = sel (f 59 < f 213) (f 219) (f 59) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 221 = f 76 - f 2 ∧ f 222 = f 58 - f 221 ∧ f 223 = sel (f 59 < f 222) (f 22) (f 59) ∧ f 224 = f 22 - f 223 ∧ f 225 = sel (f 59 < f 220) (f 224) (f 59) ∧ f 226 = |f 0| ∧ f 227 = |f 1| ∧ f 228 = f 226 + f 227 ∧ f 229 = |f 2| ∧ f 230 = f 228 + f 229 ∧ f 231 = |f 3| ∧ f 232 = f 230 + f 231 ∧ f 233 = |f 6| ∧ f 234 = f 232 + f 233 ∧ f 235 = |f 7| ∧ f 236 = f 234 + f 235 ∧ f 237 = |f 8| ∧ f 238 = f 236 + f 237 ∧ f 239 = |f 9| ∧ f 240 = f 238 + f 239 ∧ f 241 = |f 10| ∧ f 242 = f 240 + f 241 ∧ f 243 = |f 11| ∧ f 244 = f 242 + f 243 ∧ f 245 = |f 12| ∧ True := (k8 E).1
theorem r221 (E : Eqs s u f) : f 221 = f 76 - f 2 := (S8 E).1
theorem r222 (E : Eqs s u f) : f 222 = f 58 - f 221 := (S8 E).2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 59 < f 222) (f 22) (f 59) := (S8 E).2.2.1
theorem r224 (E : Eqs s u f) : f 224 = f 22 - f 223 := (S8 E).2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 59 < f 220) (f 224) (f 59) := (S8 E).2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = |f 0| := (S8 E).2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = |f 1| := (S8 E).2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 226 + f 227 := (S8 E).2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = |f 2| := (S8 E).2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 228 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = |f 3| := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = f 230 + f 231 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = |f 6| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = f 232 + f 233 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = |f 7| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = f 234 + f 235 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = |f 8| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = f 236 + f 237 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = |f 9| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = f 238 + f 239 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = |f 10| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = f 240 + f 241 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = |f 11| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = f 242 + f 243 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = |f 12| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 246 = f 244 + f 245 ∧ f 247 = |f 13| ∧ f 248 = f 246 + f 247 ∧ f 249 = |f 14| ∧ f 250 = f 248 + f 249 ∧ f 251 = |f 15| ∧ f 252 = f 250 + f 251 ∧ f 253 = |f 16| ∧ f 254 = f 252 + f 253 ∧ f 255 = |f 17| ∧ f 256 = f 254 + f 255 ∧ f 257 = |f 18| ∧ f 258 = f 256 + f 257 ∧ f 259 = |f 19| ∧ f 260 = f 258 + f 259 ∧ f 261 = |f 20| ∧ f 262 = f 260 + f 261 ∧ f 263 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 264 = f 263 - f 262 ∧ f 265 = sel (f 59 < f 264) (f 22) (f 59) ∧ f 266 = -f 6 ∧ f 267 = sel (f 59 < f 266) (f 59) (f 265) ∧ f 268 = sel (f 59 < f 6) (f 59) (f 267) ∧ f 269 = sel (f 59 < f 268) (f 225) (f 59) ∧ f 270 = sel (f 59 < f 269) (f 54) (f 0) ∧ True := (k9 E).1
theorem r246 (E : Eqs s u f) : f 246 = f 244 + f 245 := (S9 E).1
theorem r247 (E : Eqs s u f) : f 247 = |f 13| := (S9 E).2.1
theorem r248 (E : Eqs s u f) : f 248 = f 246 + f 247 := (S9 E).2.2.1
theorem r249 (E : Eqs s u f) : f 249 = |f 14| := (S9 E).2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = f 248 + f 249 := (S9 E).2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = |f 15| := (S9 E).2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = f 250 + f 251 := (S9 E).2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = |f 16| := (S9 E).2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = f 252 + f 253 := (S9 E).2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = |f 17| := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = f 254 + f 255 := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = |f 18| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = f 256 + f 257 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = |f 19| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = f 258 + f 259 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = |f 20| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r262 (E : Eqs s u f) : f 262 = f 260 + f 261 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = f 263 - f 262 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = sel (f 59 < f 264) (f 22) (f 59) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = -f 6 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = sel (f 59 < f 266) (f 59) (f 265) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = sel (f 59 < f 6) (f 59) (f 267) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = sel (f 59 < f 268) (f 225) (f 59) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r270 (E : Eqs s u f) : f 270 = sel (f 59 < f 269) (f 54) (f 0) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 271 = sel (f 59 < f 269) (f 52) (f 1) ∧ f 272 = f 2 + f 58 ∧ f 273 = sel (f 59 < f 269) (f 272) (f 2) ∧ f 274 = f 15 - f 56 ∧ f 275 = sel (f 59 < f 274) (f 3) (f 22) ∧ f 276 = sel (f 59 < f 269) (f 275) (f 3) ∧ f 277 = sel (f 59 < f 269) (f 41) (f 4) ∧ f 278 = sel (f 59 < f 269) (f 56) (f 5) ∧ f 279 = sel (f 59 < f 269) (f 59) (f 22) ∧ f 280 = (((1080863910568919) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 281 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 282 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 283 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 284 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 285 = (((8106479329266893) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 286 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 287 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 288 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 289 = (((8070450532247929) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 290 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ True := a10 E
theorem r271 (E : Eqs s u f) : f 271 = sel (f 59 < f 269) (f 52) (f 1) := (S10 E).1
theorem r272 (E : Eqs s u f) : f 272 = f 2 + f 58 := (S10 E).2.1
theorem r273 (E : Eqs s u f) : f 273 = sel (f 59 < f 269) (f 272) (f 2) := (S10 E).2.2.1
theorem r274 (E : Eqs s u f) : f 274 = f 15 - f 56 := (S10 E).2.2.2.1
theorem r275 (E : Eqs s u f) : f 275 = sel (f 59 < f 274) (f 3) (f 22) := (S10 E).2.2.2.2.1
theorem r276 (E : Eqs s u f) : f 276 = sel (f 59 < f 269) (f 275) (f 3) := (S10 E).2.2.2.2.2.1
theorem r277 (E : Eqs s u f) : f 277 = sel (f 59 < f 269) (f 41) (f 4) := (S10 E).2.2.2.2.2.2.1
theorem r278 (E : Eqs s u f) : f 278 = sel (f 59 < f 269) (f 56) (f 5) := (S10 E).2.2.2.2.2.2.2.1
theorem r279 (E : Eqs s u f) : f 279 = sel (f 59 < f 269) (f 59) (f 22) := (S10 E).2.2.2.2.2.2.2.2.1
theorem r280 (E : Eqs s u f) : f 280 = (((1080863910568919) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.1
theorem r281 (E : Eqs s u f) : f 281 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.1
theorem r282 (E : Eqs s u f) : f 282 = (((1080863910568919) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r283 (E : Eqs s u f) : f 283 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r284 (E : Eqs s u f) : f 284 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r285 (E : Eqs s u f) : f 285 = (((8106479329266893) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r286 (E : Eqs s u f) : f 286 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r287 (E : Eqs s u f) : f 287 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r288 (E : Eqs s u f) : f 288 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r289 (E : Eqs s u f) : f 289 = (((8070450532247929) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r290 (E : Eqs s u f) : f 290 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l18 (E : Eqs s u f) : f 18 = (u 11) := E.input 11 (by decide)
theorem l19 (E : Eqs s u f) : f 19 = (u 12) := E.input 12 (by decide)
theorem l20 (E : Eqs s u f) : f 20 = (u 13) := E.input 13 (by decide)
theorem n22 (E : Eqs s u f) : f 22 = (1:ℝ) := lit_of (r22 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (0:ℝ) := lit_of (r59 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (3/50:ℝ) := lit_of (r63 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (5/2:ℝ) := lit_of (r69 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (2000:ℝ) := lit_of (r76 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (1/10:ℝ) := lit_of (r86 E) (by norm_num)
theorem n90 (E : Eqs s u f) : f 90 = (25:ℝ) := lit_of (r90 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (3/200:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (2/25:ℝ) := lit_of (r98 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (500000:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (8000000:ℝ) := lit_of (r106 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (1/2:ℝ) := lit_of (r113 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (5000000:ℝ) := lit_of (r117 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (80000000:ℝ) := lit_of (r121 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (1/20:ℝ) := lit_of (r125 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (9/20:ℝ) := lit_of (r129 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (3/2:ℝ) := lit_of (r136 E) (by norm_num)
theorem n143 (E : Eqs s u f) : f 143 = (1000:ℝ) := lit_of (r143 E) (by norm_num)
theorem n147 (E : Eqs s u f) : f 147 = (100:ℝ) := lit_of (r147 E) (by norm_num)
theorem n151 (E : Eqs s u f) : f 151 = (8000:ℝ) := lit_of (r151 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (1/10000:ℝ) := lit_of (r155 E) (by norm_num)
theorem n159 (E : Eqs s u f) : f 159 = (1/50:ℝ) := lit_of (r159 E) (by norm_num)
theorem n169 (E : Eqs s u f) : f 169 = (1/500:ℝ) := lit_of (r169 E) (by norm_num)
theorem n173 (E : Eqs s u f) : f 173 = (7/500:ℝ) := lit_of (r173 E) (by norm_num)
theorem n177 (E : Eqs s u f) : f 177 = (1/1000:ℝ) := lit_of (r177 E) (by norm_num)
theorem n263 (E : Eqs s u f) : f 263 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r263 E) (by norm_num)
theorem n280 (E : Eqs s u f) : f 280 = (1080863910568919/18014398509481984:ℝ) := lit_of (r280 E) (by norm_num)
theorem n281 (E : Eqs s u f) : f 281 = (3602879701896397/36028797018963968:ℝ) := lit_of (r281 E) (by norm_num)
theorem n282 (E : Eqs s u f) : f 282 = (1080863910568919/72057594037927936:ℝ) := lit_of (r282 E) (by norm_num)
theorem n283 (E : Eqs s u f) : f 283 = (5764607523034235/72057594037927936:ℝ) := lit_of (r283 E) (by norm_num)
theorem n284 (E : Eqs s u f) : f 284 = (3602879701896397/72057594037927936:ℝ) := lit_of (r284 E) (by norm_num)
theorem n285 (E : Eqs s u f) : f 285 = (8106479329266893/18014398509481984:ℝ) := lit_of (r285 E) (by norm_num)
theorem n286 (E : Eqs s u f) : f 286 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r286 E) (by norm_num)
theorem n287 (E : Eqs s u f) : f 287 = (5764607523034235/288230376151711744:ℝ) := lit_of (r287 E) (by norm_num)
theorem n288 (E : Eqs s u f) : f 288 = (1152921504606847/576460752303423488:ℝ) := lit_of (r288 E) (by norm_num)
theorem n289 (E : Eqs s u f) : f 289 = (8070450532247929/576460752303423488:ℝ) := lit_of (r289 E) (by norm_num)
theorem n290 (E : Eqs s u f) : f 290 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r290 E) (by norm_num)
def P61 (f : ℕ → ℝ) : Prop := (f 59 < f 60)
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_if (r61 E) (n22 E) (n59 E) Iff.rfl
def P62 (f : ℕ → ℝ) : Prop := ¬P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_not (r62 E) (n22 E) (b61 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 64) ∧ P62 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n59 E) (b62 E)
def P67 (f : ℕ → ℝ) : Prop := (f 59 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n22 E) (n59 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n22 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 70) ∧ P68 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and_not (r71 E) Iff.rfl (n59 E) (b68 E)
def P72 (f : ℕ → ℝ) : Prop := P65 f ∧ P71 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and (r72 E) ((gt_zero (n59 E) rfl).trans (says_pos (b65 E))) (b71 E) (n59 E)
def P74 (f : ℕ → ℝ) : Prop := (f 59 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n22 E) (n59 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n22 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n59 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := P72 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n59 E) rfl).trans (says_pos (b72 E))) (b78 E) (n59 E)
def P81 (f : ℕ → ℝ) : Prop := (f 59 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n22 E) (n59 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n22 E) (b81 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 83) ∧ P82 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n59 E) (b82 E)
def P85 (f : ℕ → ℝ) : Prop := P79 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n59 E) rfl).trans (says_pos (b79 E))) (b84 E) (n59 E)
def P88 (f : ℕ → ℝ) : Prop := (f 59 < f 87)
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_if (r88 E) (n22 E) (n59 E) Iff.rfl
def P89 (f : ℕ → ℝ) : Prop := ¬P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_not (r89 E) (n22 E) (b88 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 91) ∧ P89 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n59 E) (b89 E)
def P93 (f : ℕ → ℝ) : Prop := P85 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n59 E) rfl).trans (says_pos (b85 E))) (b92 E) (n59 E)
def P96 (f : ℕ → ℝ) : Prop := (f 59 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n22 E) (n59 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n22 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n59 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := P93 f ∧ P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and (r101 E) ((gt_zero (n59 E) rfl).trans (says_pos (b93 E))) (b100 E) (n59 E)
def P104 (f : ℕ → ℝ) : Prop := (f 59 < f 103)
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_if (r104 E) (n22 E) (n59 E) Iff.rfl
def P105 (f : ℕ → ℝ) : Prop := ¬P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_not (r105 E) (n22 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 107) ∧ P105 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n59 E) (b105 E)
def P109 (f : ℕ → ℝ) : Prop := P101 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n59 E) rfl).trans (says_pos (b101 E))) (b108 E) (n59 E)
def P111 (f : ℕ → ℝ) : Prop := (f 59 < f 110)
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_if (r111 E) (n22 E) (n59 E) Iff.rfl
def P112 (f : ℕ → ℝ) : Prop := ¬P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_not (r112 E) (n22 E) (b111 E)
def P115 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 114) ∧ P112 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and_not (r115 E) Iff.rfl (n59 E) (b112 E)
def P116 (f : ℕ → ℝ) : Prop := P109 f ∧ P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and (r116 E) ((gt_zero (n59 E) rfl).trans (says_pos (b109 E))) (b115 E) (n59 E)
def P119 (f : ℕ → ℝ) : Prop := (f 59 < f 118)
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_if (r119 E) (n22 E) (n59 E) Iff.rfl
def P120 (f : ℕ → ℝ) : Prop := ¬P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_not (r120 E) (n22 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 122) ∧ P120 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and_not (r123 E) Iff.rfl (n59 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := P116 f ∧ P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and (r124 E) ((gt_zero (n59 E) rfl).trans (says_pos (b116 E))) (b123 E) (n59 E)
def P127 (f : ℕ → ℝ) : Prop := (f 59 < f 126)
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_if (r127 E) (n22 E) (n59 E) Iff.rfl
def P128 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_not (r128 E) (n22 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 130) ∧ P128 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and_not (r131 E) Iff.rfl (n59 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := P124 f ∧ P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and (r132 E) ((gt_zero (n59 E) rfl).trans (says_pos (b124 E))) (b131 E) (n59 E)
def P134 (f : ℕ → ℝ) : Prop := (f 59 < f 133)
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_if (r134 E) (n22 E) (n59 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_not (r135 E) (n22 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 137) ∧ P135 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n59 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := P132 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n59 E) rfl).trans (says_pos (b132 E))) (b138 E) (n59 E)
def P141 (f : ℕ → ℝ) : Prop := (f 59 < f 140)
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_if (r141 E) (n22 E) (n59 E) Iff.rfl
def P142 (f : ℕ → ℝ) : Prop := ¬P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_not (r142 E) (n22 E) (b141 E)
def P145 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 144) ∧ P142 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and_not (r145 E) Iff.rfl (n59 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := P139 f ∧ P145 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and (r146 E) ((gt_zero (n59 E) rfl).trans (says_pos (b139 E))) (b145 E) (n59 E)
def P149 (f : ℕ → ℝ) : Prop := (f 59 < f 148)
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_if (r149 E) (n22 E) (n59 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_not (r150 E) (n22 E) (b149 E)
def P153 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 152) ∧ P150 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and_not (r153 E) Iff.rfl (n59 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := P146 f ∧ P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and (r154 E) ((gt_zero (n59 E) rfl).trans (says_pos (b146 E))) (b153 E) (n59 E)
def P157 (f : ℕ → ℝ) : Prop := (f 59 < f 156)
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_if (r157 E) (n22 E) (n59 E) Iff.rfl
def P158 (f : ℕ → ℝ) : Prop := ¬P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_not (r158 E) (n22 E) (b157 E)
def P161 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 160) ∧ P158 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and_not (r161 E) Iff.rfl (n59 E) (b158 E)
def P162 (f : ℕ → ℝ) : Prop := P154 f ∧ P161 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_and (r162 E) ((gt_zero (n59 E) rfl).trans (says_pos (b154 E))) (b161 E) (n59 E)
def P164 (f : ℕ → ℝ) : Prop := (f 59 < f 163)
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_if (r164 E) (n22 E) (n59 E) Iff.rfl
def P165 (f : ℕ → ℝ) : Prop := ¬P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_not (r165 E) (n22 E) (b164 E)
def P167 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 166) ∧ P165 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_and_not (r167 E) Iff.rfl (n59 E) (b165 E)
def P168 (f : ℕ → ℝ) : Prop := P162 f ∧ P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and (r168 E) ((gt_zero (n59 E) rfl).trans (says_pos (b162 E))) (b167 E) (n59 E)
def P171 (f : ℕ → ℝ) : Prop := (f 59 < f 170)
theorem b171 (E : Eqs s u f) : Says (f 171) (P171 f) := says_if (r171 E) (n22 E) (n59 E) Iff.rfl
def P172 (f : ℕ → ℝ) : Prop := ¬P171 f
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_not (r172 E) (n22 E) (b171 E)
def P175 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 174) ∧ P172 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and_not (r175 E) Iff.rfl (n59 E) (b172 E)
def P176 (f : ℕ → ℝ) : Prop := P168 f ∧ P175 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_and (r176 E) ((gt_zero (n59 E) rfl).trans (says_pos (b168 E))) (b175 E) (n59 E)
def P179 (f : ℕ → ℝ) : Prop := (f 59 < f 178)
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_if (r179 E) (n22 E) (n59 E) Iff.rfl
def P180 (f : ℕ → ℝ) : Prop := ¬P179 f
theorem b180 (E : Eqs s u f) : Says (f 180) (P180 f) := says_not (r180 E) (n22 E) (b179 E)
def P182 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 181) ∧ P180 f
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_and_not (r182 E) Iff.rfl (n59 E) (b180 E)
def P183 (f : ℕ → ℝ) : Prop := P176 f ∧ P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_and (r183 E) ((gt_zero (n59 E) rfl).trans (says_pos (b176 E))) (b182 E) (n59 E)
def P185 (f : ℕ → ℝ) : Prop := (f 59 < f 184)
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_if (r185 E) (n22 E) (n59 E) Iff.rfl
def P186 (f : ℕ → ℝ) : Prop := ¬P185 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_not (r186 E) (n22 E) (b185 E)
def P188 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 187) ∧ P186 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and_not (r188 E) Iff.rfl (n59 E) (b186 E)
def P189 (f : ℕ → ℝ) : Prop := P183 f ∧ P188 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_and (r189 E) ((gt_zero (n59 E) rfl).trans (says_pos (b183 E))) (b188 E) (n59 E)
def P192 (f : ℕ → ℝ) : Prop := (f 59 < f 191)
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_if (r192 E) (n22 E) (n59 E) Iff.rfl
def P193 (f : ℕ → ℝ) : Prop := ¬P192 f
theorem b193 (E : Eqs s u f) : Says (f 193) (P193 f) := says_not (r193 E) (n22 E) (b192 E)
def P195 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 194) ∧ P193 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and_not (r195 E) Iff.rfl (n59 E) (b193 E)
def P196 (f : ℕ → ℝ) : Prop := P189 f ∧ P195 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and (r196 E) ((gt_zero (n59 E) rfl).trans (says_pos (b189 E))) (b195 E) (n59 E)
def P200 (f : ℕ → ℝ) : Prop := (f 59 < f 199)
theorem b200 (E : Eqs s u f) : Says (f 200) (P200 f) := says_if (r200 E) (n22 E) (n59 E) Iff.rfl
def P201 (f : ℕ → ℝ) : Prop := ¬P200 f
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_not (r201 E) (n22 E) (b200 E)
def P202 (f : ℕ → ℝ) : Prop := P196 f ∧ P201 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_and (r202 E) ((gt_zero (n59 E) rfl).trans (says_pos (b196 E))) (b201 E) (n59 E)
def P206 (f : ℕ → ℝ) : Prop := (f 59 < f 205)
theorem b206 (E : Eqs s u f) : Says (f 206) (P206 f) := says_if (r206 E) (n22 E) (n59 E) Iff.rfl
def P207 (f : ℕ → ℝ) : Prop := ¬P206 f
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_not (r207 E) (n22 E) (b206 E)
def P208 (f : ℕ → ℝ) : Prop := P202 f ∧ P207 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_and (r208 E) ((gt_zero (n59 E) rfl).trans (says_pos (b202 E))) (b207 E) (n59 E)
def P211 (f : ℕ → ℝ) : Prop := (f 59 < f 210)
theorem b211 (E : Eqs s u f) : Says (f 211) (P211 f) := says_if (r211 E) (n22 E) (n59 E) Iff.rfl
def P212 (f : ℕ → ℝ) : Prop := ¬P211 f
theorem b212 (E : Eqs s u f) : Says (f 212) (P212 f) := says_not (r212 E) (n22 E) (b211 E)
def P213 (f : ℕ → ℝ) : Prop := P208 f ∧ P212 f
theorem b213 (E : Eqs s u f) : Says (f 213) (P213 f) := says_and (r213 E) ((gt_zero (n59 E) rfl).trans (says_pos (b208 E))) (b212 E) (n59 E)
def P217 (f : ℕ → ℝ) : Prop := (f 59 < f 216)
theorem b217 (E : Eqs s u f) : Says (f 217) (P217 f) := says_if (r217 E) (n22 E) (n59 E) Iff.rfl
def P218 (f : ℕ → ℝ) : Prop := ¬P217 f
theorem b218 (E : Eqs s u f) : Says (f 218) (P218 f) := says_not (r218 E) (n22 E) (b217 E)
def P219 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 214) ∧ P218 f
theorem b219 (E : Eqs s u f) : Says (f 219) (P219 f) := says_and_not (r219 E) Iff.rfl (n59 E) (b218 E)
def P220 (f : ℕ → ℝ) : Prop := P213 f ∧ P219 f
theorem b220 (E : Eqs s u f) : Says (f 220) (P220 f) := says_and (r220 E) ((gt_zero (n59 E) rfl).trans (says_pos (b213 E))) (b219 E) (n59 E)
def P223 (f : ℕ → ℝ) : Prop := (f 59 < f 222)
theorem b223 (E : Eqs s u f) : Says (f 223) (P223 f) := says_if (r223 E) (n22 E) (n59 E) Iff.rfl
def P224 (f : ℕ → ℝ) : Prop := ¬P223 f
theorem b224 (E : Eqs s u f) : Says (f 224) (P224 f) := says_not (r224 E) (n22 E) (b223 E)
def P225 (f : ℕ → ℝ) : Prop := P220 f ∧ P224 f
theorem b225 (E : Eqs s u f) : Says (f 225) (P225 f) := says_and (r225 E) ((gt_zero (n59 E) rfl).trans (says_pos (b220 E))) (b224 E) (n59 E)
def P265 (f : ℕ → ℝ) : Prop := (f 59 < f 264)
theorem b265 (E : Eqs s u f) : Says (f 265) (P265 f) := says_if (r265 E) (n22 E) (n59 E) Iff.rfl
def P267 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 266) ∧ P265 f
theorem b267 (E : Eqs s u f) : Says (f 267) (P267 f) := says_and_not (r267 E) Iff.rfl (n59 E) (b265 E)
def P268 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 6) ∧ P267 f
theorem b268 (E : Eqs s u f) : Says (f 268) (P268 f) := says_and_not (r268 E) Iff.rfl (n59 E) (b267 E)
def P269 (f : ℕ → ℝ) : Prop := P268 f ∧ P225 f
theorem b269 (E : Eqs s u f) : Says (f 269) (P269 f) := says_and (r269 E) ((gt_zero (n59 E) rfl).trans (says_pos (b268 E))) (b225 E) (n59 E)
def P279 (f : ℕ → ℝ) : Prop := ¬P269 f
theorem b279 (E : Eqs s u f) : Says (f 279) (P279 f) := says_unless (r279 E) (n59 E) (n22 E) ((gt_zero (n59 E) rfl).trans (says_pos (b269 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 59 < f 60) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r60 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 59 < f 64) ↔ ((s 0) ≤ (3/50:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r64 E) (l0 E) (n63 E))))
noncomputable def p66 (s u : ℕ → ℝ) : ℝ := (-(s 1))
theorem t66 (E : Eqs s u f) : f 66 = (p66 s u) := (neg_of (r66 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 59 < f 66) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((t66 E).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 59 < f 70) ↔ ((s 1) ≤ (5/2:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r70 E) (l1 E) (n69 E))))
theorem g4 (E : Eqs s u f) : ¬(f 59 < f 73) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r73 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 59 < f 77) ↔ ((s 2) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r77 E) (l2 E) (n76 E))))
theorem g6 (E : Eqs s u f) : ¬(f 59 < f 80) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r80 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 59 < f 83) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r83 E) (l3 E) (n22 E))))
theorem g8 (E : Eqs s u f) : ¬(f 59 < f 87) ↔ ((1/10:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r87 E) (n86 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 59 < f 91) ↔ ((u 0) ≤ (25:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r91 E) (l7 E) (n90 E))))
theorem g10 (E : Eqs s u f) : ¬(f 59 < f 95) ↔ ((3/200:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r95 E) (n94 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 59 < f 99) ↔ ((u 1) ≤ (2/25:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r99 E) (l8 E) (n98 E))))
theorem g12 (E : Eqs s u f) : ¬(f 59 < f 103) ↔ ((500000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r103 E) (n102 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 59 < f 107) ↔ ((u 2) ≤ (8000000:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r107 E) (l9 E) (n106 E))))
theorem g14 (E : Eqs s u f) : ¬(f 59 < f 110) ↔ ((0:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r110 E) (l10 E)).trans (e0 (u 3)))))
theorem g15 (E : Eqs s u f) : ¬(f 59 < f 114) ↔ ((u 3) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r114 E) (l10 E) (n113 E))))
theorem g16 (E : Eqs s u f) : ¬(f 59 < f 118) ↔ ((5000000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r118 E) (n117 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 59 < f 122) ↔ ((u 4) ≤ (80000000:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r122 E) (l11 E) (n121 E))))
theorem g18 (E : Eqs s u f) : ¬(f 59 < f 126) ↔ ((1/20:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r126 E) (n125 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 59 < f 130) ↔ ((u 5) ≤ (9/20:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r130 E) (l12 E) (n129 E))))
theorem g20 (E : Eqs s u f) : ¬(f 59 < f 133) ↔ ((0:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r133 E) (l13 E)).trans (e0 (u 6)))))
theorem g21 (E : Eqs s u f) : ¬(f 59 < f 137) ↔ ((u 6) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r137 E) (l13 E) (n136 E))))
theorem g22 (E : Eqs s u f) : ¬(f 59 < f 140) ↔ ((1:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r140 E) (n22 E) (l14 E))))
theorem g23 (E : Eqs s u f) : ¬(f 59 < f 144) ↔ ((u 7) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r144 E) (l14 E) (n143 E))))
theorem g24 (E : Eqs s u f) : ¬(f 59 < f 148) ↔ ((100:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r148 E) (n147 E) (l15 E))))
theorem g25 (E : Eqs s u f) : ¬(f 59 < f 152) ↔ ((u 8) ≤ (8000:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r152 E) (l15 E) (n151 E))))
theorem g26 (E : Eqs s u f) : ¬(f 59 < f 156) ↔ ((1/10000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r156 E) (n155 E) (l16 E))))
theorem g27 (E : Eqs s u f) : ¬(f 59 < f 160) ↔ ((u 9) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r160 E) (l16 E) (n159 E))))
theorem g28 (E : Eqs s u f) : ¬(f 59 < f 163) ↔ ((0:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r163 E) (l17 E)).trans (e0 (u 10)))))
theorem g29 (E : Eqs s u f) : ¬(f 59 < f 166) ↔ ((u 10) ≤ (8000:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r166 E) (l17 E) (n151 E))))
theorem g30 (E : Eqs s u f) : ¬(f 59 < f 170) ↔ ((1/500:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r170 E) (n169 E) (l18 E))))
theorem g31 (E : Eqs s u f) : ¬(f 59 < f 174) ↔ ((u 11) ≤ (7/500:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r174 E) (l18 E) (n173 E))))
theorem g32 (E : Eqs s u f) : ¬(f 59 < f 178) ↔ ((1/1000:ℝ) ≤ (u 12)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r178 E) (n177 E) (l19 E))))
theorem g33 (E : Eqs s u f) : ¬(f 59 < f 181) ↔ ((u 12) ≤ (7/500:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r181 E) (l19 E) (n173 E))))
theorem g34 (E : Eqs s u f) : ¬(f 59 < f 184) ↔ ((0:ℝ) ≤ (u 13)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r184 E) (l20 E)).trans (e0 (u 13)))))
theorem g35 (E : Eqs s u f) : ¬(f 59 < f 187) ↔ ((u 13) ≤ (1:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r187 E) (l20 E) (n22 E))))
theorem g36 (E : Eqs s u f) : ¬(f 59 < f 266) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r266 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g37 (E : Eqs s u f) : ¬(f 59 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 : ℝ) : ((x0 * (1/2:ℝ)) - x1) = (((1/2:ℝ) * x0) - x1) := by field_identity
theorem g38 (E : Eqs s u f) : ¬(f 59 < f 191) ↔ (((1/2:ℝ) * (u 11)) ≤ (u 12)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((sub_of (r191 E) (mul_of (r190 E) (l18 E) (n113 E)) (l19 E)).trans (e2 (u 11) (u 12)))))
theorem g39 (E : Eqs s u f) : ¬(f 59 < f 194) ↔ ((u 12) ≤ (u 11)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r194 E) (l19 E) (l18 E))))
theorem e3 (x0 : ℝ) : (x0 * x0) = (x0 ^ 2) := by field_identity
theorem t23 (E : Eqs s u f) : f 23 = (c0 s u) := ((mul_of (r23 E) (l20 E) (l20 E)).trans (e3 (u 13)))
theorem t26 (E : Eqs s u f) : f 26 = (c3 s u) := (mul_of (r26 E) (mul_of (r21 E) (l9 E) (l18 E)) (sub_of (r25 E) (n22 E) (mul_of (r24 E) (l10 E) (t23 E))))
theorem e4 (x0 x1 : ℝ) : ((x0 - x1) * (x0⁻¹)) = ((x0 - x1) / x0) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c1 s u) := ((mul_of (r30 E) (sub_of (r28 E) (l18 E) (l19 E)) (rcp_of (r29 E) (l18 E))).trans (e4 (u 11) (u 12)))
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := ((c1 s u) * (c1 s u))
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (mul_of (r31 E) (t30 E) (t30 E))
theorem e5 (x0 x1 : ℝ) : ((x0 * x0) * (((x0 * x0) + (x1 * x1))⁻¹)) = ((x0 ^ 2) / ((x0 ^ 2) + (x1 ^ 2))) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c2 s u) := ((mul_of (r35 E) (t31 E) (rcp_of (r34 E) (add_of (r33 E) (t31 E) (mul_of (r32 E) (l12 E) (l12 E))))).trans (e5 (c1 s u) (u 5)))
theorem e6 (x0 x1 x2 x3 x4 : ℝ) : (((x0 * x1) * x2) * (((1:ℝ) + (x3 * x4))⁻¹)) = (((x0 * x1) * x2) / ((1:ℝ) + (x3 * x4))) := by field_identity
theorem t40 (E : Eqs s u f) : f 40 = (c4 s u) := ((mul_of (r40 E) (mul_of (r36 E) (mul_of (r27 E) (l11 E) (l18 E)) (t35 E)) (rcp_of (r39 E) (add_of (r38 E) (n22 E) (mul_of (r37 E) (l13 E) (t23 E))))).trans (e6 (u 4) (u 11) (c2 s u) (u 6) (c0 s u)))
theorem t41 (E : Eqs s u f) : f 41 = (c5 s u) := (add_of (r41 E) (t26 E) (t40 E))
theorem t42 (E : Eqs s u f) : f 42 = (c6 s u) := (sub_of (r42 E) (l8 E) (l0 E))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((c5 s u) * (c6 s u))
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (mul_of (r43 E) (t41 E) (t42 E))
theorem e7 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((x0 * ((x1 - (x2 * x3)) - (x4 * x5))) * ((x6 + (x5 * x0))⁻¹)) = ((x0 * ((x1 - (x2 * x3)) - (x5 * x4))) / (x6 + (x0 * x5))) := by field_identity
theorem t51 (E : Eqs s u f) : f 51 = (c7 s u) := ((mul_of (r51 E) (mul_of (r47 E) (l16 E) (sub_of (r46 E) (sub_of (r44 E) (l17 E) (t43 E)) (mul_of (r45 E) (l1 E) (l14 E)))) (rcp_of (r50 E) (add_of (r49 E) (l7 E) (mul_of (r48 E) (l14 E) (l16 E))))).trans (e7 (u 9) (u 10) (c5 s u) (c6 s u) (s 1) (u 7) (u 0)))
theorem t52 (E : Eqs s u f) : f 52 = (c8 s u) := (add_of (r52 E) (l1 E) (t51 E))
theorem t53 (E : Eqs s u f) : f 53 = (c9 s u) := (mul_of (r53 E) (l16 E) (t52 E))
theorem g40 (E : Eqs s u f) : ¬(f 59 < f 199) ↔ ((c9 s u) ≤ (((u 1) - (1/500:ℝ)) - (s 0))) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r199 E) (t53 E) (sub_of (r198 E) (sub_of (r197 E) (l8 E) (n169 E)) (l0 E)))))
theorem e8 (x0 x1 x2 : ℝ) : ((x0 * (x1 * x1)) - x2) = (((x1 ^ 2) * x0) - x2) := by field_identity
theorem g41 (E : Eqs s u f) : ¬(f 59 < f 205) ↔ ((((u 9) ^ 2) * (c5 s u)) ≤ (u 0)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((sub_of (r205 E) (mul_of (r204 E) (t41 E) (mul_of (r203 E) (l16 E) (l16 E))) (l7 E)).trans (e8 (c5 s u) (u 9) (u 0)))))
theorem g42 (E : Eqs s u f) : ¬(f 59 < f 210) ↔ ((c9 s u) ≤ ((3/50:ℝ) - (s 0))) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r210 E) (t53 E) (sub_of (r209 E) (n63 E) (l0 E)))))
theorem e9 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g43 (E : Eqs s u f) : ¬(f 59 < f 214) ↔ (((0:ℝ) - (s 1)) ≤ (c7 s u)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((sub_of (r214 E) (t66 E) (t51 E)).trans (e9 (s 1) (c7 s u)))))
theorem g44 (E : Eqs s u f) : ¬(f 59 < f 216) ↔ ((c7 s u) ≤ ((5/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r216 E) (t51 E) (sub_of (r215 E) (n69 E) (l1 E)))))
theorem t56 (E : Eqs s u f) : f 56 = (c11 s u) := (add_of (r56 E) (t43 E) (mul_of (r55 E) (l14 E) (t52 E)))
theorem e10 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x1 * x2) * x0) := by field_identity
theorem t58 (E : Eqs s u f) : f 58 = (c12 s u) := ((mul_of (r58 E) (t52 E) (mul_of (r57 E) (l16 E) (t56 E))).trans (e10 (c8 s u) (u 9) (c11 s u)))
theorem g45 (E : Eqs s u f) : ¬(f 59 < f 222) ↔ ((c12 s u) ≤ ((2000:ℝ) - (s 2))) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r222 E) (t58 E) (sub_of (r221 E) (n76 E) (l2 E)))))
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (3/50:ℝ) := abs_le_of (r226 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (5/2:ℝ) := abs_le_of (r227 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (64/25:ℝ) := add_bound (r228 E) (m226 E h) (m227 E h) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (2000:ℝ) := abs_le_of (r229 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (50064/25:ℝ) := add_bound (r230 E) (m228 E h) (m229 E h) (by norm_num)
theorem m231 (E : Eqs s u f) (h : Valid s u) : f 231 ≤ (1:ℝ) := abs_le_of (r231 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m232 (E : Eqs s u f) (h : Valid s u) : f 232 ≤ (50089/25:ℝ) := add_bound (r232 E) (m230 E h) (m231 E h) (by norm_num)
theorem m233 (E : Eqs s u f) (h : Valid s u) : f 233 ≤ (0:ℝ) := abs_le_of (r233 E) (l6 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m234 (E : Eqs s u f) (h : Valid s u) : f 234 ≤ (50089/25:ℝ) := add_bound (r234 E) (m232 E h) (m233 E h) (by norm_num)
theorem m235 (E : Eqs s u f) (h : Valid s u) : f 235 ≤ (25:ℝ) := abs_le_of (r235 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m236 (E : Eqs s u f) (h : Valid s u) : f 236 ≤ (50714/25:ℝ) := add_bound (r236 E) (m234 E h) (m235 E h) (by norm_num)
theorem m237 (E : Eqs s u f) (h : Valid s u) : f 237 ≤ (2/25:ℝ) := abs_le_of (r237 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m238 (E : Eqs s u f) (h : Valid s u) : f 238 ≤ (50716/25:ℝ) := add_bound (r238 E) (m236 E h) (m237 E h) (by norm_num)
theorem m239 (E : Eqs s u f) (h : Valid s u) : f 239 ≤ (8000000:ℝ) := abs_le_of (r239 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m240 (E : Eqs s u f) (h : Valid s u) : f 240 ≤ (200050716/25:ℝ) := add_bound (r240 E) (m238 E h) (m239 E h) (by norm_num)
theorem m241 (E : Eqs s u f) (h : Valid s u) : f 241 ≤ (1/2:ℝ) := abs_le_of (r241 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m242 (E : Eqs s u f) (h : Valid s u) : f 242 ≤ (400101457/50:ℝ) := add_bound (r242 E) (m240 E h) (m241 E h) (by norm_num)
theorem m243 (E : Eqs s u f) (h : Valid s u) : f 243 ≤ (80000000:ℝ) := abs_le_of (r243 E) (l11 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m244 (E : Eqs s u f) (h : Valid s u) : f 244 ≤ (4400101457/50:ℝ) := add_bound (r244 E) (m242 E h) (m243 E h) (by norm_num)
theorem m245 (E : Eqs s u f) (h : Valid s u) : f 245 ≤ (9/20:ℝ) := abs_le_of (r245 E) (l12 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m246 (E : Eqs s u f) (h : Valid s u) : f 246 ≤ (8800202959/100:ℝ) := add_bound (r246 E) (m244 E h) (m245 E h) (by norm_num)
theorem m247 (E : Eqs s u f) (h : Valid s u) : f 247 ≤ (3/2:ℝ) := abs_le_of (r247 E) (l13 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m248 (E : Eqs s u f) (h : Valid s u) : f 248 ≤ (8800203109/100:ℝ) := add_bound (r248 E) (m246 E h) (m247 E h) (by norm_num)
theorem m249 (E : Eqs s u f) (h : Valid s u) : f 249 ≤ (1000:ℝ) := abs_le_of (r249 E) (l14 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m250 (E : Eqs s u f) (h : Valid s u) : f 250 ≤ (8800303109/100:ℝ) := add_bound (r250 E) (m248 E h) (m249 E h) (by norm_num)
theorem m251 (E : Eqs s u f) (h : Valid s u) : f 251 ≤ (8000:ℝ) := abs_le_of (r251 E) (l15 E) h.1.2.2.2.1.1 h.1.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m252 (E : Eqs s u f) (h : Valid s u) : f 252 ≤ (8801103109/100:ℝ) := add_bound (r252 E) (m250 E h) (m251 E h) (by norm_num)
theorem m253 (E : Eqs s u f) (h : Valid s u) : f 253 ≤ (1/50:ℝ) := abs_le_of (r253 E) (l16 E) h.1.2.2.2.1.2.2.1 h.1.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m254 (E : Eqs s u f) (h : Valid s u) : f 254 ≤ (8801103111/100:ℝ) := add_bound (r254 E) (m252 E h) (m253 E h) (by norm_num)
theorem m255 (E : Eqs s u f) (h : Valid s u) : f 255 ≤ (8000:ℝ) := abs_le_of (r255 E) (l17 E) h.1.2.2.2.1.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m256 (E : Eqs s u f) (h : Valid s u) : f 256 ≤ (8801903111/100:ℝ) := add_bound (r256 E) (m254 E h) (m255 E h) (by norm_num)
theorem m257 (E : Eqs s u f) (h : Valid s u) : f 257 ≤ (7/500:ℝ) := abs_le_of (r257 E) (l18 E) h.1.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m258 (E : Eqs s u f) (h : Valid s u) : f 258 ≤ (22004757781/250:ℝ) := add_bound (r258 E) (m256 E h) (m257 E h) (by norm_num)
theorem m259 (E : Eqs s u f) (h : Valid s u) : f 259 ≤ (7/500:ℝ) := abs_le_of (r259 E) (l19 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m260 (E : Eqs s u f) (h : Valid s u) : f 260 ≤ (44009515569/500:ℝ) := add_bound (r260 E) (m258 E h) (m259 E h) (by norm_num)
theorem m261 (E : Eqs s u f) (h : Valid s u) : f 261 ≤ (1:ℝ) := abs_le_of (r261 E) (l20 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m262 (E : Eqs s u f) (h : Valid s u) : f 262 ≤ (44009516069/500:ℝ) := add_bound (r262 E) (m260 E h) (m261 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P269 f) : Valid s u := by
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
  have q44 := q42.1
  have q45 := q42.2
  have q46 := q44.1
  have q47 := q44.2
  have q48 := q46.1
  have q49 := q46.2
  have q50 := q48.1
  have q51 := q48.2
  have q52 := q50.1
  have q53 := q50.2
  have q54 := q51.1
  have q55 := q51.2
  have q56 := q49.1
  have q57 := q49.2
  have q58 := q47.1
  have q59 := q47.2
  have q60 := q45.1
  have q61 := q45.2
  have q62 := q43.1
  have q63 := q43.2
  have q64 := q41.1
  have q65 := q41.2
  have q66 := q39.1
  have q67 := q39.2
  have q68 := q37.1
  have q69 := q37.2
  have q70 := q35.1
  have q71 := q35.2
  have q72 := q33.1
  have q73 := q33.2
  have q74 := q31.1
  have q75 := q31.2
  have q76 := q29.1
  have q77 := q29.2
  have q78 := q27.1
  have q79 := q27.2
  have q80 := q25.1
  have q81 := q25.2
  have q82 := q23.1
  have q83 := q23.2
  have q84 := q21.1
  have q85 := q21.2
  have q86 := q19.1
  have q87 := q19.2
  have q88 := q17.1
  have q89 := q17.2
  have q90 := q9.1
  have q91 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q53) (And.intro ((g1 E).1 q52) (And.intro ((g2 E).1 q55) (And.intro ((g3 E).1 q54) (And.intro ((g4 E).1 q57) (And.intro ((g5 E).1 q56) (And.intro ((g6 E).1 q59) ((g7 E).1 q58)))))))) (And.intro (And.intro ((g8 E).1 q61) (And.intro ((g9 E).1 q60) (And.intro ((g10 E).1 q63) (And.intro ((g11 E).1 q62) (And.intro ((g12 E).1 q65) (And.intro ((g13 E).1 q64) (And.intro ((g14 E).1 q67) ((g15 E).1 q66)))))))) (And.intro (And.intro ((g16 E).1 q69) (And.intro ((g17 E).1 q68) (And.intro ((g18 E).1 q71) (And.intro ((g19 E).1 q70) (And.intro ((g20 E).1 q73) (And.intro ((g21 E).1 q72) (And.intro ((g22 E).1 q75) ((g23 E).1 q74)))))))) (And.intro (And.intro ((g24 E).1 q77) (And.intro ((g25 E).1 q76) (And.intro ((g26 E).1 q79) (And.intro ((g27 E).1 q78) (And.intro ((g28 E).1 q81) (And.intro ((g29 E).1 q80) (And.intro ((g30 E).1 q83) ((g31 E).1 q82)))))))) (And.intro ((g32 E).1 q85) (And.intro ((g33 E).1 q84) (And.intro ((g34 E).1 q87) ((g35 E).1 q86)))))))) (And.intro (And.intro ((g36 E).1 q4) (And.intro ((g37 E).1 q2) (And.intro ((g38 E).1 q89) (And.intro ((g39 E).1 q88) (And.intro ((g40 E).1 q15) (And.intro ((g41 E).1 q13) (And.intro ((g42 E).1 q11) ((g43 E).1 q90)))))))) (And.intro ((g44 E).1 q91) ((g45 E).1 q7))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P269 f := by
  have v65 : P65 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v71 : P71 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v72 : P72 f := And.intro v65 v71
  have v78 : P78 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v79 : P79 f := And.intro v72 v78
  have v84 : P84 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v85 : P85 f := And.intro v79 v84
  have v92 : P92 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v93 : P93 f := And.intro v85 v92
  have v100 : P100 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v101 : P101 f := And.intro v93 v100
  have v108 : P108 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v109 : P109 f := And.intro v101 v108
  have v115 : P115 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v116 : P116 f := And.intro v109 v115
  have v123 : P123 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v124 : P124 f := And.intro v116 v123
  have v131 : P131 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v132 : P132 f := And.intro v124 v131
  have v138 : P138 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v139 : P139 f := And.intro v132 v138
  have v145 : P145 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v146 : P146 f := And.intro v139 v145
  have v153 : P153 f := And.intro ((g25 E).2 h.1.2.2.2.1.2.1) ((g24 E).2 h.1.2.2.2.1.1)
  have v154 : P154 f := And.intro v146 v153
  have v161 : P161 f := And.intro ((g27 E).2 h.1.2.2.2.1.2.2.2.1) ((g26 E).2 h.1.2.2.2.1.2.2.1)
  have v162 : P162 f := And.intro v154 v161
  have v167 : P167 f := And.intro ((g29 E).2 h.1.2.2.2.1.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.1.2.2.2.2.1)
  have v168 : P168 f := And.intro v162 v167
  have v175 : P175 f := And.intro ((g31 E).2 h.1.2.2.2.1.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.1.2.2.2.2.2.2.1)
  have v176 : P176 f := And.intro v168 v175
  have v182 : P182 f := And.intro ((g33 E).2 h.1.2.2.2.2.2.1) ((g32 E).2 h.1.2.2.2.2.1)
  have v183 : P183 f := And.intro v176 v182
  have v188 : P188 f := And.intro ((g35 E).2 h.1.2.2.2.2.2.2.2) ((g34 E).2 h.1.2.2.2.2.2.2.1)
  have v189 : P189 f := And.intro v183 v188
  have v195 : P195 f := And.intro ((g39 E).2 h.2.1.2.2.2.1) ((g38 E).2 h.2.1.2.2.1)
  have v196 : P196 f := And.intro v189 v195
  have v202 : P202 f := And.intro v196 ((g40 E).2 h.2.1.2.2.2.2.1)
  have v208 : P208 f := And.intro v202 ((g41 E).2 h.2.1.2.2.2.2.2.1)
  have v213 : P213 f := And.intro v208 ((g42 E).2 h.2.1.2.2.2.2.2.2.1)
  have v219 : P219 f := And.intro ((g43 E).2 h.2.1.2.2.2.2.2.2.2) ((g44 E).2 h.2.2.1)
  have v220 : P220 f := And.intro v213 v219
  have v225 : P225 f := And.intro v220 ((g45 E).2 h.2.2.2)
  have v267 : P267 f := And.intro ((g36 E).2 h.2.1.1) ((gt_zero (n59 E) rfl).2 (fits (r264 E) (n263 E) (m262 E h) (by norm_num)))
  have v268 : P268 f := And.intro ((g37 E).2 h.2.1.2.1) v267
  have v269 : P269 f := And.intro v268 v225
  exact v269
theorem valid (E : Eqs s u f) : f 59 < f 269 ↔ Valid s u :=
  ((gt_zero (n59 E) rfl).trans (says_pos (b269 E))).trans ⟨back E, forth E⟩
theorem t54 (E : Eqs s u f) : f 54 = (c10 s u) := (add_of (r54 E) (l0 E) (t53 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 270 = (c14 s u) := (pick_yes (r270 E) (valid E) h).trans (t54 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 270 = (s 0) := (pick_no (r270 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 271 = (c15 s u) := (pick_yes (r271 E) (valid E) h).trans (t52 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 271 = (s 1) := (pick_no (r271 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t272 (E : Eqs s u f) : f 272 = (c13 s u) := (add_of (r272 E) (l2 E) (t58 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 273 = (c16 s u) := (pick_yes (r273 E) (valid E) h).trans (t272 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 273 = (s 2) := (pick_no (r273 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t275 (E : Eqs s u f) : f 275 = (c19 s u) := (unless_of (r275 E) ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r274 E) (l15 E) (t56 E)))) (l3 E) (n22 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 276 = (c19 s u) := (pick_yes (r276 E) (valid E) h).trans (t275 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 276 = (s 3) := (pick_no (r276 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 277 = (c17 s u) := (pick_yes (r277 E) (valid E) h).trans (t41 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 277 = (s 4) := (pick_no (r277 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 278 = (c18 s u) := (pick_yes (r278 E) (valid E) h).trans (t56 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 278 = (s 5) := (pick_no (r278 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 279 = (0:ℝ) := (pick_yes (r279 E) (valid E) h).trans (n59 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 279 = (1:ℝ) := (pick_no (r279 E) (valid E) h).trans (n22 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 3976644170954862440161995132383129979261800628670353810860910739689078509198113438171136 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 98651154683337804382628924955881819477934722295616460063568598933206654737681743872 k = true → prog.defR s u k := closed_sound (C := 98651154683337804382628924955881819477934722295616460063568598933206654737681743872) (K := []) (N := [18, 33, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t31 (eqs s u)) (mul_of (r32 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (show (0:ℝ) ≤ (p31 s u) from (mul_nonneg (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 h.2.1.2.2.2.1) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1)))) (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 h.2.1.2.2.2.1) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.2.2.1.2.2.2.2.2.2.1)))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.2.2.1))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (n22 (eqs s u)) (mul_of (r37 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (mul_nonneg (le_trans (le_refl (0:ℝ)) h.1.2.2.1.2.2.2.2.1) (show (0:ℝ) ≤ (c0 s u) from (pow_nonneg (le_trans (le_refl (0:ℝ)) h.1.2.2.2.2.2.2.1) 2)))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l7 (eqs s u)) (mul_of (r48 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1.2.2.1))))) trivial)))) trivial
theorem d202 (s u : ℕ → ℝ) : prog.defR s u 202 := (defR_ite (k := 181) (c := .gt) (a := 196) (b := 59) (x := 201) (y := 59) wf (by decide +kernel) (by decide +kernel) (dU s u 196 (by decide +kernel) (by decide +kernel)) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 6226884922251876156038525401942291719124274101447310509604864) (K := []) (N := [18, 33, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.2.2)))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t31 (eqs s u)) (mul_of (r32 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (show (0:ℝ) ≤ (p31 s u) from (mul_nonneg (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.2.2))))) (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.2.2))))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (n22 (eqs s u)) (mul_of (r37 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c0 s u) from (pow_nonneg (le_trans (le_refl (0:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.2.2)) 2)))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l7 (eqs s u)) (mul_of (r48 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b196 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))) trivial)))) trivial 201 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d208 (s u : ℕ → ℝ) : prog.defR s u 208 := (defR_ite (k := 187) (c := .gt) (a := 202) (b := 59) (x := 207) (y := 59) wf (by decide +kernel) (by decide +kernel) (d202 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 398520634976229588334406598900608325425506343034597773502578688) (K := []) (N := [18, 33, 38]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t31 (eqs s u)) (mul_of (r32 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (show (0:ℝ) ≤ (p31 s u) from (mul_nonneg (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.1.1.1.2.2))))) (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.1.1.1.2.2))))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (n22 (eqs s u)) (mul_of (r37 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c0 s u) from (pow_nonneg (le_trans (le_refl (0:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b202 (eqs s u)))).1 t0).1.1.2.2)) 2)))))) trivial))) trivial 207 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d213 (s u : ℕ → ℝ) : prog.defR s u 213 := (defR_ite (k := 192) (c := .gt) (a := 208) (b := 59) (x := 212) (y := 59) wf (by decide +kernel) (by decide +kernel) (d208 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 12341284179909045316162268869180128787370519002069696162780151808) (K := []) (N := [18, 33, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t31 (eqs s u)) (mul_of (r32 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (show (0:ℝ) ≤ (p31 s u) from (mul_nonneg (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))) (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (n22 (eqs s u)) (mul_of (r37 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c0 s u) from (pow_nonneg (le_trans (le_refl (0:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.2.2)) 2)))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l7 (eqs s u)) (mul_of (r48 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b208 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))))) trivial)))) trivial 212 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d220 (s u : ℕ → ℝ) : prog.defR s u 220 := (defR_ite (k := 199) (c := .gt) (a := 213) (b := 59) (x := 219) (y := 59) wf (by decide +kernel) (by decide +kernel) (d213 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1658668593779775690492208936017809309022597753223312253260870451200) (K := []) (N := [18, 33, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t31 (eqs s u)) (mul_of (r32 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (show (0:ℝ) ≤ (p31 s u) from (mul_nonneg (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))) (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (n22 (eqs s u)) (mul_of (r37 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c0 s u) from (pow_nonneg (le_trans (le_refl (0:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.2.2)) 2)))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l7 (eqs s u)) (mul_of (r48 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b213 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))))) trivial)))) trivial 219 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d225 (s u : ℕ → ℝ) : prog.defR s u 225 := (defR_ite (k := 204) (c := .gt) (a := 220) (b := 59) (x := 224) (y := 59) wf (by decide +kernel) (by decide +kernel) (d220 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 50549900000907449615000653288161807513069645867822563027890433163264) (K := []) (N := [18, 33, 38, 49]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r33 (eqs s u)) (t31 (eqs s u)) (mul_of (r32 (eqs s u)) (l12 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos_of_nonneg_of_pos (show (0:ℝ) ≤ (p31 s u) from (mul_nonneg (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))) (show (0:ℝ) ≤ (c1 s u) from (div_nonneg (sub_nonneg.2 ((g39 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.2.1)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))))) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)))))) (And.intro (ne_of (add_of (r38 (eqs s u)) (n22 (eqs s u)) (mul_of (r37 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u)))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) ≤ (c0 s u) from (pow_nonneg (le_trans (le_refl (0:ℝ)) ((g34 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) 2)))))) (And.intro (ne_of (add_of (r49 (eqs s u)) (l7 (eqs s u)) (mul_of (r48 (eqs s u)) (l14 (eqs s u)) (l16 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b220 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))))) trivial)))) trivial 224 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d269 (s u : ℕ → ℝ) : prog.defR s u 269 := (defR_ite (k := 248) (c := .gt) (a := 268) (b := 59) (x := 225) (y := 59) wf (by decide +kernel) (by decide +kernel) (dU s u 268 (by decide +kernel) (by decide +kernel)) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (d225 s u)) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 54 := dV h 54 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 249) (c := .gt) (a := 269) (b := 59) (x := 54) (y := 0) wf (by decide +kernel) (by decide +kernel) (d269 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 250) (c := .gt) (a := 269) (b := 59) (x := 52) (y := 1) wf (by decide +kernel) (by decide +kernel) (d269 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 272 := dV h 272 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 252) (c := .gt) (a := 269) (b := 59) (x := 272) (y := 2) wf (by decide +kernel) (by decide +kernel) (d269 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 275 := dV h 275 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 255) (c := .gt) (a := 269) (b := 59) (x := 275) (y := 3) wf (by decide +kernel) (by decide +kernel) (d269 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 41 := dV h 41 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 256) (c := .gt) (a := 269) (b := 59) (x := 41) (y := 4) wf (by decide +kernel) (by decide +kernel) (d269 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 56 := dV h 56 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 257) (c := .gt) (a := 269) (b := 59) (x := 56) (y := 5) wf (by decide +kernel) (by decide +kernel) (d269 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 59 := dV h 59 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 258) (c := .gt) (a := 269) (b := 59) (x := 59) (y := 22) wf (by decide +kernel) (by decide +kernel) (d269 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 22 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 14 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 14 6 Valid next := judged

#print axioms verdict
