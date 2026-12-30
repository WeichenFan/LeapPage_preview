import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract dough_roller_springback, SHA-256 805b76b33f80cb8d453d546145be1932b60c8a73eccb50f2cb50fa079f22500b. `s j` are the states, `u k` the inputs:
(s 0) h_sheet
(s 1) sigma_g
(s 2) E_knead
(s 3) gluten_developed
(s 4) springback_ratio
(s 5) F_roller
(s 6) SME
(s 7) invalid
(u 0) m_dough
(u 1) w_dough
(u 2) L_nip
(u 3) eta_dough
(u 4) G_gluten
(u 5) tau_g
(u 6) tau_h
(u 7) S_max
(u 8) SME_target
(u 9) dt
(u 10) h_gap
(u 11) v_roll
-/

/-- sig_drv -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 3) * (u 11)) / (u 10))
/-- sg_mid -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((((u 5) * (s 1)) + (((1/2:ℝ) * (u 9)) * (c0 s u))) / ((u 5) + ((1/2:ℝ) * (u 9))))
/-- dsg -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 9) * ((c0 s u) - (s 1))) / ((u 5) + ((1/2:ℝ) * (u 9))))
/-- sg_next -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c2 s u))
/-- sb_rat -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((1:ℝ) + (((u 7) * (c1 s u)) / ((c1 s u) + (u 4))))
/-- h_targ -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((u 10) * (c4 s u))
/-- dh -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((u 9) * ((c5 s u) - (s 0))) / ((u 6) + ((1/2:ℝ) * (u 9))))
/-- h_next -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c6 s u))
/-- F_rol -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (((u 1) * (u 2)) * ((c1 s u) + (c0 s u)))
/-- dE -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((((1/10:ℝ) * (u 9)) * (c8 s u)) * (u 11))
/-- E_next -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c9 s u))
/-- sme_val -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((c10 s u) / (u 0))
/-- next.h_sheet -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.sigma_g -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.E_knead -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c10 s u)
/-- next.springback_ratio -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.F_roller -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.SME -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.gluten_developed -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (sel (((u 8) * (u 0)) ≤ (c14 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/500:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (2/25:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (250000:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (25000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (10:ℝ)) ∧ ((1/50:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (3/5:ℝ)) ∧ ((1/200:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (2/25:ℝ)) ∧ ((100:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (20000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (100000:ℝ)) ∧ ((1/20:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (10:ℝ)) ∧ ((1/50:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (5:ℝ)) ∧ ((1/2:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (3:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((100:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (20000:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/5:ℝ)) ∧ ((1/500:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1/25:ℝ)) ∧ ((1/50:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((u 10) ≤ (s 0)) ∧ ((u 9) ≤ ((2:ℝ) * (u 5))) ∧ ((u 9) ≤ ((2:ℝ) * (u 6))) ∧ (((1/500:ℝ) - (s 0)) ≤ (c6 s u)) ∧ ((c6 s u) ≤ ((2/25:ℝ) - (s 0))) ∧ (((0:ℝ) - (s 1)) ≤ (c2 s u))
def Requires1 (s u : ℕ → ℝ) : Prop := ((c2 s u) ≤ ((250000:ℝ) - (s 1))) ∧ ((c9 s u) ≤ ((25000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c12 s u), (c13 s u), (c14 s u), (c18 s u), (c15 s u), (c16 s u), (c17 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 12, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .mul 1 13,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 17 22,
    .bin .mul 11 19,
    .una .rcp 18,
    .bin .mul 24 25,
    .bin .mul 23 26,
    .bin .add 21 27,
    .bin .add 13 23,
    .una .rcp 29,
    .bin .mul 28 30,
    .bin .mul 15 31,
    .bin .add 12 31,
    .una .rcp 33,
    .bin .mul 32 34,
    .bin .add 20 35,
    .bin .mul 18 36,
    .bin .sub 37 0,
    .bin .mul 17 38,
    .bin .add 14 23,
    .una .rcp 40,
    .bin .mul 39 41,
    .bin .add 0 42,
    .bin .sub 26 1,
    .bin .mul 17 44,
    .bin .mul 30 45,
    .lit 0x3fb999999999999a (1) 10,
    .bin .mul 17 47,
    .bin .mul 9 10,
    .bin .add 26 31,
    .bin .mul 49 50,
    .bin .mul 48 51,
    .bin .mul 19 52,
    .lit 0x3f60624dd2f1a9fc (1) 500,
    .bin .sub 54 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 55 56 20 56,
    .bin .sub 20 57,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 0 59,
    .ite .gt 60 56 56 58,
    .una .neg 1,
    .ite .gt 62 56 20 56,
    .bin .sub 20 63,
    .lit 0x410e848000000000 (250000) 1,
    .bin .sub 1 65,
    .ite .gt 66 56 56 64,
    .ite .gt 61 56 67 56,
    .una .neg 2,
    .ite .gt 69 56 20 56,
    .bin .sub 20 70,
    .lit 0x40d86a0000000000 (25000) 1,
    .bin .sub 2 72,
    .ite .gt 73 56 56 71,
    .ite .gt 68 56 74 56,
    .una .neg 3,
    .ite .gt 76 56 20 56,
    .bin .sub 20 77,
    .bin .sub 3 20,
    .ite .gt 79 56 56 78,
    .ite .gt 75 56 80 56,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 82 8,
    .ite .gt 83 56 20 56,
    .bin .sub 20 84,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 86,
    .ite .gt 87 56 56 85,
    .ite .gt 81 56 88 56,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 90 9,
    .ite .gt 91 56 20 56,
    .bin .sub 20 92,
    .lit 0x3fe3333333333333 (3) 5,
    .bin .sub 9 94,
    .ite .gt 95 56 56 93,
    .ite .gt 89 56 96 56,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 98 10,
    .ite .gt 99 56 20 56,
    .bin .sub 20 100,
    .bin .sub 10 59,
    .ite .gt 102 56 56 101,
    .ite .gt 97 56 103 56,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 105 11,
    .ite .gt 106 56 20 56,
    .bin .sub 20 107,
    .lit 0x40d3880000000000 (20000) 1,
    .bin .sub 11 109,
    .ite .gt 110 56 56 108,
    .ite .gt 104 56 111 56,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 113 12,
    .ite .gt 114 56 20 56,
    .bin .sub 20 115,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 12 117,
    .ite .gt 118 56 56 116,
    .ite .gt 112 56 119 56,
    .bin .sub 82 13,
    .ite .gt 121 56 20 56,
    .bin .sub 20 122,
    .bin .sub 13 86,
    .ite .gt 124 56 56 123,
    .ite .gt 120 56 125 56,
    .bin .sub 90 14,
    .ite .gt 127 56 20 56,
    .bin .sub 20 128,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 14 130,
    .ite .gt 131 56 56 129,
    .ite .gt 126 56 132 56,
    .bin .sub 22 15,
    .ite .gt 134 56 20 56,
    .bin .sub 20 135,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 15 137,
    .ite .gt 138 56 56 136,
    .ite .gt 133 56 139 56,
    .bin .sub 105 16,
    .ite .gt 141 56 20 56,
    .bin .sub 20 142,
    .bin .sub 16 109,
    .ite .gt 144 56 56 143,
    .ite .gt 140 56 145 56,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 147 17,
    .ite .gt 148 56 20 56,
    .bin .sub 20 149,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 17 151,
    .ite .gt 152 56 56 150,
    .ite .gt 146 56 153 56,
    .bin .sub 54 18,
    .ite .gt 155 56 20 56,
    .bin .sub 20 156,
    .lit 0x3fa47ae147ae147b (1) 25,
    .bin .sub 18 158,
    .ite .gt 159 56 56 157,
    .ite .gt 154 56 160 56,
    .bin .sub 90 19,
    .ite .gt 162 56 20 56,
    .bin .sub 20 163,
    .bin .sub 19 20,
    .ite .gt 165 56 56 164,
    .ite .gt 161 56 166 56,
    .bin .sub 18 0,
    .ite .gt 168 56 56 167,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 13 170,
    .bin .sub 17 171,
    .ite .gt 172 56 20 56,
    .bin .sub 20 173,
    .bin .mul 14 170,
    .bin .sub 17 175,
    .ite .gt 176 56 56 174,
    .ite .gt 169 56 177 56,
    .bin .sub 55 42,
    .bin .sub 59 0,
    .bin .sub 42 180,
    .ite .gt 181 56 20 56,
    .bin .sub 20 182,
    .ite .gt 179 56 56 183,
    .ite .gt 178 56 184 56,
    .bin .sub 62 46,
    .bin .sub 65 1,
    .bin .sub 46 187,
    .ite .gt 188 56 20 56,
    .bin .sub 20 189,
    .ite .gt 186 56 56 190,
    .ite .gt 185 56 191 56,
    .bin .sub 72 2,
    .bin .sub 53 193,
    .ite .gt 194 56 20 56,
    .bin .sub 20 195,
    .ite .gt 192 56 196 56,
    .una .abs 0,
    .una .abs 1,
    .bin .add 198 199,
    .una .abs 2,
    .bin .add 200 201,
    .una .abs 3,
    .bin .add 202 203,
    .una .abs 7,
    .bin .add 204 205,
    .una .abs 8,
    .bin .add 206 207,
    .una .abs 9,
    .bin .add 208 209,
    .una .abs 10,
    .bin .add 210 211,
    .una .abs 11,
    .bin .add 212 213,
    .una .abs 12,
    .bin .add 214 215,
    .una .abs 13,
    .bin .add 216 217,
    .una .abs 14,
    .bin .add 218 219,
    .una .abs 15,
    .bin .add 220 221,
    .una .abs 16,
    .bin .add 222 223,
    .una .abs 17,
    .bin .add 224 225,
    .una .abs 18,
    .bin .add 226 227,
    .una .abs 19,
    .bin .add 228 229,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 231 230,
    .ite .gt 232 56 20 56,
    .una .neg 7,
    .ite .gt 234 56 56 233,
    .ite .gt 7 56 56 235,
    .ite .gt 236 56 197 56,
    .ite .gt 237 56 43 0,
    .bin .add 1 46,
    .ite .gt 237 56 239 1,
    .bin .add 2 53,
    .ite .gt 237 56 241 2,
    .bin .mul 8 16,
    .bin .sub 243 241,
    .ite .gt 244 56 3 20,
    .ite .gt 237 56 245 3,
    .ite .gt 237 56 36 4,
    .ite .gt 237 56 51 5,
    .una .rcp 8,
    .bin .mul 241 249,
    .ite .gt 237 56 250 6,
    .ite .gt 237 56 56 20,
    .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872],
  [238, 240, 242, 246, 247, 248, 251, 252], [⟨.ge, 0, 253⟩, ⟨.le, 0, 254⟩, ⟨.ge, 1, 56⟩, ⟨.le, 1, 65⟩, ⟨.ge, 2, 56⟩, ⟨.le, 2, 72⟩, ⟨.ge, 3, 56⟩, ⟨.le, 3, 20⟩, ⟨.ge, 7, 56⟩, ⟨.le, 7, 56⟩, ⟨.ge, 8, 255⟩, ⟨.le, 8, 86⟩, ⟨.ge, 9, 256⟩, ⟨.le, 9, 257⟩, ⟨.ge, 10, 258⟩, ⟨.le, 10, 254⟩, ⟨.ge, 11, 105⟩, ⟨.le, 11, 109⟩, ⟨.ge, 12, 113⟩, ⟨.le, 12, 117⟩, ⟨.ge, 13, 255⟩, ⟨.le, 13, 86⟩, ⟨.ge, 14, 256⟩, ⟨.le, 14, 130⟩, ⟨.ge, 15, 22⟩, ⟨.le, 15, 137⟩, ⟨.ge, 16, 105⟩, ⟨.le, 16, 109⟩, ⟨.ge, 17, 259⟩, ⟨.le, 17, 260⟩, ⟨.ge, 18, 253⟩, ⟨.le, 18, 261⟩, ⟨.ge, 19, 256⟩, ⟨.le, 19, 20⟩]⟩

def B0 : List Node := [.lit 0x3ff0000000000000 (1) 1, .bin .mul 1 13, .lit 0x3fe0000000000000 (1) 2, .bin .mul 17 22, .bin .mul 11 19, .una .rcp 18, .bin .mul 24 25, .bin .mul 23 26, .bin .add 21 27, .bin .add 13 23, .una .rcp 29, .bin .mul 28 30, .bin .mul 15 31, .bin .add 12 31, .una .rcp 33, .bin .mul 32 34, .bin .add 20 35, .bin .mul 18 36, .bin .sub 37 0, .bin .mul 17 38, .bin .add 14 23, .una .rcp 40, .bin .mul 39 41, .bin .add 0 42, .bin .sub 26 1]
def B1 : List Node := [.bin .mul 17 44, .bin .mul 30 45, .lit 0x3fb999999999999a (1) 10, .bin .mul 17 47, .bin .mul 9 10, .bin .add 26 31, .bin .mul 49 50, .bin .mul 48 51, .bin .mul 19 52, .lit 0x3f60624dd2f1a9fc (1) 500, .bin .sub 54 0, .lit 0x0000000000000000 (0) 1, .ite .gt 55 56 20 56, .bin .sub 20 57, .lit 0x3fb47ae147ae147b (2) 25, .bin .sub 0 59, .ite .gt 60 56 56 58, .una .neg 1, .ite .gt 62 56 20 56, .bin .sub 20 63, .lit 0x410e848000000000 (250000) 1, .bin .sub 1 65, .ite .gt 66 56 56 64, .ite .gt 61 56 67 56, .una .neg 2]
def B2 : List Node := [.ite .gt 69 56 20 56, .bin .sub 20 70, .lit 0x40d86a0000000000 (25000) 1, .bin .sub 2 72, .ite .gt 73 56 56 71, .ite .gt 68 56 74 56, .una .neg 3, .ite .gt 76 56 20 56, .bin .sub 20 77, .bin .sub 3 20, .ite .gt 79 56 56 78, .ite .gt 75 56 80 56, .lit 0x3fa999999999999a (1) 20, .bin .sub 82 8, .ite .gt 83 56 20 56, .bin .sub 20 84, .lit 0x4024000000000000 (10) 1, .bin .sub 8 86, .ite .gt 87 56 56 85, .ite .gt 81 56 88 56, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 90 9, .ite .gt 91 56 20 56, .bin .sub 20 92, .lit 0x3fe3333333333333 (3) 5]
def B3 : List Node := [.bin .sub 9 94, .ite .gt 95 56 56 93, .ite .gt 89 56 96 56, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 98 10, .ite .gt 99 56 20 56, .bin .sub 20 100, .bin .sub 10 59, .ite .gt 102 56 56 101, .ite .gt 97 56 103 56, .lit 0x4059000000000000 (100) 1, .bin .sub 105 11, .ite .gt 106 56 20 56, .bin .sub 20 107, .lit 0x40d3880000000000 (20000) 1, .bin .sub 11 109, .ite .gt 110 56 56 108, .ite .gt 104 56 111 56, .lit 0x408f400000000000 (1000) 1, .bin .sub 113 12, .ite .gt 114 56 20 56, .bin .sub 20 115, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 12 117, .ite .gt 118 56 56 116]
def B4 : List Node := [.ite .gt 112 56 119 56, .bin .sub 82 13, .ite .gt 121 56 20 56, .bin .sub 20 122, .bin .sub 13 86, .ite .gt 124 56 56 123, .ite .gt 120 56 125 56, .bin .sub 90 14, .ite .gt 127 56 20 56, .bin .sub 20 128, .lit 0x4014000000000000 (5) 1, .bin .sub 14 130, .ite .gt 131 56 56 129, .ite .gt 126 56 132 56, .bin .sub 22 15, .ite .gt 134 56 20 56, .bin .sub 20 135, .lit 0x4008000000000000 (3) 1, .bin .sub 15 137, .ite .gt 138 56 56 136, .ite .gt 133 56 139 56, .bin .sub 105 16, .ite .gt 141 56 20 56, .bin .sub 20 142, .bin .sub 16 109]
def B5 : List Node := [.ite .gt 144 56 56 143, .ite .gt 140 56 145 56, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 147 17, .ite .gt 148 56 20 56, .bin .sub 20 149, .lit 0x3fc999999999999a (1) 5, .bin .sub 17 151, .ite .gt 152 56 56 150, .ite .gt 146 56 153 56, .bin .sub 54 18, .ite .gt 155 56 20 56, .bin .sub 20 156, .lit 0x3fa47ae147ae147b (1) 25, .bin .sub 18 158, .ite .gt 159 56 56 157, .ite .gt 154 56 160 56, .bin .sub 90 19, .ite .gt 162 56 20 56, .bin .sub 20 163, .bin .sub 19 20, .ite .gt 165 56 56 164, .ite .gt 161 56 166 56, .bin .sub 18 0, .ite .gt 168 56 56 167]
def B6 : List Node := [.lit 0x4000000000000000 (2) 1, .bin .mul 13 170, .bin .sub 17 171, .ite .gt 172 56 20 56, .bin .sub 20 173, .bin .mul 14 170, .bin .sub 17 175, .ite .gt 176 56 56 174, .ite .gt 169 56 177 56, .bin .sub 55 42, .bin .sub 59 0, .bin .sub 42 180, .ite .gt 181 56 20 56, .bin .sub 20 182, .ite .gt 179 56 56 183, .ite .gt 178 56 184 56, .bin .sub 62 46, .bin .sub 65 1, .bin .sub 46 187, .ite .gt 188 56 20 56, .bin .sub 20 189, .ite .gt 186 56 56 190, .ite .gt 185 56 191 56, .bin .sub 72 2, .bin .sub 53 193]
def B7 : List Node := [.ite .gt 194 56 20 56, .bin .sub 20 195, .ite .gt 192 56 196 56, .una .abs 0, .una .abs 1, .bin .add 198 199, .una .abs 2, .bin .add 200 201, .una .abs 3, .bin .add 202 203, .una .abs 7, .bin .add 204 205, .una .abs 8, .bin .add 206 207, .una .abs 9, .bin .add 208 209, .una .abs 10, .bin .add 210 211, .una .abs 11, .bin .add 212 213, .una .abs 12, .bin .add 214 215, .una .abs 13, .bin .add 216 217, .una .abs 14]
def B8 : List Node := [.bin .add 218 219, .una .abs 15, .bin .add 220 221, .una .abs 16, .bin .add 222 223, .una .abs 17, .bin .add 224 225, .una .abs 18, .bin .add 226 227, .una .abs 19, .bin .add 228 229, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 231 230, .ite .gt 232 56 20 56, .una .neg 7, .ite .gt 234 56 56 233, .ite .gt 7 56 56 235, .ite .gt 236 56 197 56, .ite .gt 237 56 43 0, .bin .add 1 46, .ite .gt 237 56 239 1, .bin .add 2 53, .ite .gt 237 56 241 2, .bin .mul 8 16, .bin .sub 243 241]
def B9 : List Node := [.ite .gt 244 56 3 20, .ite .gt 237 56 245 3, .ite .gt 237 56 36 4, .ite .gt 237 56 51 5, .una .rcp 8, .bin .mul 241 249, .ite .gt 237 56 250 6, .ite .gt 237 56 56 20, .lit 0x3f60624dd2f1a9fc (1152921504606847) 576460752303423488, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3fa47ae147ae147b (5764607523034235) 144115188075855872]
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
theorem S0 (E : Eqs s u f) : f 20 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 21 = f 1 * f 13 ∧ f 22 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 23 = f 17 * f 22 ∧ f 24 = f 11 * f 19 ∧ f 25 = (f 18)⁻¹ ∧ f 26 = f 24 * f 25 ∧ f 27 = f 23 * f 26 ∧ f 28 = f 21 + f 27 ∧ f 29 = f 13 + f 23 ∧ f 30 = (f 29)⁻¹ ∧ f 31 = f 28 * f 30 ∧ f 32 = f 15 * f 31 ∧ f 33 = f 12 + f 31 ∧ f 34 = (f 33)⁻¹ ∧ f 35 = f 32 * f 34 ∧ f 36 = f 20 + f 35 ∧ f 37 = f 18 * f 36 ∧ f 38 = f 37 - f 0 ∧ f 39 = f 17 * f 38 ∧ f 40 = f 14 + f 23 ∧ f 41 = (f 40)⁻¹ ∧ f 42 = f 39 * f 41 ∧ f 43 = f 0 + f 42 ∧ f 44 = f 26 - f 1 ∧ True := (k0 E).1
theorem r20 (E : Eqs s u f) : f 20 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 1 * f 13 := (S0 E).2.1
theorem r22 (E : Eqs s u f) : f 22 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 17 * f 22 := (S0 E).2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 11 * f 19 := (S0 E).2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (f 18)⁻¹ := (S0 E).2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 24 * f 25 := (S0 E).2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 23 * f 26 := (S0 E).2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 21 + f 27 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 13 + f 23 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (f 29)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 28 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 15 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 12 + f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (f 33)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 32 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 20 + f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 18 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 37 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 17 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 14 + f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (f 40)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 39 * f 41 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 0 + f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 26 - f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 45 = f 17 * f 44 ∧ f 46 = f 30 * f 45 ∧ f 47 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 48 = f 17 * f 47 ∧ f 49 = f 9 * f 10 ∧ f 50 = f 26 + f 31 ∧ f 51 = f 49 * f 50 ∧ f 52 = f 48 * f 51 ∧ f 53 = f 19 * f 52 ∧ f 54 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 55 = f 54 - f 0 ∧ f 56 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 57 = sel (f 56 < f 55) (f 20) (f 56) ∧ f 58 = f 20 - f 57 ∧ f 59 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 60 = f 0 - f 59 ∧ f 61 = sel (f 56 < f 60) (f 56) (f 58) ∧ f 62 = -f 1 ∧ f 63 = sel (f 56 < f 62) (f 20) (f 56) ∧ f 64 = f 20 - f 63 ∧ f 65 = (((250000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 66 = f 1 - f 65 ∧ f 67 = sel (f 56 < f 66) (f 56) (f 64) ∧ f 68 = sel (f 56 < f 61) (f 67) (f 56) ∧ f 69 = -f 2 ∧ True := (k1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 17 * f 44 := (S1 E).1
theorem r46 (E : Eqs s u f) : f 46 = f 30 * f 45 := (S1 E).2.1
theorem r47 (E : Eqs s u f) : f 47 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 17 * f 47 := (S1 E).2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 9 * f 10 := (S1 E).2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 26 + f 31 := (S1 E).2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 49 * f 50 := (S1 E).2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 48 * f 51 := (S1 E).2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 19 * f 52 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((1) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 54 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 56 < f 55) (f 20) (f 56) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 20 - f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 0 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 56 < f 60) (f 56) (f 58) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 56 < f 62) (f 20) (f 56) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 20 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = (((250000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 1 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 56 < f 66) (f 56) (f 64) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 56 < f 61) (f 67) (f 56) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 70 = sel (f 56 < f 69) (f 20) (f 56) ∧ f 71 = f 20 - f 70 ∧ f 72 = (((25000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 73 = f 2 - f 72 ∧ f 74 = sel (f 56 < f 73) (f 56) (f 71) ∧ f 75 = sel (f 56 < f 68) (f 74) (f 56) ∧ f 76 = -f 3 ∧ f 77 = sel (f 56 < f 76) (f 20) (f 56) ∧ f 78 = f 20 - f 77 ∧ f 79 = f 3 - f 20 ∧ f 80 = sel (f 56 < f 79) (f 56) (f 78) ∧ f 81 = sel (f 56 < f 75) (f 80) (f 56) ∧ f 82 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 83 = f 82 - f 8 ∧ f 84 = sel (f 56 < f 83) (f 20) (f 56) ∧ f 85 = f 20 - f 84 ∧ f 86 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 87 = f 8 - f 86 ∧ f 88 = sel (f 56 < f 87) (f 56) (f 85) ∧ f 89 = sel (f 56 < f 81) (f 88) (f 56) ∧ f 90 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 91 = f 90 - f 9 ∧ f 92 = sel (f 56 < f 91) (f 20) (f 56) ∧ f 93 = f 20 - f 92 ∧ f 94 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 56 < f 69) (f 20) (f 56) := (S2 E).1
theorem r71 (E : Eqs s u f) : f 71 = f 20 - f 70 := (S2 E).2.1
theorem r72 (E : Eqs s u f) : f 72 = (((25000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 2 - f 72 := (S2 E).2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 56 < f 73) (f 56) (f 71) := (S2 E).2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 56 < f 68) (f 74) (f 56) := (S2 E).2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = -f 3 := (S2 E).2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 56 < f 76) (f 20) (f 56) := (S2 E).2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 20 - f 77 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 3 - f 20 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 56 < f 79) (f 56) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 56 < f 75) (f 80) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 82 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 56 < f 83) (f 20) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 20 - f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 8 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 56 < f 87) (f 56) (f 85) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 56 < f 81) (f 88) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 90 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 56 < f 91) (f 20) (f 56) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 20 - f 92 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 95 = f 9 - f 94 ∧ f 96 = sel (f 56 < f 95) (f 56) (f 93) ∧ f 97 = sel (f 56 < f 89) (f 96) (f 56) ∧ f 98 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 99 = f 98 - f 10 ∧ f 100 = sel (f 56 < f 99) (f 20) (f 56) ∧ f 101 = f 20 - f 100 ∧ f 102 = f 10 - f 59 ∧ f 103 = sel (f 56 < f 102) (f 56) (f 101) ∧ f 104 = sel (f 56 < f 97) (f 103) (f 56) ∧ f 105 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 106 = f 105 - f 11 ∧ f 107 = sel (f 56 < f 106) (f 20) (f 56) ∧ f 108 = f 20 - f 107 ∧ f 109 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 110 = f 11 - f 109 ∧ f 111 = sel (f 56 < f 110) (f 56) (f 108) ∧ f 112 = sel (f 56 < f 104) (f 111) (f 56) ∧ f 113 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 114 = f 113 - f 12 ∧ f 115 = sel (f 56 < f 114) (f 20) (f 56) ∧ f 116 = f 20 - f 115 ∧ f 117 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 118 = f 12 - f 117 ∧ f 119 = sel (f 56 < f 118) (f 56) (f 116) ∧ True := (k3 E).1
theorem r95 (E : Eqs s u f) : f 95 = f 9 - f 94 := (S3 E).1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 56 < f 95) (f 56) (f 93) := (S3 E).2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 56 < f 89) (f 96) (f 56) := (S3 E).2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 98 - f 10 := (S3 E).2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 56 < f 99) (f 20) (f 56) := (S3 E).2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 20 - f 100 := (S3 E).2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 10 - f 59 := (S3 E).2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 56 < f 102) (f 56) (f 101) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 56 < f 97) (f 103) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 105 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 56 < f 106) (f 20) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 20 - f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 11 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 56 < f 110) (f 56) (f 108) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 56 < f 104) (f 111) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 113 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 56 < f 114) (f 20) (f 56) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 20 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 12 - f 117 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 56 < f 118) (f 56) (f 116) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 120 = sel (f 56 < f 112) (f 119) (f 56) ∧ f 121 = f 82 - f 13 ∧ f 122 = sel (f 56 < f 121) (f 20) (f 56) ∧ f 123 = f 20 - f 122 ∧ f 124 = f 13 - f 86 ∧ f 125 = sel (f 56 < f 124) (f 56) (f 123) ∧ f 126 = sel (f 56 < f 120) (f 125) (f 56) ∧ f 127 = f 90 - f 14 ∧ f 128 = sel (f 56 < f 127) (f 20) (f 56) ∧ f 129 = f 20 - f 128 ∧ f 130 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 131 = f 14 - f 130 ∧ f 132 = sel (f 56 < f 131) (f 56) (f 129) ∧ f 133 = sel (f 56 < f 126) (f 132) (f 56) ∧ f 134 = f 22 - f 15 ∧ f 135 = sel (f 56 < f 134) (f 20) (f 56) ∧ f 136 = f 20 - f 135 ∧ f 137 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 138 = f 15 - f 137 ∧ f 139 = sel (f 56 < f 138) (f 56) (f 136) ∧ f 140 = sel (f 56 < f 133) (f 139) (f 56) ∧ f 141 = f 105 - f 16 ∧ f 142 = sel (f 56 < f 141) (f 20) (f 56) ∧ f 143 = f 20 - f 142 ∧ f 144 = f 16 - f 109 ∧ True := (k4 E).1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 56 < f 112) (f 119) (f 56) := (S4 E).1
theorem r121 (E : Eqs s u f) : f 121 = f 82 - f 13 := (S4 E).2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 56 < f 121) (f 20) (f 56) := (S4 E).2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 20 - f 122 := (S4 E).2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 13 - f 86 := (S4 E).2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 56 < f 124) (f 56) (f 123) := (S4 E).2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 56 < f 120) (f 125) (f 56) := (S4 E).2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 90 - f 14 := (S4 E).2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 56 < f 127) (f 20) (f 56) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 20 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 14 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 56 < f 131) (f 56) (f 129) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 56 < f 126) (f 132) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 22 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 56 < f 134) (f 20) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 20 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 15 - f 137 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 56 < f 138) (f 56) (f 136) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 56 < f 133) (f 139) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 105 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 56 < f 141) (f 20) (f 56) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 20 - f 142 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 16 - f 109 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 145 = sel (f 56 < f 144) (f 56) (f 143) ∧ f 146 = sel (f 56 < f 140) (f 145) (f 56) ∧ f 147 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 148 = f 147 - f 17 ∧ f 149 = sel (f 56 < f 148) (f 20) (f 56) ∧ f 150 = f 20 - f 149 ∧ f 151 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 152 = f 17 - f 151 ∧ f 153 = sel (f 56 < f 152) (f 56) (f 150) ∧ f 154 = sel (f 56 < f 146) (f 153) (f 56) ∧ f 155 = f 54 - f 18 ∧ f 156 = sel (f 56 < f 155) (f 20) (f 56) ∧ f 157 = f 20 - f 156 ∧ f 158 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 159 = f 18 - f 158 ∧ f 160 = sel (f 56 < f 159) (f 56) (f 157) ∧ f 161 = sel (f 56 < f 154) (f 160) (f 56) ∧ f 162 = f 90 - f 19 ∧ f 163 = sel (f 56 < f 162) (f 20) (f 56) ∧ f 164 = f 20 - f 163 ∧ f 165 = f 19 - f 20 ∧ f 166 = sel (f 56 < f 165) (f 56) (f 164) ∧ f 167 = sel (f 56 < f 161) (f 166) (f 56) ∧ f 168 = f 18 - f 0 ∧ f 169 = sel (f 56 < f 168) (f 56) (f 167) ∧ True := (k5 E).1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 56 < f 144) (f 56) (f 143) := (S5 E).1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 56 < f 140) (f 145) (f 56) := (S5 E).2.1
theorem r147 (E : Eqs s u f) : f 147 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S5 E).2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 147 - f 17 := (S5 E).2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 56 < f 148) (f 20) (f 56) := (S5 E).2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 20 - f 149 := (S5 E).2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 17 - f 151 := (S5 E).2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 56 < f 152) (f 56) (f 150) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 56 < f 146) (f 153) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 54 - f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 56 < f 155) (f 20) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 20 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 18 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 56 < f 159) (f 56) (f 157) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 56 < f 154) (f 160) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 90 - f 19 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 56 < f 162) (f 20) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 20 - f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 19 - f 20 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 56 < f 165) (f 56) (f 164) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 56 < f 161) (f 166) (f 56) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 18 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 56 < f 168) (f 56) (f 167) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 170 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 171 = f 13 * f 170 ∧ f 172 = f 17 - f 171 ∧ f 173 = sel (f 56 < f 172) (f 20) (f 56) ∧ f 174 = f 20 - f 173 ∧ f 175 = f 14 * f 170 ∧ f 176 = f 17 - f 175 ∧ f 177 = sel (f 56 < f 176) (f 56) (f 174) ∧ f 178 = sel (f 56 < f 169) (f 177) (f 56) ∧ f 179 = f 55 - f 42 ∧ f 180 = f 59 - f 0 ∧ f 181 = f 42 - f 180 ∧ f 182 = sel (f 56 < f 181) (f 20) (f 56) ∧ f 183 = f 20 - f 182 ∧ f 184 = sel (f 56 < f 179) (f 56) (f 183) ∧ f 185 = sel (f 56 < f 178) (f 184) (f 56) ∧ f 186 = f 62 - f 46 ∧ f 187 = f 65 - f 1 ∧ f 188 = f 46 - f 187 ∧ f 189 = sel (f 56 < f 188) (f 20) (f 56) ∧ f 190 = f 20 - f 189 ∧ f 191 = sel (f 56 < f 186) (f 56) (f 190) ∧ f 192 = sel (f 56 < f 185) (f 191) (f 56) ∧ f 193 = f 72 - f 2 ∧ f 194 = f 53 - f 193 ∧ True := (k6 E).1
theorem r170 (E : Eqs s u f) : f 170 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).1
theorem r171 (E : Eqs s u f) : f 171 = f 13 * f 170 := (S6 E).2.1
theorem r172 (E : Eqs s u f) : f 172 = f 17 - f 171 := (S6 E).2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 56 < f 172) (f 20) (f 56) := (S6 E).2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 20 - f 173 := (S6 E).2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 14 * f 170 := (S6 E).2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 17 - f 175 := (S6 E).2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 56 < f 176) (f 56) (f 174) := (S6 E).2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 56 < f 169) (f 177) (f 56) := (S6 E).2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 55 - f 42 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 59 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 42 - f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 56 < f 181) (f 20) (f 56) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 20 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 56 < f 179) (f 56) (f 183) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 56 < f 178) (f 184) (f 56) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 62 - f 46 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 65 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 46 - f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 56 < f 188) (f 20) (f 56) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 20 - f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 56 < f 186) (f 56) (f 190) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 56 < f 185) (f 191) (f 56) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 72 - f 2 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 53 - f 193 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 195 = sel (f 56 < f 194) (f 20) (f 56) ∧ f 196 = f 20 - f 195 ∧ f 197 = sel (f 56 < f 192) (f 196) (f 56) ∧ f 198 = |f 0| ∧ f 199 = |f 1| ∧ f 200 = f 198 + f 199 ∧ f 201 = |f 2| ∧ f 202 = f 200 + f 201 ∧ f 203 = |f 3| ∧ f 204 = f 202 + f 203 ∧ f 205 = |f 7| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 8| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 9| ∧ f 210 = f 208 + f 209 ∧ f 211 = |f 10| ∧ f 212 = f 210 + f 211 ∧ f 213 = |f 11| ∧ f 214 = f 212 + f 213 ∧ f 215 = |f 12| ∧ f 216 = f 214 + f 215 ∧ f 217 = |f 13| ∧ f 218 = f 216 + f 217 ∧ f 219 = |f 14| ∧ True := (k7 E).1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 56 < f 194) (f 20) (f 56) := (S7 E).1
theorem r196 (E : Eqs s u f) : f 196 = f 20 - f 195 := (S7 E).2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 56 < f 192) (f 196) (f 56) := (S7 E).2.2.1
theorem r198 (E : Eqs s u f) : f 198 = |f 0| := (S7 E).2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 1| := (S7 E).2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 2| := (S7 E).2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 7| := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 8| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 9| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = |f 10| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 210 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 11| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 212 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = |f 12| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 214 + f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = |f 13| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = f 216 + f 217 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = |f 14| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 220 = f 218 + f 219 ∧ f 221 = |f 15| ∧ f 222 = f 220 + f 221 ∧ f 223 = |f 16| ∧ f 224 = f 222 + f 223 ∧ f 225 = |f 17| ∧ f 226 = f 224 + f 225 ∧ f 227 = |f 18| ∧ f 228 = f 226 + f 227 ∧ f 229 = |f 19| ∧ f 230 = f 228 + f 229 ∧ f 231 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 232 = f 231 - f 230 ∧ f 233 = sel (f 56 < f 232) (f 20) (f 56) ∧ f 234 = -f 7 ∧ f 235 = sel (f 56 < f 234) (f 56) (f 233) ∧ f 236 = sel (f 56 < f 7) (f 56) (f 235) ∧ f 237 = sel (f 56 < f 236) (f 197) (f 56) ∧ f 238 = sel (f 56 < f 237) (f 43) (f 0) ∧ f 239 = f 1 + f 46 ∧ f 240 = sel (f 56 < f 237) (f 239) (f 1) ∧ f 241 = f 2 + f 53 ∧ f 242 = sel (f 56 < f 237) (f 241) (f 2) ∧ f 243 = f 8 * f 16 ∧ f 244 = f 243 - f 241 ∧ True := (k8 E).1
theorem r220 (E : Eqs s u f) : f 220 = f 218 + f 219 := (S8 E).1
theorem r221 (E : Eqs s u f) : f 221 = |f 15| := (S8 E).2.1
theorem r222 (E : Eqs s u f) : f 222 = f 220 + f 221 := (S8 E).2.2.1
theorem r223 (E : Eqs s u f) : f 223 = |f 16| := (S8 E).2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = f 222 + f 223 := (S8 E).2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = |f 17| := (S8 E).2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 224 + f 225 := (S8 E).2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = |f 18| := (S8 E).2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 226 + f 227 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = |f 19| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = f 228 + f 229 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = f 231 - f 230 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = sel (f 56 < f 232) (f 20) (f 56) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = -f 7 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = sel (f 56 < f 234) (f 56) (f 233) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = sel (f 56 < f 7) (f 56) (f 235) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = sel (f 56 < f 236) (f 197) (f 56) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = sel (f 56 < f 237) (f 43) (f 0) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 1 + f 46 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = sel (f 56 < f 237) (f 239) (f 1) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 2 + f 53 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = sel (f 56 < f 237) (f 241) (f 2) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = f 8 * f 16 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = f 243 - f 241 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 245 = sel (f 56 < f 244) (f 3) (f 20) ∧ f 246 = sel (f 56 < f 237) (f 245) (f 3) ∧ f 247 = sel (f 56 < f 237) (f 36) (f 4) ∧ f 248 = sel (f 56 < f 237) (f 51) (f 5) ∧ f 249 = (f 8)⁻¹ ∧ f 250 = f 241 * f 249 ∧ f 251 = sel (f 56 < f 237) (f 250) (f 6) ∧ f 252 = sel (f 56 < f 237) (f 56) (f 20) ∧ f 253 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 254 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 255 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 256 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 257 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 258 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 259 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 260 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 261 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) ∧ True := a9 E
theorem r245 (E : Eqs s u f) : f 245 = sel (f 56 < f 244) (f 3) (f 20) := (S9 E).1
theorem r246 (E : Eqs s u f) : f 246 = sel (f 56 < f 237) (f 245) (f 3) := (S9 E).2.1
theorem r247 (E : Eqs s u f) : f 247 = sel (f 56 < f 237) (f 36) (f 4) := (S9 E).2.2.1
theorem r248 (E : Eqs s u f) : f 248 = sel (f 56 < f 237) (f 51) (f 5) := (S9 E).2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = (f 8)⁻¹ := (S9 E).2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = f 241 * f 249 := (S9 E).2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = sel (f 56 < f 237) (f 250) (f 6) := (S9 E).2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 56 < f 237) (f 56) (f 20) := (S9 E).2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = (((1152921504606847) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r259 (E : Eqs s u f) : f 259 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r260 (E : Eqs s u f) : f 260 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r261 (E : Eqs s u f) : f 261 = (((5764607523034235) : ℤ) : ℝ) / ((144115188075855872 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n20 (E : Eqs s u f) : f 20 = (1:ℝ) := lit_of (r20 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (1/2:ℝ) := lit_of (r22 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (1/10:ℝ) := lit_of (r47 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (1/500:ℝ) := lit_of (r54 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (0:ℝ) := lit_of (r56 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (2/25:ℝ) := lit_of (r59 E) (by norm_num)
theorem n65 (E : Eqs s u f) : f 65 = (250000:ℝ) := lit_of (r65 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (25000:ℝ) := lit_of (r72 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1/20:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (10:ℝ) := lit_of (r86 E) (by norm_num)
theorem n90 (E : Eqs s u f) : f 90 = (1/50:ℝ) := lit_of (r90 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (3/5:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (1/200:ℝ) := lit_of (r98 E) (by norm_num)
theorem n105 (E : Eqs s u f) : f 105 = (100:ℝ) := lit_of (r105 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (20000:ℝ) := lit_of (r109 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (1000:ℝ) := lit_of (r113 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (100000:ℝ) := lit_of (r117 E) (by norm_num)
theorem n130 (E : Eqs s u f) : f 130 = (5:ℝ) := lit_of (r130 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (3:ℝ) := lit_of (r137 E) (by norm_num)
theorem n147 (E : Eqs s u f) : f 147 = (1/1000:ℝ) := lit_of (r147 E) (by norm_num)
theorem n151 (E : Eqs s u f) : f 151 = (1/5:ℝ) := lit_of (r151 E) (by norm_num)
theorem n158 (E : Eqs s u f) : f 158 = (1/25:ℝ) := lit_of (r158 E) (by norm_num)
theorem n170 (E : Eqs s u f) : f 170 = (2:ℝ) := lit_of (r170 E) (by norm_num)
theorem n231 (E : Eqs s u f) : f 231 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r231 E) (by norm_num)
theorem n253 (E : Eqs s u f) : f 253 = (1152921504606847/576460752303423488:ℝ) := lit_of (r253 E) (by norm_num)
theorem n254 (E : Eqs s u f) : f 254 = (5764607523034235/72057594037927936:ℝ) := lit_of (r254 E) (by norm_num)
theorem n255 (E : Eqs s u f) : f 255 = (3602879701896397/72057594037927936:ℝ) := lit_of (r255 E) (by norm_num)
theorem n256 (E : Eqs s u f) : f 256 = (5764607523034235/288230376151711744:ℝ) := lit_of (r256 E) (by norm_num)
theorem n257 (E : Eqs s u f) : f 257 = (5404319552844595/9007199254740992:ℝ) := lit_of (r257 E) (by norm_num)
theorem n258 (E : Eqs s u f) : f 258 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r258 E) (by norm_num)
theorem n259 (E : Eqs s u f) : f 259 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r259 E) (by norm_num)
theorem n260 (E : Eqs s u f) : f 260 = (3602879701896397/18014398509481984:ℝ) := lit_of (r260 E) (by norm_num)
theorem n261 (E : Eqs s u f) : f 261 = (5764607523034235/144115188075855872:ℝ) := lit_of (r261 E) (by norm_num)
def P57 (f : ℕ → ℝ) : Prop := (f 56 < f 55)
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_if (r57 E) (n20 E) (n56 E) Iff.rfl
def P58 (f : ℕ → ℝ) : Prop := ¬P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_not (r58 E) (n20 E) (b57 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 60) ∧ P58 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n56 E) (b58 E)
def P63 (f : ℕ → ℝ) : Prop := (f 56 < f 62)
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_if (r63 E) (n20 E) (n56 E) Iff.rfl
def P64 (f : ℕ → ℝ) : Prop := ¬P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_not (r64 E) (n20 E) (b63 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 66) ∧ P64 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n56 E) (b64 E)
def P68 (f : ℕ → ℝ) : Prop := P61 f ∧ P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and (r68 E) ((gt_zero (n56 E) rfl).trans (says_pos (b61 E))) (b67 E) (n56 E)
def P70 (f : ℕ → ℝ) : Prop := (f 56 < f 69)
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_if (r70 E) (n20 E) (n56 E) Iff.rfl
def P71 (f : ℕ → ℝ) : Prop := ¬P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_not (r71 E) (n20 E) (b70 E)
def P74 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 73) ∧ P71 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and_not (r74 E) Iff.rfl (n56 E) (b71 E)
def P75 (f : ℕ → ℝ) : Prop := P68 f ∧ P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and (r75 E) ((gt_zero (n56 E) rfl).trans (says_pos (b68 E))) (b74 E) (n56 E)
def P77 (f : ℕ → ℝ) : Prop := (f 56 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n20 E) (n56 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n20 E) (b77 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 79) ∧ P78 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n56 E) (b78 E)
def P81 (f : ℕ → ℝ) : Prop := P75 f ∧ P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and (r81 E) ((gt_zero (n56 E) rfl).trans (says_pos (b75 E))) (b80 E) (n56 E)
def P84 (f : ℕ → ℝ) : Prop := (f 56 < f 83)
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_if (r84 E) (n20 E) (n56 E) Iff.rfl
def P85 (f : ℕ → ℝ) : Prop := ¬P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_not (r85 E) (n20 E) (b84 E)
def P88 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 87) ∧ P85 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and_not (r88 E) Iff.rfl (n56 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := P81 f ∧ P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and (r89 E) ((gt_zero (n56 E) rfl).trans (says_pos (b81 E))) (b88 E) (n56 E)
def P92 (f : ℕ → ℝ) : Prop := (f 56 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n20 E) (n56 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n20 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 95) ∧ P93 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and_not (r96 E) Iff.rfl (n56 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := P89 f ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and (r97 E) ((gt_zero (n56 E) rfl).trans (says_pos (b89 E))) (b96 E) (n56 E)
def P100 (f : ℕ → ℝ) : Prop := (f 56 < f 99)
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_if (r100 E) (n20 E) (n56 E) Iff.rfl
def P101 (f : ℕ → ℝ) : Prop := ¬P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_not (r101 E) (n20 E) (b100 E)
def P103 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 102) ∧ P101 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and_not (r103 E) Iff.rfl (n56 E) (b101 E)
def P104 (f : ℕ → ℝ) : Prop := P97 f ∧ P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and (r104 E) ((gt_zero (n56 E) rfl).trans (says_pos (b97 E))) (b103 E) (n56 E)
def P107 (f : ℕ → ℝ) : Prop := (f 56 < f 106)
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_if (r107 E) (n20 E) (n56 E) Iff.rfl
def P108 (f : ℕ → ℝ) : Prop := ¬P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_not (r108 E) (n20 E) (b107 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 110) ∧ P108 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n56 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := P104 f ∧ P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and (r112 E) ((gt_zero (n56 E) rfl).trans (says_pos (b104 E))) (b111 E) (n56 E)
def P115 (f : ℕ → ℝ) : Prop := (f 56 < f 114)
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_if (r115 E) (n20 E) (n56 E) Iff.rfl
def P116 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_not (r116 E) (n20 E) (b115 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 118) ∧ P116 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n56 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := P112 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n56 E) rfl).trans (says_pos (b112 E))) (b119 E) (n56 E)
def P122 (f : ℕ → ℝ) : Prop := (f 56 < f 121)
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_if (r122 E) (n20 E) (n56 E) Iff.rfl
def P123 (f : ℕ → ℝ) : Prop := ¬P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_not (r123 E) (n20 E) (b122 E)
def P125 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 124) ∧ P123 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and_not (r125 E) Iff.rfl (n56 E) (b123 E)
def P126 (f : ℕ → ℝ) : Prop := P120 f ∧ P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and (r126 E) ((gt_zero (n56 E) rfl).trans (says_pos (b120 E))) (b125 E) (n56 E)
def P128 (f : ℕ → ℝ) : Prop := (f 56 < f 127)
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_if (r128 E) (n20 E) (n56 E) Iff.rfl
def P129 (f : ℕ → ℝ) : Prop := ¬P128 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_not (r129 E) (n20 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 131) ∧ P129 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and_not (r132 E) Iff.rfl (n56 E) (b129 E)
def P133 (f : ℕ → ℝ) : Prop := P126 f ∧ P132 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and (r133 E) ((gt_zero (n56 E) rfl).trans (says_pos (b126 E))) (b132 E) (n56 E)
def P135 (f : ℕ → ℝ) : Prop := (f 56 < f 134)
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_if (r135 E) (n20 E) (n56 E) Iff.rfl
def P136 (f : ℕ → ℝ) : Prop := ¬P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_not (r136 E) (n20 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 138) ∧ P136 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and_not (r139 E) Iff.rfl (n56 E) (b136 E)
def P140 (f : ℕ → ℝ) : Prop := P133 f ∧ P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and (r140 E) ((gt_zero (n56 E) rfl).trans (says_pos (b133 E))) (b139 E) (n56 E)
def P142 (f : ℕ → ℝ) : Prop := (f 56 < f 141)
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_if (r142 E) (n20 E) (n56 E) Iff.rfl
def P143 (f : ℕ → ℝ) : Prop := ¬P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_not (r143 E) (n20 E) (b142 E)
def P145 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 144) ∧ P143 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and_not (r145 E) Iff.rfl (n56 E) (b143 E)
def P146 (f : ℕ → ℝ) : Prop := P140 f ∧ P145 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and (r146 E) ((gt_zero (n56 E) rfl).trans (says_pos (b140 E))) (b145 E) (n56 E)
def P149 (f : ℕ → ℝ) : Prop := (f 56 < f 148)
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_if (r149 E) (n20 E) (n56 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_not (r150 E) (n20 E) (b149 E)
def P153 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 152) ∧ P150 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and_not (r153 E) Iff.rfl (n56 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := P146 f ∧ P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and (r154 E) ((gt_zero (n56 E) rfl).trans (says_pos (b146 E))) (b153 E) (n56 E)
def P156 (f : ℕ → ℝ) : Prop := (f 56 < f 155)
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_if (r156 E) (n20 E) (n56 E) Iff.rfl
def P157 (f : ℕ → ℝ) : Prop := ¬P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_not (r157 E) (n20 E) (b156 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 159) ∧ P157 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n56 E) (b157 E)
def P161 (f : ℕ → ℝ) : Prop := P154 f ∧ P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n56 E) rfl).trans (says_pos (b154 E))) (b160 E) (n56 E)
def P163 (f : ℕ → ℝ) : Prop := (f 56 < f 162)
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_if (r163 E) (n20 E) (n56 E) Iff.rfl
def P164 (f : ℕ → ℝ) : Prop := ¬P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_not (r164 E) (n20 E) (b163 E)
def P166 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 165) ∧ P164 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_and_not (r166 E) Iff.rfl (n56 E) (b164 E)
def P167 (f : ℕ → ℝ) : Prop := P161 f ∧ P166 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_and (r167 E) ((gt_zero (n56 E) rfl).trans (says_pos (b161 E))) (b166 E) (n56 E)
def P169 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 168) ∧ P167 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and_not (r169 E) Iff.rfl (n56 E) (b167 E)
def P173 (f : ℕ → ℝ) : Prop := (f 56 < f 172)
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_if (r173 E) (n20 E) (n56 E) Iff.rfl
def P174 (f : ℕ → ℝ) : Prop := ¬P173 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_not (r174 E) (n20 E) (b173 E)
def P177 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 176) ∧ P174 f
theorem b177 (E : Eqs s u f) : Says (f 177) (P177 f) := says_and_not (r177 E) Iff.rfl (n56 E) (b174 E)
def P178 (f : ℕ → ℝ) : Prop := P169 f ∧ P177 f
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_and (r178 E) ((gt_zero (n56 E) rfl).trans (says_pos (b169 E))) (b177 E) (n56 E)
def P182 (f : ℕ → ℝ) : Prop := (f 56 < f 181)
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_if (r182 E) (n20 E) (n56 E) Iff.rfl
def P183 (f : ℕ → ℝ) : Prop := ¬P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_not (r183 E) (n20 E) (b182 E)
def P184 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 179) ∧ P183 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_and_not (r184 E) Iff.rfl (n56 E) (b183 E)
def P185 (f : ℕ → ℝ) : Prop := P178 f ∧ P184 f
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_and (r185 E) ((gt_zero (n56 E) rfl).trans (says_pos (b178 E))) (b184 E) (n56 E)
def P189 (f : ℕ → ℝ) : Prop := (f 56 < f 188)
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_if (r189 E) (n20 E) (n56 E) Iff.rfl
def P190 (f : ℕ → ℝ) : Prop := ¬P189 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_not (r190 E) (n20 E) (b189 E)
def P191 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 186) ∧ P190 f
theorem b191 (E : Eqs s u f) : Says (f 191) (P191 f) := says_and_not (r191 E) Iff.rfl (n56 E) (b190 E)
def P192 (f : ℕ → ℝ) : Prop := P185 f ∧ P191 f
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_and (r192 E) ((gt_zero (n56 E) rfl).trans (says_pos (b185 E))) (b191 E) (n56 E)
def P195 (f : ℕ → ℝ) : Prop := (f 56 < f 194)
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_if (r195 E) (n20 E) (n56 E) Iff.rfl
def P196 (f : ℕ → ℝ) : Prop := ¬P195 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_not (r196 E) (n20 E) (b195 E)
def P197 (f : ℕ → ℝ) : Prop := P192 f ∧ P196 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_and (r197 E) ((gt_zero (n56 E) rfl).trans (says_pos (b192 E))) (b196 E) (n56 E)
def P233 (f : ℕ → ℝ) : Prop := (f 56 < f 232)
theorem b233 (E : Eqs s u f) : Says (f 233) (P233 f) := says_if (r233 E) (n20 E) (n56 E) Iff.rfl
def P235 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 234) ∧ P233 f
theorem b235 (E : Eqs s u f) : Says (f 235) (P235 f) := says_and_not (r235 E) Iff.rfl (n56 E) (b233 E)
def P236 (f : ℕ → ℝ) : Prop := ¬(f 56 < f 7) ∧ P235 f
theorem b236 (E : Eqs s u f) : Says (f 236) (P236 f) := says_and_not (r236 E) Iff.rfl (n56 E) (b235 E)
def P237 (f : ℕ → ℝ) : Prop := P236 f ∧ P197 f
theorem b237 (E : Eqs s u f) : Says (f 237) (P237 f) := says_and (r237 E) ((gt_zero (n56 E) rfl).trans (says_pos (b236 E))) (b197 E) (n56 E)
def P252 (f : ℕ → ℝ) : Prop := ¬P237 f
theorem b252 (E : Eqs s u f) : Says (f 252) (P252 f) := says_unless (r252 E) (n56 E) (n20 E) ((gt_zero (n56 E) rfl).trans (says_pos (b237 E)))
noncomputable def p55 (s u : ℕ → ℝ) : ℝ := ((1/500:ℝ) - (s 0))
theorem t55 (E : Eqs s u f) : f 55 = (p55 s u) := (sub_of (r55 E) (n54 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 56 < f 55) ↔ ((1/500:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (t55 E)))
theorem g1 (E : Eqs s u f) : ¬(f 56 < f 60) ↔ ((s 0) ≤ (2/25:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r60 E) (l0 E) (n59 E))))
noncomputable def p62 (s u : ℕ → ℝ) : ℝ := (-(s 1))
theorem t62 (E : Eqs s u f) : f 62 = (p62 s u) := (neg_of (r62 E) (l1 E))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g2 (E : Eqs s u f) : ¬(f 56 < f 62) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((t62 E).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 56 < f 66) ↔ ((s 1) ≤ (250000:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r66 E) (l1 E) (n65 E))))
theorem g4 (E : Eqs s u f) : ¬(f 56 < f 69) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r69 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 56 < f 73) ↔ ((s 2) ≤ (25000:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r73 E) (l2 E) (n72 E))))
theorem g6 (E : Eqs s u f) : ¬(f 56 < f 76) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r76 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 56 < f 79) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r79 E) (l3 E) (n20 E))))
theorem g8 (E : Eqs s u f) : ¬(f 56 < f 83) ↔ ((1/20:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r83 E) (n82 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 56 < f 87) ↔ ((u 0) ≤ (10:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r87 E) (l8 E) (n86 E))))
theorem g10 (E : Eqs s u f) : ¬(f 56 < f 91) ↔ ((1/50:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r91 E) (n90 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 56 < f 95) ↔ ((u 1) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r95 E) (l9 E) (n94 E))))
theorem g12 (E : Eqs s u f) : ¬(f 56 < f 99) ↔ ((1/200:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r99 E) (n98 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 56 < f 102) ↔ ((u 2) ≤ (2/25:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r102 E) (l10 E) (n59 E))))
theorem g14 (E : Eqs s u f) : ¬(f 56 < f 106) ↔ ((100:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r106 E) (n105 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 56 < f 110) ↔ ((u 3) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r110 E) (l11 E) (n109 E))))
theorem g16 (E : Eqs s u f) : ¬(f 56 < f 114) ↔ ((1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r114 E) (n113 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 56 < f 118) ↔ ((u 4) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r118 E) (l12 E) (n117 E))))
theorem g18 (E : Eqs s u f) : ¬(f 56 < f 121) ↔ ((1/20:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r121 E) (n82 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 56 < f 124) ↔ ((u 5) ≤ (10:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r124 E) (l13 E) (n86 E))))
theorem g20 (E : Eqs s u f) : ¬(f 56 < f 127) ↔ ((1/50:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r127 E) (n90 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 56 < f 131) ↔ ((u 6) ≤ (5:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r131 E) (l14 E) (n130 E))))
theorem g22 (E : Eqs s u f) : ¬(f 56 < f 134) ↔ ((1/2:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r134 E) (n22 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 56 < f 138) ↔ ((u 7) ≤ (3:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r138 E) (l15 E) (n137 E))))
theorem g24 (E : Eqs s u f) : ¬(f 56 < f 141) ↔ ((100:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r141 E) (n105 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 56 < f 144) ↔ ((u 8) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r144 E) (l16 E) (n109 E))))
theorem g26 (E : Eqs s u f) : ¬(f 56 < f 148) ↔ ((1/1000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r148 E) (n147 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 56 < f 152) ↔ ((u 9) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r152 E) (l17 E) (n151 E))))
theorem g28 (E : Eqs s u f) : ¬(f 56 < f 155) ↔ ((1/500:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r155 E) (n54 E) (l18 E))))
theorem g29 (E : Eqs s u f) : ¬(f 56 < f 159) ↔ ((u 10) ≤ (1/25:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r159 E) (l18 E) (n158 E))))
theorem g30 (E : Eqs s u f) : ¬(f 56 < f 162) ↔ ((1/50:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r162 E) (n90 E) (l19 E))))
theorem g31 (E : Eqs s u f) : ¬(f 56 < f 165) ↔ ((u 11) ≤ (1:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r165 E) (l19 E) (n20 E))))
theorem g32 (E : Eqs s u f) : ¬(f 56 < f 234) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((neg_of (r234 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 56 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem g34 (E : Eqs s u f) : ¬(f 56 < f 168) ↔ ((u 10) ≤ (s 0)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r168 E) (l18 E) (l0 E))))
theorem e2 (x0 x1 : ℝ) : (x0 - (x1 * (2:ℝ))) = (x0 - ((2:ℝ) * x1)) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 56 < f 172) ↔ ((u 9) ≤ ((2:ℝ) * (u 5))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r172 E) (l17 E) (mul_of (r171 E) (l13 E) (n170 E))).trans (e2 (u 9) (u 5)))))
theorem g36 (E : Eqs s u f) : ¬(f 56 < f 176) ↔ ((u 9) ≤ ((2:ℝ) * (u 6))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r176 E) (l17 E) (mul_of (r175 E) (l14 E) (n170 E))).trans (e2 (u 9) (u 6)))))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((u 9) * (1/2:ℝ))
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (mul_of (r23 E) (l17 E) (n22 E))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * x1) * (x2⁻¹)) = ((x0 * x1) / x2) := by field_identity
theorem t26 (E : Eqs s u f) : f 26 = (c0 s u) := ((mul_of (r26 E) (mul_of (r24 E) (l11 E) (l19 E)) (rcp_of (r25 E) (l18 E))).trans (e3 (u 3) (u 11) (u 10)))
noncomputable def p30 (s u : ℕ → ℝ) : ℝ := (((u 5) + (p23 s u))⁻¹)
theorem t30 (E : Eqs s u f) : f 30 = (p30 s u) := (rcp_of (r30 E) (add_of (r29 E) (l13 E) (t23 E)))
theorem e4 (x0 x1 x2 x3 : ℝ) : (((x0 * x1) + ((x2 * (1/2:ℝ)) * x3)) * ((x1 + (x2 * (1/2:ℝ)))⁻¹)) = (((x1 * x0) + (((1/2:ℝ) * x2) * x3)) / (x1 + ((1/2:ℝ) * x2))) := by field_identity
theorem t31 (E : Eqs s u f) : f 31 = (c1 s u) := ((mul_of (r31 E) (add_of (r28 E) (mul_of (r21 E) (l1 E) (l13 E)) (mul_of (r27 E) (t23 E) (t26 E))) (t30 E)).trans (e4 (s 1) (u 5) (u 9) (c0 s u)))
theorem e5 (x0 x1 x2 : ℝ) : ((1:ℝ) + ((x0 * x1) * ((x2 + x1)⁻¹))) = ((1:ℝ) + ((x0 * x1) / (x1 + x2))) := by field_identity
theorem t36 (E : Eqs s u f) : f 36 = (c4 s u) := ((add_of (r36 E) (n20 E) (mul_of (r35 E) (mul_of (r32 E) (l15 E) (t31 E)) (rcp_of (r34 E) (add_of (r33 E) (l12 E) (t31 E))))).trans (e5 (u 7) (c1 s u) (u 4)))
theorem t37 (E : Eqs s u f) : f 37 = (c5 s u) := (mul_of (r37 E) (l18 E) (t36 E))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 - x2)) * ((x3 + (x0 * (1/2:ℝ)))⁻¹)) = ((x0 * (x1 - x2)) / (x3 + ((1/2:ℝ) * x0))) := by field_identity
theorem t42 (E : Eqs s u f) : f 42 = (c6 s u) := ((mul_of (r42 E) (mul_of (r39 E) (l17 E) (sub_of (r38 E) (t37 E) (l0 E))) (rcp_of (r41 E) (add_of (r40 E) (l14 E) (t23 E)))).trans (e6 (u 9) (c5 s u) (s 0) (u 6)))
theorem g37 (E : Eqs s u f) : ¬(f 56 < f 179) ↔ (((1/500:ℝ) - (s 0)) ≤ (c6 s u)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r179 E) (t55 E) (t42 E))))
theorem g38 (E : Eqs s u f) : ¬(f 56 < f 181) ↔ ((c6 s u) ≤ ((2/25:ℝ) - (s 0))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r181 E) (t42 E) (sub_of (r180 E) (n59 E) (l0 E)))))
theorem e7 (x0 x1 x2 x3 : ℝ) : (((x0 + (x1 * (1/2:ℝ)))⁻¹) * (x1 * (x2 - x3))) = ((x1 * (x2 - x3)) / (x0 + ((1/2:ℝ) * x1))) := by field_identity
theorem t46 (E : Eqs s u f) : f 46 = (c2 s u) := ((mul_of (r46 E) (t30 E) (mul_of (r45 E) (l17 E) (sub_of (r44 E) (t26 E) (l1 E)))).trans (e7 (u 5) (u 9) (c0 s u) (s 1)))
theorem e8 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g39 (E : Eqs s u f) : ¬(f 56 < f 186) ↔ (((0:ℝ) - (s 1)) ≤ (c2 s u)) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r186 E) (t62 E) (t46 E)).trans (e8 (s 1) (c2 s u)))))
theorem g40 (E : Eqs s u f) : ¬(f 56 < f 188) ↔ ((c2 s u) ≤ ((250000:ℝ) - (s 1))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r188 E) (t46 E) (sub_of (r187 E) (n65 E) (l1 E)))))
theorem e9 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) * (x2 + x3)) = ((x0 * x1) * (x3 + x2)) := by field_identity
theorem t51 (E : Eqs s u f) : f 51 = (c8 s u) := ((mul_of (r51 E) (mul_of (r49 E) (l9 E) (l10 E)) (add_of (r50 E) (t26 E) (t31 E))).trans (e9 (u 1) (u 2) (c0 s u) (c1 s u)))
theorem e10 (x0 x1 x2 : ℝ) : (x0 * ((x1 * (1/10:ℝ)) * x2)) = ((((1/10:ℝ) * x1) * x2) * x0) := by field_identity
theorem t53 (E : Eqs s u f) : f 53 = (c9 s u) := ((mul_of (r53 E) (l19 E) (mul_of (r52 E) (mul_of (r48 E) (l17 E) (n47 E)) (t51 E))).trans (e10 (u 11) (u 9) (c8 s u)))
theorem g41 (E : Eqs s u f) : ¬(f 56 < f 194) ↔ ((c9 s u) ≤ ((25000:ℝ) - (s 2))) := ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff (sub_of (r194 E) (t53 E) (sub_of (r193 E) (n72 E) (l2 E)))))
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (2/25:ℝ) := abs_le_of (r198 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (250000:ℝ) := abs_le_of (r199 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (6250002/25:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (25000:ℝ) := abs_le_of (r201 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (6875002/25:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (1:ℝ) := abs_le_of (r203 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (6875027/25:ℝ) := add_bound (r204 E) (m202 E h) (m203 E h) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (0:ℝ) := abs_le_of (r205 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (6875027/25:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (10:ℝ) := abs_le_of (r207 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (6875277/25:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (3/5:ℝ) := abs_le_of (r209 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (6875292/25:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (2/25:ℝ) := abs_le_of (r211 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (6875294/25:ℝ) := add_bound (r212 E) (m210 E h) (m211 E h) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (20000:ℝ) := abs_le_of (r213 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (7375294/25:ℝ) := add_bound (r214 E) (m212 E h) (m213 E h) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (100000:ℝ) := abs_le_of (r215 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (9875294/25:ℝ) := add_bound (r216 E) (m214 E h) (m215 E h) (by norm_num)
theorem m217 (E : Eqs s u f) (h : Valid s u) : f 217 ≤ (10:ℝ) := abs_le_of (r217 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m218 (E : Eqs s u f) (h : Valid s u) : f 218 ≤ (9875544/25:ℝ) := add_bound (r218 E) (m216 E h) (m217 E h) (by norm_num)
theorem m219 (E : Eqs s u f) (h : Valid s u) : f 219 ≤ (5:ℝ) := abs_le_of (r219 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m220 (E : Eqs s u f) (h : Valid s u) : f 220 ≤ (9875669/25:ℝ) := add_bound (r220 E) (m218 E h) (m219 E h) (by norm_num)
theorem m221 (E : Eqs s u f) (h : Valid s u) : f 221 ≤ (3:ℝ) := abs_le_of (r221 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m222 (E : Eqs s u f) (h : Valid s u) : f 222 ≤ (9875744/25:ℝ) := add_bound (r222 E) (m220 E h) (m221 E h) (by norm_num)
theorem m223 (E : Eqs s u f) (h : Valid s u) : f 223 ≤ (20000:ℝ) := abs_le_of (r223 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m224 (E : Eqs s u f) (h : Valid s u) : f 224 ≤ (10375744/25:ℝ) := add_bound (r224 E) (m222 E h) (m223 E h) (by norm_num)
theorem m225 (E : Eqs s u f) (h : Valid s u) : f 225 ≤ (1/5:ℝ) := abs_le_of (r225 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m226 (E : Eqs s u f) (h : Valid s u) : f 226 ≤ (10375749/25:ℝ) := add_bound (r226 E) (m224 E h) (m225 E h) (by norm_num)
theorem m227 (E : Eqs s u f) (h : Valid s u) : f 227 ≤ (1/25:ℝ) := abs_le_of (r227 E) (l18 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m228 (E : Eqs s u f) (h : Valid s u) : f 228 ≤ (415030:ℝ) := add_bound (r228 E) (m226 E h) (m227 E h) (by norm_num)
theorem m229 (E : Eqs s u f) (h : Valid s u) : f 229 ≤ (1:ℝ) := abs_le_of (r229 E) (l19 E) h.1.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m230 (E : Eqs s u f) (h : Valid s u) : f 230 ≤ (415031:ℝ) := add_bound (r230 E) (m228 E h) (m229 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P237 f) : Valid s u := by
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
  have q78 := q13.1
  have q79 := q13.2
  have q80 := q11.1
  have q81 := q11.2
  have q82 := q9.1
  have q83 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q49) (And.intro ((g3 E).1 q48) (And.intro ((g4 E).1 q51) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q53) ((g7 E).1 q52)))))))) (And.intro (And.intro ((g8 E).1 q55) (And.intro ((g9 E).1 q54) (And.intro ((g10 E).1 q57) (And.intro ((g11 E).1 q56) (And.intro ((g12 E).1 q59) (And.intro ((g13 E).1 q58) (And.intro ((g14 E).1 q61) ((g15 E).1 q60)))))))) (And.intro (And.intro ((g16 E).1 q63) (And.intro ((g17 E).1 q62) (And.intro ((g18 E).1 q65) (And.intro ((g19 E).1 q64) (And.intro ((g20 E).1 q67) (And.intro ((g21 E).1 q66) (And.intro ((g22 E).1 q69) ((g23 E).1 q68)))))))) (And.intro ((g24 E).1 q71) (And.intro ((g25 E).1 q70) (And.intro ((g26 E).1 q73) (And.intro ((g27 E).1 q72) (And.intro ((g28 E).1 q75) (And.intro ((g29 E).1 q74) (And.intro ((g30 E).1 q77) ((g31 E).1 q76))))))))))) (And.intro (And.intro ((g32 E).1 q4) (And.intro ((g33 E).1 q2) (And.intro ((g34 E).1 q14) (And.intro ((g35 E).1 q79) (And.intro ((g36 E).1 q78) (And.intro ((g37 E).1 q80) (And.intro ((g38 E).1 q81) ((g39 E).1 q82)))))))) (And.intro ((g40 E).1 q83) ((g41 E).1 q7))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P237 f := by
  have v61 : P61 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v67 : P67 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v68 : P68 f := And.intro v61 v67
  have v74 : P74 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v75 : P75 f := And.intro v68 v74
  have v80 : P80 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v81 : P81 f := And.intro v75 v80
  have v88 : P88 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v89 : P89 f := And.intro v81 v88
  have v96 : P96 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v97 : P97 f := And.intro v89 v96
  have v103 : P103 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v104 : P104 f := And.intro v97 v103
  have v111 : P111 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v112 : P112 f := And.intro v104 v111
  have v119 : P119 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v120 : P120 f := And.intro v112 v119
  have v125 : P125 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v126 : P126 f := And.intro v120 v125
  have v132 : P132 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v133 : P133 f := And.intro v126 v132
  have v139 : P139 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v140 : P140 f := And.intro v133 v139
  have v145 : P145 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v146 : P146 f := And.intro v140 v145
  have v153 : P153 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v154 : P154 f := And.intro v146 v153
  have v160 : P160 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v161 : P161 f := And.intro v154 v160
  have v166 : P166 f := And.intro ((g31 E).2 h.1.2.2.2.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.2.2.2.2.2.2.1)
  have v167 : P167 f := And.intro v161 v166
  have v169 : P169 f := And.intro ((g34 E).2 h.2.1.2.2.1) v167
  have v177 : P177 f := And.intro ((g36 E).2 h.2.1.2.2.2.2.1) ((g35 E).2 h.2.1.2.2.2.1)
  have v178 : P178 f := And.intro v169 v177
  have v184 : P184 f := And.intro ((g37 E).2 h.2.1.2.2.2.2.2.1) ((g38 E).2 h.2.1.2.2.2.2.2.2.1)
  have v185 : P185 f := And.intro v178 v184
  have v191 : P191 f := And.intro ((g39 E).2 h.2.1.2.2.2.2.2.2.2) ((g40 E).2 h.2.2.1)
  have v192 : P192 f := And.intro v185 v191
  have v197 : P197 f := And.intro v192 ((g41 E).2 h.2.2.2)
  have v235 : P235 f := And.intro ((g32 E).2 h.2.1.1) ((gt_zero (n56 E) rfl).2 (fits (r232 E) (n231 E) (m230 E h) (by norm_num)))
  have v236 : P236 f := And.intro ((g33 E).2 h.2.1.2.1) v235
  have v237 : P237 f := And.intro v236 v197
  exact v237
theorem valid (E : Eqs s u f) : f 56 < f 237 ↔ Valid s u :=
  ((gt_zero (n56 E) rfl).trans (says_pos (b237 E))).trans ⟨back E, forth E⟩
theorem t43 (E : Eqs s u f) : f 43 = (c7 s u) := (add_of (r43 E) (l0 E) (t42 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 238 = (c12 s u) := (pick_yes (r238 E) (valid E) h).trans (t43 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 238 = (s 0) := (pick_no (r238 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t239 (E : Eqs s u f) : f 239 = (c3 s u) := (add_of (r239 E) (l1 E) (t46 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 240 = (c13 s u) := (pick_yes (r240 E) (valid E) h).trans (t239 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 240 = (s 1) := (pick_no (r240 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t241 (E : Eqs s u f) : f 241 = (c10 s u) := (add_of (r241 E) (l2 E) (t53 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 242 = (c14 s u) := (pick_yes (r242 E) (valid E) h).trans (t241 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 242 = (s 2) := (pick_no (r242 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e11 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem t245 (E : Eqs s u f) : f 245 = (c18 s u) := (unless_of (r245 E) ((not_congr (gt_zero (n56 E) rfl)).trans (le_iff ((sub_of (r244 E) (mul_of (r243 E) (l8 E) (l16 E)) (t241 E)).trans (e11 (u 0) (u 8) (c10 s u))))) (l3 E) (n20 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 246 = (c18 s u) := (pick_yes (r246 E) (valid E) h).trans (t245 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 246 = (s 3) := (pick_no (r246 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 247 = (c15 s u) := (pick_yes (r247 E) (valid E) h).trans (t36 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 247 = (s 4) := (pick_no (r247 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 248 = (c16 s u) := (pick_yes (r248 E) (valid E) h).trans (t51 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 248 = (s 5) := (pick_no (r248 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e12 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t250 (E : Eqs s u f) : f 250 = (c11 s u) := ((mul_of (r250 E) (t241 E) (rcp_of (r249 E) (l8 E))).trans (e12 (c10 s u) (u 0)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 251 = (c17 s u) := (pick_yes (r251 E) (valid E) h).trans (t250 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 251 = (s 6) := (pick_no (r251 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 252 = (0:ℝ) := (pick_yes (r252 E) (valid E) h).trans (n56 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 252 = (1:ℝ) := (pick_no (r252 E) (valid E) h).trans (n20 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 7396234055665973306664292682300701575589899830525593789665320488687253284978688 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 2817237644789133813520567864934583573486923073568174428724991159953628594176 k = true → prog.defR s u k := closed_sound (C := 2817237644789133813520567864934583573486923073568174428724991159953628594176) (K := []) (N := [8, 18, 29, 33, 40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1))) (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.2.2.2.2.2.2.1))) (And.intro (ne_of (add_of (r29 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.2.2.1) (show (0:ℝ) < (p23 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ))))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l12 (eqs s u)) (t31 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) h.1.2.2.1.1) (show (0:ℝ) < (c1 s u) from (div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.2.2.1)) (le_trans (le_refl (0:ℝ)) h.1.1.2.2.1)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.1)) (show (0:ℝ) < (c0 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.2.2.2.2.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) h.1.2.2.2.2.2.2.2.1))))) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.2.2.1) (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.1)))))))) (And.intro (ne_of (add_of (r40 (eqs s u)) (l14 (eqs s u)) (t23 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.2.1.2.2.2.2.1) (show (0:ℝ) < (p23 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ))))))) trivial))))) trivial
theorem d185 (s u : ℕ → ℝ) : prog.defR s u 185 := (defR_ite (k := 165) (c := .gt) (a := 178) (b := 56) (x := 184) (y := 56) wf (by decide +kernel) (by decide +kernel) (dU s u 178 (by decide +kernel) (by decide +kernel)) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 48273609537275499038287931355234739284692852686745239552) (K := []) (N := [18, 29, 33, 40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.2.2)))) (And.intro (ne_of (add_of (r29 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (p23 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ))))))) (And.intro (ne_of (add_of (r33 (eqs s u)) (l12 (eqs s u)) (t31 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (c1 s u) from (div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2))) (le_trans (le_refl (0:ℝ)) ((g2 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.2.2))) (show (0:ℝ) < (c0 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g30 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.2.2)))))) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (mul_pos (by norm_num : (0:ℝ) < (1/2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.2.2))))))))) (And.intro (ne_of (add_of (r40 (eqs s u)) (l14 (eqs s u)) (t23 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.1.1.1.2.2)) (show (0:ℝ) < (p23 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b178 (eqs s u)))).1 t0).1.2.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ))))))) trivial)))) trivial 184 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d192 (s u : ℕ → ℝ) : prog.defR s u 192 := (defR_ite (k := 172) (c := .gt) (a := 185) (b := 56) (x := 191) (y := 56) wf (by decide +kernel) (by decide +kernel) (d185 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 6179022020771263876900855213470046628392333495551212388352) (K := []) (N := [18, 29]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).1.1.2.1.2.2)))) (And.intro (ne_of (add_of (r29 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (p23 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b185 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ))))))) trivial)) trivial 191 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d197 (s u : ℕ → ℝ) : prog.defR s u 197 := (defR_ite (k := 177) (c := .gt) (a := 192) (b := 56) (x := 196) (y := 56) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 188313052061600422915073682696229992487793119748050033573888) (K := []) (N := [18, 29]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l18 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/500:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.1.1.2.1.2.2)))) (And.intro (ne_of (add_of (r29 (eqs s u)) (l13 (eqs s u)) (t23 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.2.2)) (show (0:ℝ) < (p23 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g26 (eqs s u)).1 (((gt_zero (n56 (eqs s u)) rfl).trans (says_pos (b192 (eqs s u)))).1 t0).1.1.1.2.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ))))))) trivial)) trivial 196 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem d237 (s u : ℕ → ℝ) : prog.defR s u 237 := (defR_ite (k := 217) (c := .gt) (a := 236) (b := 56) (x := 197) (y := 56) wf (by decide +kernel) (by decide +kernel) (dU s u 236 (by decide +kernel) (by decide +kernel)) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t0 => (d197 s u)) (fun t0 => (dU s u 56 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 43 := dV h 43 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 218) (c := .gt) (a := 237) (b := 56) (x := 43) (y := 0) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 239 := dV h 239 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 220) (c := .gt) (a := 237) (b := 56) (x := 239) (y := 1) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 241 := dV h 241 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 222) (c := .gt) (a := 237) (b := 56) (x := 241) (y := 2) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 245 := dV h 245 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 226) (c := .gt) (a := 237) (b := 56) (x := 245) (y := 3) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 36 := dV h 36 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 227) (c := .gt) (a := 237) (b := 56) (x := 36) (y := 4) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 51 := dV h 51 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 228) (c := .gt) (a := 237) (b := 56) (x := 51) (y := 5) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 250 := dV h 250 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 231) (c := .gt) (a := 237) (b := 56) (x := 250) (y := 6) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 56 := dV h 56 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 232) (c := .gt) (a := 237) (b := 56) (x := 56) (y := 20) wf (by decide +kernel) (by decide +kernel) (d237 s u) (dU s u 56 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 20 (by decide +kernel) (by decide +kernel)))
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
