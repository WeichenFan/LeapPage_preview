import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract blade_slice_push_cutting, SHA-256 1b18f5ac01c7746e3c1790151237b75c9baf9a6764d4d48f93314d48d15ac20a. `s j` are the states, `u k` the inputs:
(s 0) z_cut
(s 1) s_slice
(s 2) W_cut
(s 3) through_cut
(s 4) F_vert
(s 5) F_slice
(s 6) P_cut
(s 7) invalid
(u 0) R_frac
(u 1) tau_adh
(u 2) c_coh
(u 3) w_cut
(u 4) H_mat
(u 5) dt
(u 6) v_push
(u 7) v_slice
-/

/-- v_sq -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 6) ^ 2) + ((u 7) ^ 2))
/-- v_mag -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (Real.sqrt (c0 s u))
/-- Fv_n -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 3) * (((((u 0) * ((u 6) ^ 2)) / (c0 s u)) + (((((2:ℝ) * (u 1)) * (s 0)) * (u 6)) / (c1 s u))) + ((u 2) * (u 6))))
/-- Fs_n -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 3) * ((((((u 0) * (u 6)) * (u 7)) / (c0 s u)) + (((((2:ℝ) * (u 1)) * (s 0)) * (u 7)) / (c1 s u))) + ((u 2) * (u 7))))
/-- Pc_n -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((c2 s u) * (u 6)) + ((c3 s u) * (u 7)))
/-- r_z -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (u 6)
/-- r_s -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (u 7)
/-- r_W -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.z_cut -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (c5 s u)))
/-- next.s_slice -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c6 s u)))
/-- next.W_cut -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 5) * (c7 s u)))
/-- next.F_vert -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.F_slice -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.P_cut -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.through_cut -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (sel (((u 4) - (1/2000:ℝ)) ≤ (c8 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (2/25:ℝ)) ∧ ((-1/2:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1/2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (80:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((20:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2000:ℝ)) ∧ ((0:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (80000:ℝ)) ∧ ((5:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (2000:ℝ)) ∧ ((1/200:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (3/20:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/200:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (2/25:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/20:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/4:ℝ)) ∧ ((-4/5:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (4/5:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ (((u 7) ^ 2) ≤ ((100:ℝ) * ((u 6) ^ 2))) ∧ ((((4:ℝ) * (u 5)) * (c5 s u)) ≤ (u 4)) ∧ (((u 5) * (c5 s u)) ≤ ((u 4) - (s 0))) ∧ (((-(u 5)) * (c6 s u)) ≤ ((s 1) - (-1/2:ℝ))) ∧ (((u 5) * (c6 s u)) ≤ ((1/2:ℝ) - (s 1))) ∧ (((u 5) * (c7 s u)) ≤ ((80:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c8 s u), (c9 s u), (c10 s u), (c14 s u), (c11 s u), (c12 s u), (c13 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 8, [
    .bin .mul 13 14,
    .bin .add 0 16,
    .bin .mul 13 15,
    .bin .mul 14 14,
    .bin .mul 8 19,
    .bin .mul 15 15,
    .bin .add 19 21,
    .una .rcp 22,
    .bin .mul 20 23,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 9 25,
    .bin .mul 0 26,
    .bin .mul 14 27,
    .una .sqrt 22,
    .una .rcp 29,
    .bin .mul 28 30,
    .bin .add 24 31,
    .bin .mul 10 14,
    .bin .add 32 33,
    .bin .mul 11 34,
    .bin .mul 14 35,
    .bin .mul 8 14,
    .bin .mul 15 37,
    .bin .mul 23 38,
    .bin .mul 15 27,
    .bin .mul 30 40,
    .bin .add 39 41,
    .bin .mul 10 15,
    .bin .add 42 43,
    .bin .mul 11 44,
    .bin .mul 15 45,
    .bin .add 36 46,
    .bin .mul 13 47,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 51 50 49 50,
    .bin .sub 49 52,
    .lit 0x3fb47ae147ae147b (2) 25,
    .bin .sub 0 54,
    .ite .gt 55 50 50 53,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfe0000000000000 (-1) 2,
    .bin .sub 58 1,
    .ite .gt 59 50 49 50,
    .bin .sub 49 60,
    .bin .sub 1 57,
    .ite .gt 62 50 50 61,
    .ite .gt 56 50 63 50,
    .una .neg 2,
    .ite .gt 65 50 49 50,
    .bin .sub 49 66,
    .lit 0x4054000000000000 (80) 1,
    .bin .sub 2 68,
    .ite .gt 69 50 50 67,
    .ite .gt 64 50 70 50,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 72 8,
    .ite .gt 73 50 49 50,
    .bin .sub 49 74,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 8 76,
    .ite .gt 77 50 50 75,
    .ite .gt 71 50 78 50,
    .una .neg 9,
    .ite .gt 80 50 49 50,
    .bin .sub 49 81,
    .lit 0x40f3880000000000 (80000) 1,
    .bin .sub 9 83,
    .ite .gt 84 50 50 82,
    .ite .gt 79 50 85 50,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 87 10,
    .ite .gt 88 50 49 50,
    .bin .sub 49 89,
    .bin .sub 10 76,
    .ite .gt 91 50 50 90,
    .ite .gt 86 50 92 50,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 94 11,
    .ite .gt 95 50 49 50,
    .bin .sub 49 96,
    .lit 0x3fc3333333333333 (3) 20,
    .bin .sub 11 98,
    .ite .gt 99 50 50 97,
    .ite .gt 93 50 100 50,
    .bin .sub 94 12,
    .ite .gt 102 50 49 50,
    .bin .sub 49 103,
    .bin .sub 12 54,
    .ite .gt 105 50 50 104,
    .ite .gt 101 50 106 50,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 108 13,
    .ite .gt 109 50 49 50,
    .bin .sub 49 110,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 13 112,
    .ite .gt 113 50 50 111,
    .ite .gt 107 50 114 50,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 116 14,
    .ite .gt 117 50 49 50,
    .bin .sub 49 118,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 14 120,
    .ite .gt 121 50 50 119,
    .ite .gt 115 50 122 50,
    .lit 0x3fe999999999999a (4) 5,
    .lit 0xbfe999999999999a (-4) 5,
    .bin .sub 125 15,
    .ite .gt 126 50 49 50,
    .bin .sub 49 127,
    .bin .sub 15 124,
    .ite .gt 129 50 50 128,
    .ite .gt 123 50 130 50,
    .una .neg 3,
    .ite .gt 132 50 49 50,
    .bin .sub 49 133,
    .bin .sub 3 49,
    .ite .gt 135 50 50 134,
    .ite .gt 131 50 136 50,
    .lit 0x4059000000000000 (100) 1,
    .bin .mul 19 138,
    .bin .sub 21 139,
    .ite .gt 140 50 50 137,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 13 142,
    .bin .mul 14 143,
    .bin .sub 144 12,
    .ite .gt 145 50 49 50,
    .bin .sub 49 146,
    .bin .sub 12 0,
    .bin .sub 16 148,
    .ite .gt 149 50 50 147,
    .ite .gt 141 50 150 50,
    .una .neg 13,
    .bin .mul 15 152,
    .bin .sub 1 58,
    .bin .sub 153 154,
    .ite .gt 155 50 49 50,
    .bin .sub 49 156,
    .bin .sub 57 1,
    .bin .sub 18 158,
    .ite .gt 159 50 50 157,
    .ite .gt 151 50 160 50,
    .bin .sub 68 2,
    .bin .sub 48 162,
    .ite .gt 163 50 49 50,
    .bin .sub 49 164,
    .ite .gt 161 50 165 50,
    .una .abs 0,
    .una .abs 1,
    .bin .add 167 168,
    .una .abs 2,
    .bin .add 169 170,
    .una .abs 3,
    .bin .add 171 172,
    .una .abs 7,
    .bin .add 173 174,
    .una .abs 8,
    .bin .add 175 176,
    .una .abs 9,
    .bin .add 177 178,
    .una .abs 10,
    .bin .add 179 180,
    .una .abs 11,
    .bin .add 181 182,
    .una .abs 12,
    .bin .add 183 184,
    .una .abs 13,
    .bin .add 185 186,
    .una .abs 14,
    .bin .add 187 188,
    .una .abs 15,
    .bin .add 189 190,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 192 191,
    .ite .gt 193 50 49 50,
    .una .neg 7,
    .ite .gt 195 50 50 194,
    .ite .gt 7 50 50 196,
    .ite .gt 197 50 166 50,
    .ite .gt 198 50 17 0,
    .bin .add 1 18,
    .ite .gt 198 50 200 1,
    .bin .add 2 48,
    .ite .gt 198 50 202 2,
    .lit 0x3f40624dd2f1a9fc (1) 2000,
    .bin .sub 12 204,
    .bin .sub 205 17,
    .ite .gt 206 50 3 49,
    .ite .gt 198 50 207 3,
    .ite .gt 198 50 35 4,
    .ite .gt 198 50 45 5,
    .ite .gt 198 50 47 6,
    .ite .gt 198 50 50 49,
    .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0xbfe999999999999a (-3602879701896397) 4503599627370496,
    .lit 0x3fe999999999999a (3602879701896397) 4503599627370496],
  [199, 201, 203, 208, 209, 210, 211, 212], [⟨.ge, 0, 50⟩, ⟨.le, 0, 213⟩, ⟨.ge, 1, 58⟩, ⟨.le, 1, 57⟩, ⟨.ge, 2, 50⟩, ⟨.le, 2, 68⟩, ⟨.ge, 3, 50⟩, ⟨.le, 3, 49⟩, ⟨.ge, 7, 50⟩, ⟨.le, 7, 50⟩, ⟨.ge, 8, 72⟩, ⟨.le, 8, 76⟩, ⟨.ge, 9, 50⟩, ⟨.le, 9, 83⟩, ⟨.ge, 10, 87⟩, ⟨.le, 10, 76⟩, ⟨.ge, 11, 214⟩, ⟨.le, 11, 215⟩, ⟨.ge, 12, 214⟩, ⟨.le, 12, 213⟩, ⟨.ge, 13, 216⟩, ⟨.le, 13, 217⟩, ⟨.ge, 14, 218⟩, ⟨.le, 14, 120⟩, ⟨.ge, 15, 219⟩, ⟨.le, 15, 220⟩]⟩

def B0 : List Node := [.bin .mul 13 14, .bin .add 0 16, .bin .mul 13 15, .bin .mul 14 14, .bin .mul 8 19, .bin .mul 15 15, .bin .add 19 21, .una .rcp 22, .bin .mul 20 23, .lit 0x4000000000000000 (2) 1, .bin .mul 9 25, .bin .mul 0 26, .bin .mul 14 27, .una .sqrt 22, .una .rcp 29, .bin .mul 28 30, .bin .add 24 31, .bin .mul 10 14, .bin .add 32 33, .bin .mul 11 34, .bin .mul 14 35, .bin .mul 8 14, .bin .mul 15 37, .bin .mul 23 38, .bin .mul 15 27]
def B1 : List Node := [.bin .mul 30 40, .bin .add 39 41, .bin .mul 10 15, .bin .add 42 43, .bin .mul 11 44, .bin .mul 15 45, .bin .add 36 46, .bin .mul 13 47, .lit 0x3ff0000000000000 (1) 1, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 51 50 49 50, .bin .sub 49 52, .lit 0x3fb47ae147ae147b (2) 25, .bin .sub 0 54, .ite .gt 55 50 50 53, .lit 0x3fe0000000000000 (1) 2, .lit 0xbfe0000000000000 (-1) 2, .bin .sub 58 1, .ite .gt 59 50 49 50, .bin .sub 49 60, .bin .sub 1 57, .ite .gt 62 50 50 61, .ite .gt 56 50 63 50, .una .neg 2]
def B2 : List Node := [.ite .gt 65 50 49 50, .bin .sub 49 66, .lit 0x4054000000000000 (80) 1, .bin .sub 2 68, .ite .gt 69 50 50 67, .ite .gt 64 50 70 50, .lit 0x4034000000000000 (20) 1, .bin .sub 72 8, .ite .gt 73 50 49 50, .bin .sub 49 74, .lit 0x409f400000000000 (2000) 1, .bin .sub 8 76, .ite .gt 77 50 50 75, .ite .gt 71 50 78 50, .una .neg 9, .ite .gt 80 50 49 50, .bin .sub 49 81, .lit 0x40f3880000000000 (80000) 1, .bin .sub 9 83, .ite .gt 84 50 50 82, .ite .gt 79 50 85 50, .lit 0x4014000000000000 (5) 1, .bin .sub 87 10, .ite .gt 88 50 49 50, .bin .sub 49 89]
def B3 : List Node := [.bin .sub 10 76, .ite .gt 91 50 50 90, .ite .gt 86 50 92 50, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 94 11, .ite .gt 95 50 49 50, .bin .sub 49 96, .lit 0x3fc3333333333333 (3) 20, .bin .sub 11 98, .ite .gt 99 50 50 97, .ite .gt 93 50 100 50, .bin .sub 94 12, .ite .gt 102 50 49 50, .bin .sub 49 103, .bin .sub 12 54, .ite .gt 105 50 50 104, .ite .gt 101 50 106 50, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 108 13, .ite .gt 109 50 49 50, .bin .sub 49 110, .lit 0x3fa999999999999a (1) 20, .bin .sub 13 112, .ite .gt 113 50 50 111, .ite .gt 107 50 114 50]
def B4 : List Node := [.lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 116 14, .ite .gt 117 50 49 50, .bin .sub 49 118, .lit 0x3fd0000000000000 (1) 4, .bin .sub 14 120, .ite .gt 121 50 50 119, .ite .gt 115 50 122 50, .lit 0x3fe999999999999a (4) 5, .lit 0xbfe999999999999a (-4) 5, .bin .sub 125 15, .ite .gt 126 50 49 50, .bin .sub 49 127, .bin .sub 15 124, .ite .gt 129 50 50 128, .ite .gt 123 50 130 50, .una .neg 3, .ite .gt 132 50 49 50, .bin .sub 49 133, .bin .sub 3 49, .ite .gt 135 50 50 134, .ite .gt 131 50 136 50, .lit 0x4059000000000000 (100) 1, .bin .mul 19 138, .bin .sub 21 139]
def B5 : List Node := [.ite .gt 140 50 50 137, .lit 0x4010000000000000 (4) 1, .bin .mul 13 142, .bin .mul 14 143, .bin .sub 144 12, .ite .gt 145 50 49 50, .bin .sub 49 146, .bin .sub 12 0, .bin .sub 16 148, .ite .gt 149 50 50 147, .ite .gt 141 50 150 50, .una .neg 13, .bin .mul 15 152, .bin .sub 1 58, .bin .sub 153 154, .ite .gt 155 50 49 50, .bin .sub 49 156, .bin .sub 57 1, .bin .sub 18 158, .ite .gt 159 50 50 157, .ite .gt 151 50 160 50, .bin .sub 68 2, .bin .sub 48 162, .ite .gt 163 50 49 50, .bin .sub 49 164]
def B6 : List Node := [.ite .gt 161 50 165 50, .una .abs 0, .una .abs 1, .bin .add 167 168, .una .abs 2, .bin .add 169 170, .una .abs 3, .bin .add 171 172, .una .abs 7, .bin .add 173 174, .una .abs 8, .bin .add 175 176, .una .abs 9, .bin .add 177 178, .una .abs 10, .bin .add 179 180, .una .abs 11, .bin .add 181 182, .una .abs 12, .bin .add 183 184, .una .abs 13, .bin .add 185 186, .una .abs 14, .bin .add 187 188, .una .abs 15]
def B7 : List Node := [.bin .add 189 190, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 192 191, .ite .gt 193 50 49 50, .una .neg 7, .ite .gt 195 50 50 194, .ite .gt 7 50 50 196, .ite .gt 197 50 166 50, .ite .gt 198 50 17 0, .bin .add 1 18, .ite .gt 198 50 200 1, .bin .add 2 48, .ite .gt 198 50 202 2, .lit 0x3f40624dd2f1a9fc (1) 2000, .bin .sub 12 204, .bin .sub 205 17, .ite .gt 206 50 3 49, .ite .gt 198 50 207 3, .ite .gt 198 50 35 4, .ite .gt 198 50 45 5, .ite .gt 198 50 47 6, .ite .gt 198 50 50 49, .lit 0x3fb47ae147ae147b (5764607523034235) 72057594037927936, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968]
def B8 : List Node := [.lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0xbfe999999999999a (-3602879701896397) 4503599627370496, .lit 0x3fe999999999999a (3602879701896397) 4503599627370496]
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
  input : ∀ k < 8, f (8 + k) = u k
  rows : Rows f T0 16
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 16 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 16 ∧ Rows f T1 41 := rows_append B0 T1 16 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 41 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 41 ∧ Rows f T2 66 := rows_append B1 T2 41 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 66 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 66 ∧ Rows f T3 91 := rows_append B2 T3 66 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 91 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 91 ∧ Rows f T4 116 := rows_append B3 T4 91 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 116 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 116 ∧ Rows f T5 141 := rows_append B4 T5 116 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 141 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 141 ∧ Rows f T6 166 := rows_append B5 T6 141 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 166 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 166 ∧ Rows f T7 191 := rows_append B6 T7 166 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 191 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 191 ∧ Rows f T8 216 := rows_append B7 T8 191 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 216 := (k7 E).2
theorem S0 (E : Eqs s u f) : f 16 = f 13 * f 14 ∧ f 17 = f 0 + f 16 ∧ f 18 = f 13 * f 15 ∧ f 19 = f 14 * f 14 ∧ f 20 = f 8 * f 19 ∧ f 21 = f 15 * f 15 ∧ f 22 = f 19 + f 21 ∧ f 23 = (f 22)⁻¹ ∧ f 24 = f 20 * f 23 ∧ f 25 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = f 9 * f 25 ∧ f 27 = f 0 * f 26 ∧ f 28 = f 14 * f 27 ∧ f 29 = √(f 22) ∧ f 30 = (f 29)⁻¹ ∧ f 31 = f 28 * f 30 ∧ f 32 = f 24 + f 31 ∧ f 33 = f 10 * f 14 ∧ f 34 = f 32 + f 33 ∧ f 35 = f 11 * f 34 ∧ f 36 = f 14 * f 35 ∧ f 37 = f 8 * f 14 ∧ f 38 = f 15 * f 37 ∧ f 39 = f 23 * f 38 ∧ f 40 = f 15 * f 27 ∧ True := (k0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 13 * f 14 := (S0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 0 + f 16 := (S0 E).2.1
theorem r18 (E : Eqs s u f) : f 18 = f 13 * f 15 := (S0 E).2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 14 * f 14 := (S0 E).2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 8 * f 19 := (S0 E).2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 15 * f 15 := (S0 E).2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 19 + f 21 := (S0 E).2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (f 22)⁻¹ := (S0 E).2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 20 * f 23 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 9 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 0 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 14 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = √(f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (f 29)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 28 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 24 + f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 10 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 32 + f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 11 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 14 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 8 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 15 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 23 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 15 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 41 = f 30 * f 40 ∧ f 42 = f 39 + f 41 ∧ f 43 = f 10 * f 15 ∧ f 44 = f 42 + f 43 ∧ f 45 = f 11 * f 44 ∧ f 46 = f 15 * f 45 ∧ f 47 = f 36 + f 46 ∧ f 48 = f 13 * f 47 ∧ f 49 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = -f 0 ∧ f 52 = sel (f 50 < f 51) (f 49) (f 50) ∧ f 53 = f 49 - f 52 ∧ f 54 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 55 = f 0 - f 54 ∧ f 56 = sel (f 50 < f 55) (f 50) (f 53) ∧ f 57 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 58 = (((-1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 59 = f 58 - f 1 ∧ f 60 = sel (f 50 < f 59) (f 49) (f 50) ∧ f 61 = f 49 - f 60 ∧ f 62 = f 1 - f 57 ∧ f 63 = sel (f 50 < f 62) (f 50) (f 61) ∧ f 64 = sel (f 50 < f 56) (f 63) (f 50) ∧ f 65 = -f 2 ∧ True := (k1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 30 * f 40 := (S1 E).1
theorem r42 (E : Eqs s u f) : f 42 = f 39 + f 41 := (S1 E).2.1
theorem r43 (E : Eqs s u f) : f 43 = f 10 * f 15 := (S1 E).2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 42 + f 43 := (S1 E).2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 11 * f 44 := (S1 E).2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 15 * f 45 := (S1 E).2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 36 + f 46 := (S1 E).2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 13 * f 47 := (S1 E).2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = -f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 50 < f 51) (f 49) (f 50) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 49 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((2) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 0 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 50 < f 55) (f 50) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((-1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 58 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 50 < f 59) (f 49) (f 50) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 49 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 1 - f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 50 < f 62) (f 50) (f 61) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 50 < f 56) (f 63) (f 50) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 66 = sel (f 50 < f 65) (f 49) (f 50) ∧ f 67 = f 49 - f 66 ∧ f 68 = (((80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 69 = f 2 - f 68 ∧ f 70 = sel (f 50 < f 69) (f 50) (f 67) ∧ f 71 = sel (f 50 < f 64) (f 70) (f 50) ∧ f 72 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 73 = f 72 - f 8 ∧ f 74 = sel (f 50 < f 73) (f 49) (f 50) ∧ f 75 = f 49 - f 74 ∧ f 76 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = f 8 - f 76 ∧ f 78 = sel (f 50 < f 77) (f 50) (f 75) ∧ f 79 = sel (f 50 < f 71) (f 78) (f 50) ∧ f 80 = -f 9 ∧ f 81 = sel (f 50 < f 80) (f 49) (f 50) ∧ f 82 = f 49 - f 81 ∧ f 83 = (((80000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = f 9 - f 83 ∧ f 85 = sel (f 50 < f 84) (f 50) (f 82) ∧ f 86 = sel (f 50 < f 79) (f 85) (f 50) ∧ f 87 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 88 = f 87 - f 10 ∧ f 89 = sel (f 50 < f 88) (f 49) (f 50) ∧ f 90 = f 49 - f 89 ∧ True := (k2 E).1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 50 < f 65) (f 49) (f 50) := (S2 E).1
theorem r67 (E : Eqs s u f) : f 67 = f 49 - f 66 := (S2 E).2.1
theorem r68 (E : Eqs s u f) : f 68 = (((80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 2 - f 68 := (S2 E).2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 50 < f 69) (f 50) (f 67) := (S2 E).2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 50 < f 64) (f 70) (f 50) := (S2 E).2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 72 - f 8 := (S2 E).2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 50 < f 73) (f 49) (f 50) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 49 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 8 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 50 < f 77) (f 50) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 50 < f 71) (f 78) (f 50) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = -f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 50 < f 80) (f 49) (f 50) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 49 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((80000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 9 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 50 < f 84) (f 50) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 50 < f 79) (f 85) (f 50) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 50 < f 88) (f 49) (f 50) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 49 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 91 = f 10 - f 76 ∧ f 92 = sel (f 50 < f 91) (f 50) (f 90) ∧ f 93 = sel (f 50 < f 86) (f 92) (f 50) ∧ f 94 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 95 = f 94 - f 11 ∧ f 96 = sel (f 50 < f 95) (f 49) (f 50) ∧ f 97 = f 49 - f 96 ∧ f 98 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 99 = f 11 - f 98 ∧ f 100 = sel (f 50 < f 99) (f 50) (f 97) ∧ f 101 = sel (f 50 < f 93) (f 100) (f 50) ∧ f 102 = f 94 - f 12 ∧ f 103 = sel (f 50 < f 102) (f 49) (f 50) ∧ f 104 = f 49 - f 103 ∧ f 105 = f 12 - f 54 ∧ f 106 = sel (f 50 < f 105) (f 50) (f 104) ∧ f 107 = sel (f 50 < f 101) (f 106) (f 50) ∧ f 108 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 109 = f 108 - f 13 ∧ f 110 = sel (f 50 < f 109) (f 49) (f 50) ∧ f 111 = f 49 - f 110 ∧ f 112 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 113 = f 13 - f 112 ∧ f 114 = sel (f 50 < f 113) (f 50) (f 111) ∧ f 115 = sel (f 50 < f 107) (f 114) (f 50) ∧ True := (k3 E).1
theorem r91 (E : Eqs s u f) : f 91 = f 10 - f 76 := (S3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 50 < f 91) (f 50) (f 90) := (S3 E).2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 50 < f 86) (f 92) (f 50) := (S3 E).2.2.1
theorem r94 (E : Eqs s u f) : f 94 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 94 - f 11 := (S3 E).2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 50 < f 95) (f 49) (f 50) := (S3 E).2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 49 - f 96 := (S3 E).2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 11 - f 98 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 50 < f 99) (f 50) (f 97) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 50 < f 93) (f 100) (f 50) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 94 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 50 < f 102) (f 49) (f 50) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 49 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 12 - f 54 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 50 < f 105) (f 50) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 50 < f 101) (f 106) (f 50) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 108 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 50 < f 109) (f 49) (f 50) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 49 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 13 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 50 < f 113) (f 50) (f 111) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 50 < f 107) (f 114) (f 50) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 116 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 117 = f 116 - f 14 ∧ f 118 = sel (f 50 < f 117) (f 49) (f 50) ∧ f 119 = f 49 - f 118 ∧ f 120 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 121 = f 14 - f 120 ∧ f 122 = sel (f 50 < f 121) (f 50) (f 119) ∧ f 123 = sel (f 50 < f 115) (f 122) (f 50) ∧ f 124 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 125 = (((-4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 126 = f 125 - f 15 ∧ f 127 = sel (f 50 < f 126) (f 49) (f 50) ∧ f 128 = f 49 - f 127 ∧ f 129 = f 15 - f 124 ∧ f 130 = sel (f 50 < f 129) (f 50) (f 128) ∧ f 131 = sel (f 50 < f 123) (f 130) (f 50) ∧ f 132 = -f 3 ∧ f 133 = sel (f 50 < f 132) (f 49) (f 50) ∧ f 134 = f 49 - f 133 ∧ f 135 = f 3 - f 49 ∧ f 136 = sel (f 50 < f 135) (f 50) (f 134) ∧ f 137 = sel (f 50 < f 131) (f 136) (f 50) ∧ f 138 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 139 = f 19 * f 138 ∧ f 140 = f 21 - f 139 ∧ True := (k4 E).1
theorem r116 (E : Eqs s u f) : f 116 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S4 E).1
theorem r117 (E : Eqs s u f) : f 117 = f 116 - f 14 := (S4 E).2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 50 < f 117) (f 49) (f 50) := (S4 E).2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 49 - f 118 := (S4 E).2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 14 - f 120 := (S4 E).2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 50 < f 121) (f 50) (f 119) := (S4 E).2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 50 < f 115) (f 122) (f 50) := (S4 E).2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((-4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 125 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 50 < f 126) (f 49) (f 50) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 49 - f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 15 - f 124 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 50 < f 129) (f 50) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 50 < f 123) (f 130) (f 50) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = -f 3 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 50 < f 132) (f 49) (f 50) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 49 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 3 - f 49 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 50 < f 135) (f 50) (f 134) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 50 < f 131) (f 136) (f 50) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 19 * f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 21 - f 139 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 141 = sel (f 50 < f 140) (f 50) (f 137) ∧ f 142 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 143 = f 13 * f 142 ∧ f 144 = f 14 * f 143 ∧ f 145 = f 144 - f 12 ∧ f 146 = sel (f 50 < f 145) (f 49) (f 50) ∧ f 147 = f 49 - f 146 ∧ f 148 = f 12 - f 0 ∧ f 149 = f 16 - f 148 ∧ f 150 = sel (f 50 < f 149) (f 50) (f 147) ∧ f 151 = sel (f 50 < f 141) (f 150) (f 50) ∧ f 152 = -f 13 ∧ f 153 = f 15 * f 152 ∧ f 154 = f 1 - f 58 ∧ f 155 = f 153 - f 154 ∧ f 156 = sel (f 50 < f 155) (f 49) (f 50) ∧ f 157 = f 49 - f 156 ∧ f 158 = f 57 - f 1 ∧ f 159 = f 18 - f 158 ∧ f 160 = sel (f 50 < f 159) (f 50) (f 157) ∧ f 161 = sel (f 50 < f 151) (f 160) (f 50) ∧ f 162 = f 68 - f 2 ∧ f 163 = f 48 - f 162 ∧ f 164 = sel (f 50 < f 163) (f 49) (f 50) ∧ f 165 = f 49 - f 164 ∧ True := (k5 E).1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 50 < f 140) (f 50) (f 137) := (S5 E).1
theorem r142 (E : Eqs s u f) : f 142 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.1
theorem r143 (E : Eqs s u f) : f 143 = f 13 * f 142 := (S5 E).2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 14 * f 143 := (S5 E).2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 144 - f 12 := (S5 E).2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 50 < f 145) (f 49) (f 50) := (S5 E).2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 49 - f 146 := (S5 E).2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 12 - f 0 := (S5 E).2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 16 - f 148 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 50 < f 149) (f 50) (f 147) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 50 < f 141) (f 150) (f 50) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = -f 13 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 15 * f 152 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 1 - f 58 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 153 - f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 50 < f 155) (f 49) (f 50) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 49 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 57 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 18 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 50 < f 159) (f 50) (f 157) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 50 < f 151) (f 160) (f 50) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 68 - f 2 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 48 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 50 < f 163) (f 49) (f 50) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 49 - f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 166 = sel (f 50 < f 161) (f 165) (f 50) ∧ f 167 = |f 0| ∧ f 168 = |f 1| ∧ f 169 = f 167 + f 168 ∧ f 170 = |f 2| ∧ f 171 = f 169 + f 170 ∧ f 172 = |f 3| ∧ f 173 = f 171 + f 172 ∧ f 174 = |f 7| ∧ f 175 = f 173 + f 174 ∧ f 176 = |f 8| ∧ f 177 = f 175 + f 176 ∧ f 178 = |f 9| ∧ f 179 = f 177 + f 178 ∧ f 180 = |f 10| ∧ f 181 = f 179 + f 180 ∧ f 182 = |f 11| ∧ f 183 = f 181 + f 182 ∧ f 184 = |f 12| ∧ f 185 = f 183 + f 184 ∧ f 186 = |f 13| ∧ f 187 = f 185 + f 186 ∧ f 188 = |f 14| ∧ f 189 = f 187 + f 188 ∧ f 190 = |f 15| ∧ True := (k6 E).1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 50 < f 161) (f 165) (f 50) := (S6 E).1
theorem r167 (E : Eqs s u f) : f 167 = |f 0| := (S6 E).2.1
theorem r168 (E : Eqs s u f) : f 168 = |f 1| := (S6 E).2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 167 + f 168 := (S6 E).2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 2| := (S6 E).2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 169 + f 170 := (S6 E).2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = |f 3| := (S6 E).2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 171 + f 172 := (S6 E).2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 173 + f 174 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 175 + f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 177 + f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 179 + f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 181 + f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 183 + f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 185 + f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 187 + f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = |f 15| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 191 = f 189 + f 190 ∧ f 192 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 193 = f 192 - f 191 ∧ f 194 = sel (f 50 < f 193) (f 49) (f 50) ∧ f 195 = -f 7 ∧ f 196 = sel (f 50 < f 195) (f 50) (f 194) ∧ f 197 = sel (f 50 < f 7) (f 50) (f 196) ∧ f 198 = sel (f 50 < f 197) (f 166) (f 50) ∧ f 199 = sel (f 50 < f 198) (f 17) (f 0) ∧ f 200 = f 1 + f 18 ∧ f 201 = sel (f 50 < f 198) (f 200) (f 1) ∧ f 202 = f 2 + f 48 ∧ f 203 = sel (f 50 < f 198) (f 202) (f 2) ∧ f 204 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) ∧ f 205 = f 12 - f 204 ∧ f 206 = f 205 - f 17 ∧ f 207 = sel (f 50 < f 206) (f 3) (f 49) ∧ f 208 = sel (f 50 < f 198) (f 207) (f 3) ∧ f 209 = sel (f 50 < f 198) (f 35) (f 4) ∧ f 210 = sel (f 50 < f 198) (f 45) (f 5) ∧ f 211 = sel (f 50 < f 198) (f 47) (f 6) ∧ f 212 = sel (f 50 < f 198) (f 50) (f 49) ∧ f 213 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 214 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 215 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ True := (k7 E).1
theorem r191 (E : Eqs s u f) : f 191 = f 189 + f 190 := (S7 E).1
theorem r192 (E : Eqs s u f) : f 192 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.1
theorem r193 (E : Eqs s u f) : f 193 = f 192 - f 191 := (S7 E).2.2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 50 < f 193) (f 49) (f 50) := (S7 E).2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = -f 7 := (S7 E).2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = sel (f 50 < f 195) (f 50) (f 194) := (S7 E).2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 50 < f 7) (f 50) (f 196) := (S7 E).2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 50 < f 197) (f 166) (f 50) := (S7 E).2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 50 < f 198) (f 17) (f 0) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 1 + f 18 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 50 < f 198) (f 200) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 2 + f 48 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 50 < f 198) (f 202) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = (((1) : ℤ) : ℝ) / ((2000 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 12 - f 204 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 205 - f 17 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 50 < f 206) (f 3) (f 49) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 50 < f 198) (f 207) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 50 < f 198) (f 35) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = sel (f 50 < f 198) (f 45) (f 5) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 50 < f 198) (f 47) (f 6) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = sel (f 50 < f 198) (f 50) (f 49) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = (((5764607523034235) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 216 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 217 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 218 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 219 = (((-3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 220 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ True := a8 E
theorem r216 (E : Eqs s u f) : f 216 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S8 E).1
theorem r217 (E : Eqs s u f) : f 217 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.1
theorem r218 (E : Eqs s u f) : f 218 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).2.2.1
theorem r219 (E : Eqs s u f) : f 219 = (((-3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S8 E).2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S8 E).2.2.2.2.1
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
theorem n25 (E : Eqs s u f) : f 25 = (2:ℝ) := lit_of (r25 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (1:ℝ) := lit_of (r49 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (0:ℝ) := lit_of (r50 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (2/25:ℝ) := lit_of (r54 E) (by norm_num)
theorem n57 (E : Eqs s u f) : f 57 = (1/2:ℝ) := lit_of (r57 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (-1/2:ℝ) := lit_of (r58 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (80:ℝ) := lit_of (r68 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (20:ℝ) := lit_of (r72 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (2000:ℝ) := lit_of (r76 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (80000:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (5:ℝ) := lit_of (r87 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (1/200:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (3/20:ℝ) := lit_of (r98 E) (by norm_num)
theorem n108 (E : Eqs s u f) : f 108 = (1/10000:ℝ) := lit_of (r108 E) (by norm_num)
theorem n112 (E : Eqs s u f) : f 112 = (1/20:ℝ) := lit_of (r112 E) (by norm_num)
theorem n116 (E : Eqs s u f) : f 116 = (1/1000:ℝ) := lit_of (r116 E) (by norm_num)
theorem n120 (E : Eqs s u f) : f 120 = (1/4:ℝ) := lit_of (r120 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (4/5:ℝ) := lit_of (r124 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (-4/5:ℝ) := lit_of (r125 E) (by norm_num)
theorem n138 (E : Eqs s u f) : f 138 = (100:ℝ) := lit_of (r138 E) (by norm_num)
theorem n142 (E : Eqs s u f) : f 142 = (4:ℝ) := lit_of (r142 E) (by norm_num)
theorem n192 (E : Eqs s u f) : f 192 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r192 E) (by norm_num)
theorem n204 (E : Eqs s u f) : f 204 = (1/2000:ℝ) := lit_of (r204 E) (by norm_num)
theorem n213 (E : Eqs s u f) : f 213 = (5764607523034235/72057594037927936:ℝ) := lit_of (r213 E) (by norm_num)
theorem n214 (E : Eqs s u f) : f 214 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r214 E) (by norm_num)
theorem n215 (E : Eqs s u f) : f 215 = (5404319552844595/36028797018963968:ℝ) := lit_of (r215 E) (by norm_num)
theorem n216 (E : Eqs s u f) : f 216 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r216 E) (by norm_num)
theorem n217 (E : Eqs s u f) : f 217 = (3602879701896397/72057594037927936:ℝ) := lit_of (r217 E) (by norm_num)
theorem n218 (E : Eqs s u f) : f 218 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r218 E) (by norm_num)
theorem n219 (E : Eqs s u f) : f 219 = (-3602879701896397/4503599627370496:ℝ) := lit_of (r219 E) (by norm_num)
theorem n220 (E : Eqs s u f) : f 220 = (3602879701896397/4503599627370496:ℝ) := lit_of (r220 E) (by norm_num)
def P52 (f : ℕ → ℝ) : Prop := (f 50 < f 51)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n49 E) (n50 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n49 E) (b52 E)
def P56 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 55) ∧ P53 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and_not (r56 E) Iff.rfl (n50 E) (b53 E)
def P60 (f : ℕ → ℝ) : Prop := (f 50 < f 59)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n49 E) (n50 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n49 E) (b60 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 62) ∧ P61 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n50 E) (b61 E)
def P64 (f : ℕ → ℝ) : Prop := P56 f ∧ P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and (r64 E) ((gt_zero (n50 E) rfl).trans (says_pos (b56 E))) (b63 E) (n50 E)
def P66 (f : ℕ → ℝ) : Prop := (f 50 < f 65)
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_if (r66 E) (n49 E) (n50 E) Iff.rfl
def P67 (f : ℕ → ℝ) : Prop := ¬P66 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_not (r67 E) (n49 E) (b66 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 69) ∧ P67 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n50 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := P64 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n50 E) rfl).trans (says_pos (b64 E))) (b70 E) (n50 E)
def P74 (f : ℕ → ℝ) : Prop := (f 50 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n49 E) (n50 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n49 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n50 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := P71 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n50 E) rfl).trans (says_pos (b71 E))) (b78 E) (n50 E)
def P81 (f : ℕ → ℝ) : Prop := (f 50 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n49 E) (n50 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n49 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n50 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := P79 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n50 E) rfl).trans (says_pos (b79 E))) (b85 E) (n50 E)
def P89 (f : ℕ → ℝ) : Prop := (f 50 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n49 E) (n50 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n49 E) (b89 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 91) ∧ P90 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n50 E) (b90 E)
def P93 (f : ℕ → ℝ) : Prop := P86 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n50 E) rfl).trans (says_pos (b86 E))) (b92 E) (n50 E)
def P96 (f : ℕ → ℝ) : Prop := (f 50 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n49 E) (n50 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n49 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 99) ∧ P97 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n50 E) (b97 E)
def P101 (f : ℕ → ℝ) : Prop := P93 f ∧ P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_and (r101 E) ((gt_zero (n50 E) rfl).trans (says_pos (b93 E))) (b100 E) (n50 E)
def P103 (f : ℕ → ℝ) : Prop := (f 50 < f 102)
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_if (r103 E) (n49 E) (n50 E) Iff.rfl
def P104 (f : ℕ → ℝ) : Prop := ¬P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_not (r104 E) (n49 E) (b103 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 105) ∧ P104 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n50 E) (b104 E)
def P107 (f : ℕ → ℝ) : Prop := P101 f ∧ P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and (r107 E) ((gt_zero (n50 E) rfl).trans (says_pos (b101 E))) (b106 E) (n50 E)
def P110 (f : ℕ → ℝ) : Prop := (f 50 < f 109)
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_if (r110 E) (n49 E) (n50 E) Iff.rfl
def P111 (f : ℕ → ℝ) : Prop := ¬P110 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_not (r111 E) (n49 E) (b110 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 113) ∧ P111 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n50 E) (b111 E)
def P115 (f : ℕ → ℝ) : Prop := P107 f ∧ P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n50 E) rfl).trans (says_pos (b107 E))) (b114 E) (n50 E)
def P118 (f : ℕ → ℝ) : Prop := (f 50 < f 117)
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_if (r118 E) (n49 E) (n50 E) Iff.rfl
def P119 (f : ℕ → ℝ) : Prop := ¬P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_not (r119 E) (n49 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 121) ∧ P119 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and_not (r122 E) Iff.rfl (n50 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := P115 f ∧ P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and (r123 E) ((gt_zero (n50 E) rfl).trans (says_pos (b115 E))) (b122 E) (n50 E)
def P127 (f : ℕ → ℝ) : Prop := (f 50 < f 126)
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_if (r127 E) (n49 E) (n50 E) Iff.rfl
def P128 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_not (r128 E) (n49 E) (b127 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 129) ∧ P128 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n50 E) (b128 E)
def P131 (f : ℕ → ℝ) : Prop := P123 f ∧ P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and (r131 E) ((gt_zero (n50 E) rfl).trans (says_pos (b123 E))) (b130 E) (n50 E)
def P133 (f : ℕ → ℝ) : Prop := (f 50 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n49 E) (n50 E) Iff.rfl
def P134 (f : ℕ → ℝ) : Prop := ¬P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_not (r134 E) (n49 E) (b133 E)
def P136 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 135) ∧ P134 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and_not (r136 E) Iff.rfl (n50 E) (b134 E)
def P137 (f : ℕ → ℝ) : Prop := P131 f ∧ P136 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and (r137 E) ((gt_zero (n50 E) rfl).trans (says_pos (b131 E))) (b136 E) (n50 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 140) ∧ P137 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n50 E) (b137 E)
def P146 (f : ℕ → ℝ) : Prop := (f 50 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n49 E) (n50 E) Iff.rfl
def P147 (f : ℕ → ℝ) : Prop := ¬P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_not (r147 E) (n49 E) (b146 E)
def P150 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 149) ∧ P147 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and_not (r150 E) Iff.rfl (n50 E) (b147 E)
def P151 (f : ℕ → ℝ) : Prop := P141 f ∧ P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_and (r151 E) ((gt_zero (n50 E) rfl).trans (says_pos (b141 E))) (b150 E) (n50 E)
def P156 (f : ℕ → ℝ) : Prop := (f 50 < f 155)
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_if (r156 E) (n49 E) (n50 E) Iff.rfl
def P157 (f : ℕ → ℝ) : Prop := ¬P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_not (r157 E) (n49 E) (b156 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 159) ∧ P157 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n50 E) (b157 E)
def P161 (f : ℕ → ℝ) : Prop := P151 f ∧ P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n50 E) rfl).trans (says_pos (b151 E))) (b160 E) (n50 E)
def P164 (f : ℕ → ℝ) : Prop := (f 50 < f 163)
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_if (r164 E) (n49 E) (n50 E) Iff.rfl
def P165 (f : ℕ → ℝ) : Prop := ¬P164 f
theorem b165 (E : Eqs s u f) : Says (f 165) (P165 f) := says_not (r165 E) (n49 E) (b164 E)
def P166 (f : ℕ → ℝ) : Prop := P161 f ∧ P165 f
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_and (r166 E) ((gt_zero (n50 E) rfl).trans (says_pos (b161 E))) (b165 E) (n50 E)
def P194 (f : ℕ → ℝ) : Prop := (f 50 < f 193)
theorem b194 (E : Eqs s u f) : Says (f 194) (P194 f) := says_if (r194 E) (n49 E) (n50 E) Iff.rfl
def P196 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 195) ∧ P194 f
theorem b196 (E : Eqs s u f) : Says (f 196) (P196 f) := says_and_not (r196 E) Iff.rfl (n50 E) (b194 E)
def P197 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 7) ∧ P196 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_and_not (r197 E) Iff.rfl (n50 E) (b196 E)
def P198 (f : ℕ → ℝ) : Prop := P197 f ∧ P166 f
theorem b198 (E : Eqs s u f) : Says (f 198) (P198 f) := says_and (r198 E) ((gt_zero (n50 E) rfl).trans (says_pos (b197 E))) (b166 E) (n50 E)
def P212 (f : ℕ → ℝ) : Prop := ¬P198 f
theorem b212 (E : Eqs s u f) : Says (f 212) (P212 f) := says_unless (r212 E) (n50 E) (n49 E) ((gt_zero (n50 E) rfl).trans (says_pos (b198 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 50 < f 51) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r51 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 50 < f 55) ↔ ((s 0) ≤ (2/25:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r55 E) (l0 E) (n54 E))))
theorem g2 (E : Eqs s u f) : ¬(f 50 < f 59) ↔ ((-1/2:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r59 E) (n58 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 50 < f 62) ↔ ((s 1) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r62 E) (l1 E) (n57 E))))
theorem g4 (E : Eqs s u f) : ¬(f 50 < f 65) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r65 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 50 < f 69) ↔ ((s 2) ≤ (80:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r69 E) (l2 E) (n68 E))))
theorem g6 (E : Eqs s u f) : ¬(f 50 < f 132) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r132 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 50 < f 135) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r135 E) (l3 E) (n49 E))))
theorem g8 (E : Eqs s u f) : ¬(f 50 < f 73) ↔ ((20:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r73 E) (n72 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 50 < f 77) ↔ ((u 0) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r77 E) (l8 E) (n76 E))))
theorem g10 (E : Eqs s u f) : ¬(f 50 < f 80) ↔ ((0:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r80 E) (l9 E)).trans (e0 (u 1)))))
theorem g11 (E : Eqs s u f) : ¬(f 50 < f 84) ↔ ((u 1) ≤ (80000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r84 E) (l9 E) (n83 E))))
theorem g12 (E : Eqs s u f) : ¬(f 50 < f 88) ↔ ((5:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 50 < f 91) ↔ ((u 2) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r91 E) (l10 E) (n76 E))))
theorem g14 (E : Eqs s u f) : ¬(f 50 < f 95) ↔ ((1/200:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r95 E) (n94 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 50 < f 99) ↔ ((u 3) ≤ (3/20:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r99 E) (l11 E) (n98 E))))
theorem g16 (E : Eqs s u f) : ¬(f 50 < f 102) ↔ ((1/200:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r102 E) (n94 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 50 < f 105) ↔ ((u 4) ≤ (2/25:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r105 E) (l12 E) (n54 E))))
theorem g18 (E : Eqs s u f) : ¬(f 50 < f 109) ↔ ((1/10000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r109 E) (n108 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 50 < f 113) ↔ ((u 5) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r113 E) (l13 E) (n112 E))))
theorem g20 (E : Eqs s u f) : ¬(f 50 < f 117) ↔ ((1/1000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r117 E) (n116 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 50 < f 121) ↔ ((u 6) ≤ (1/4:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r121 E) (l14 E) (n120 E))))
theorem g22 (E : Eqs s u f) : ¬(f 50 < f 126) ↔ ((-4/5:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r126 E) (n125 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 50 < f 129) ↔ ((u 7) ≤ (4/5:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r129 E) (l15 E) (n124 E))))
theorem g24 (E : Eqs s u f) : ¬(f 50 < f 195) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r195 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 50 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((u 7) * (u 7))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (l15 E) (l15 E))
noncomputable def p19 (s u : ℕ → ℝ) : ℝ := ((u 6) * (u 6))
theorem t19 (E : Eqs s u f) : f 19 = (p19 s u) := (mul_of (r19 E) (l14 E) (l14 E))
theorem e2 (x0 x1 : ℝ) : ((x0 * x0) - ((x1 * x1) * (100:ℝ))) = ((x0 ^ 2) - ((100:ℝ) * (x1 ^ 2))) := by field_identity
theorem g26 (E : Eqs s u f) : ¬(f 50 < f 140) ↔ (((u 7) ^ 2) ≤ ((100:ℝ) * ((u 6) ^ 2))) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((sub_of (r140 E) (t21 E) (mul_of (r139 E) (t19 E) (n138 E))).trans (e2 (u 7) (u 6)))))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * (x1 * (4:ℝ))) - x2) = ((((4:ℝ) * x1) * x0) - x2) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 50 < f 145) ↔ ((((4:ℝ) * (u 5)) * (c5 s u)) ≤ (u 4)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((sub_of (r145 E) (mul_of (r144 E) (l14 E) (mul_of (r143 E) (l13 E) (n142 E))) (l12 E)).trans (e3 (u 6) (u 5) (u 4)))))
noncomputable def p16 (s u : ℕ → ℝ) : ℝ := ((u 5) * (u 6))
theorem t16 (E : Eqs s u f) : f 16 = (p16 s u) := (mul_of (r16 E) (l13 E) (l14 E))
theorem g28 (E : Eqs s u f) : ¬(f 50 < f 149) ↔ (((u 5) * (c5 s u)) ≤ ((u 4) - (s 0))) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r149 E) (t16 E) (sub_of (r148 E) (l12 E) (l0 E)))))
theorem e4 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - (x2 - (-1/2:ℝ))) = (((-x1) * x0) - (x2 - (-1/2:ℝ))) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 50 < f 155) ↔ (((-(u 5)) * (c6 s u)) ≤ ((s 1) - (-1/2:ℝ))) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((sub_of (r155 E) (mul_of (r153 E) (l15 E) (neg_of (r152 E) (l13 E))) (sub_of (r154 E) (l1 E) (n58 E))).trans (e4 (u 7) (u 5) (s 1)))))
noncomputable def p18 (s u : ℕ → ℝ) : ℝ := ((u 5) * (u 7))
theorem t18 (E : Eqs s u f) : f 18 = (p18 s u) := (mul_of (r18 E) (l13 E) (l15 E))
theorem g30 (E : Eqs s u f) : ¬(f 50 < f 159) ↔ (((u 5) * (c6 s u)) ≤ ((1/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r159 E) (t18 E) (sub_of (r158 E) (n57 E) (l1 E)))))
theorem e5 (x0 x1 : ℝ) : ((x0 * x0) + (x1 * x1)) = ((x0 ^ 2) + (x1 ^ 2)) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c0 s u) := ((add_of (r22 E) (t19 E) (t21 E)).trans (e5 (u 6) (u 7)))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((c0 s u)⁻¹)
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (rcp_of (r23 E) (t22 E))
noncomputable def p27 (s u : ℕ → ℝ) : ℝ := ((s 0) * ((u 1) * (2:ℝ)))
theorem t27 (E : Eqs s u f) : f 27 = (p27 s u) := (mul_of (r27 E) (l0 E) (mul_of (r26 E) (l9 E) (n25 E)))
theorem t29 (E : Eqs s u f) : f 29 = (c1 s u) := (sqrt_of (r29 E) (t22 E))
noncomputable def p30 (s u : ℕ → ℝ) : ℝ := ((c1 s u)⁻¹)
theorem t30 (E : Eqs s u f) : f 30 = (p30 s u) := (rcp_of (r30 E) (t29 E))
theorem e6 (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : (x0 * ((((x1 * (x2 * x2)) * (x3⁻¹)) + ((x2 * (x4 * (x5 * (2:ℝ)))) * (x6⁻¹))) + (x7 * x2))) = (x0 * ((((x1 * (x2 ^ 2)) / x3) + (((((2:ℝ) * x5) * x4) * x2) / x6)) + (x7 * x2))) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c2 s u) := ((mul_of (r35 E) (l11 E) (add_of (r34 E) (add_of (r32 E) (mul_of (r24 E) (mul_of (r20 E) (l8 E) (t19 E)) (t23 E)) (mul_of (r31 E) (mul_of (r28 E) (l14 E) (t27 E)) (t30 E))) (mul_of (r33 E) (l10 E) (l14 E)))).trans (e6 (u 3) (u 0) (u 6) (c0 s u) (s 0) (u 1) (c1 s u) (u 2)))
theorem e7 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : (x0 * ((((x1⁻¹) * (x2 * (x3 * x4))) + ((x5⁻¹) * (x2 * (x6 * (x7 * (2:ℝ)))))) + (x8 * x2))) = (x0 * (((((x3 * x4) * x2) / x1) + (((((2:ℝ) * x7) * x6) * x2) / x5)) + (x8 * x2))) := by field_identity
theorem t45 (E : Eqs s u f) : f 45 = (c3 s u) := ((mul_of (r45 E) (l11 E) (add_of (r44 E) (add_of (r42 E) (mul_of (r39 E) (t23 E) (mul_of (r38 E) (l15 E) (mul_of (r37 E) (l8 E) (l14 E)))) (mul_of (r41 E) (t30 E) (mul_of (r40 E) (l15 E) (t27 E)))) (mul_of (r43 E) (l10 E) (l15 E)))).trans (e7 (u 3) (c0 s u) (u 7) (u 0) (u 6) (c1 s u) (s 0) (u 1) (u 2)))
theorem e8 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x3 * x2)) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c4 s u) := ((add_of (r47 E) (mul_of (r36 E) (l14 E) (t35 E)) (mul_of (r46 E) (l15 E) (t45 E))).trans (e8 (u 6) (c2 s u) (u 7) (c3 s u)))
noncomputable def p48 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c4 s u))
theorem t48 (E : Eqs s u f) : f 48 = (p48 s u) := (mul_of (r48 E) (l13 E) (t47 E))
theorem g31 (E : Eqs s u f) : ¬(f 50 < f 163) ↔ (((u 5) * (c7 s u)) ≤ ((80:ℝ) - (s 2))) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r163 E) (t48 E) (sub_of (r162 E) (n68 E) (l2 E)))))
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (2/25:ℝ) := abs_le_of (r167 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (1/2:ℝ) := abs_le_of (r168 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (29/50:ℝ) := add_bound (r169 E) (m167 E h) (m168 E h) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (80:ℝ) := abs_le_of (r170 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (4029/50:ℝ) := add_bound (r171 E) (m169 E h) (m170 E h) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (1:ℝ) := abs_le_of (r172 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (4079/50:ℝ) := add_bound (r173 E) (m171 E h) (m172 E h) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (0:ℝ) := abs_le_of (r174 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (4079/50:ℝ) := add_bound (r175 E) (m173 E h) (m174 E h) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (2000:ℝ) := abs_le_of (r176 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (104079/50:ℝ) := add_bound (r177 E) (m175 E h) (m176 E h) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (80000:ℝ) := abs_le_of (r178 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (4104079/50:ℝ) := add_bound (r179 E) (m177 E h) (m178 E h) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (2000:ℝ) := abs_le_of (r180 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (4204079/50:ℝ) := add_bound (r181 E) (m179 E h) (m180 E h) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (3/20:ℝ) := abs_le_of (r182 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (8408173/100:ℝ) := add_bound (r183 E) (m181 E h) (m182 E h) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (2/25:ℝ) := abs_le_of (r184 E) (l12 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (8408181/100:ℝ) := add_bound (r185 E) (m183 E h) (m184 E h) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (1/20:ℝ) := abs_le_of (r186 E) (l13 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (4204093/50:ℝ) := add_bound (r187 E) (m185 E h) (m186 E h) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (1/4:ℝ) := abs_le_of (r188 E) (l14 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (8408211/100:ℝ) := add_bound (r189 E) (m187 E h) (m188 E h) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (4/5:ℝ) := abs_le_of (r190 E) (l15 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (8408291/100:ℝ) := add_bound (r191 E) (m189 E h) (m190 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P198 f) : Valid s u := by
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
  have q14 := q13.1
  have q15 := q13.2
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
  have q60 := q11.1
  have q61 := q11.2
  have q62 := q9.1
  have q63 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q37) (And.intro ((g1 E).1 q36) (And.intro ((g2 E).1 q39) (And.intro ((g3 E).1 q38) (And.intro ((g4 E).1 q41) (And.intro ((g5 E).1 q40) (And.intro ((g6 E).1 q59) ((g7 E).1 q58)))))))) (And.intro (And.intro ((g8 E).1 q43) (And.intro ((g9 E).1 q42) (And.intro ((g10 E).1 q45) (And.intro ((g11 E).1 q44) (And.intro ((g12 E).1 q47) (And.intro ((g13 E).1 q46) (And.intro ((g14 E).1 q49) ((g15 E).1 q48)))))))) (And.intro ((g16 E).1 q51) (And.intro ((g17 E).1 q50) (And.intro ((g18 E).1 q53) (And.intro ((g19 E).1 q52) (And.intro ((g20 E).1 q55) (And.intro ((g21 E).1 q54) (And.intro ((g22 E).1 q57) ((g23 E).1 q56)))))))))) (And.intro ((g24 E).1 q4) (And.intro ((g25 E).1 q2) (And.intro ((g26 E).1 q12) (And.intro ((g27 E).1 q61) (And.intro ((g28 E).1 q60) (And.intro ((g29 E).1 q63) (And.intro ((g30 E).1 q62) ((g31 E).1 q7)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P198 f := by
  have v56 : P56 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v63 : P63 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v64 : P64 f := And.intro v56 v63
  have v70 : P70 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v71 : P71 f := And.intro v64 v70
  have v78 : P78 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v79 : P79 f := And.intro v71 v78
  have v85 : P85 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v86 : P86 f := And.intro v79 v85
  have v92 : P92 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v93 : P93 f := And.intro v86 v92
  have v100 : P100 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v101 : P101 f := And.intro v93 v100
  have v106 : P106 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v107 : P107 f := And.intro v101 v106
  have v114 : P114 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v115 : P115 f := And.intro v107 v114
  have v122 : P122 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v123 : P123 f := And.intro v115 v122
  have v130 : P130 f := And.intro ((g23 E).2 h.1.2.2.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.2.2.2.2.2.2.1)
  have v131 : P131 f := And.intro v123 v130
  have v136 : P136 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v137 : P137 f := And.intro v131 v136
  have v141 : P141 f := And.intro ((g26 E).2 h.2.2.2.1) v137
  have v150 : P150 f := And.intro ((g28 E).2 h.2.2.2.2.2.1) ((g27 E).2 h.2.2.2.2.1)
  have v151 : P151 f := And.intro v141 v150
  have v160 : P160 f := And.intro ((g30 E).2 h.2.2.2.2.2.2.2.1) ((g29 E).2 h.2.2.2.2.2.2.1)
  have v161 : P161 f := And.intro v151 v160
  have v166 : P166 f := And.intro v161 ((g31 E).2 h.2.2.2.2.2.2.2.2)
  have v196 : P196 f := And.intro ((g24 E).2 h.2.1) ((gt_zero (n50 E) rfl).2 (fits (r193 E) (n192 E) (m191 E h) (by norm_num)))
  have v197 : P197 f := And.intro ((g25 E).2 h.2.2.1) v196
  have v198 : P198 f := And.intro v197 v166
  exact v198
theorem valid (E : Eqs s u f) : f 50 < f 198 ↔ Valid s u :=
  ((gt_zero (n50 E) rfl).trans (says_pos (b198 E))).trans ⟨back E, forth E⟩
theorem t17 (E : Eqs s u f) : f 17 = (c8 s u) := (add_of (r17 E) (l0 E) (t16 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 199 = (c8 s u) := (pick_yes (r199 E) (valid E) h).trans (t17 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 199 = (s 0) := (pick_no (r199 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t200 (E : Eqs s u f) : f 200 = (c9 s u) := (add_of (r200 E) (l1 E) (t18 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 201 = (c9 s u) := (pick_yes (r201 E) (valid E) h).trans (t200 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 201 = (s 1) := (pick_no (r201 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t202 (E : Eqs s u f) : f 202 = (c10 s u) := (add_of (r202 E) (l2 E) (t48 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 203 = (c10 s u) := (pick_yes (r203 E) (valid E) h).trans (t202 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 203 = (s 2) := (pick_no (r203 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t207 (E : Eqs s u f) : f 207 = (c14 s u) := (unless_of (r207 E) ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r206 E) (sub_of (r205 E) (l12 E) (n204 E)) (t17 E)))) (l3 E) (n49 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 208 = (c14 s u) := (pick_yes (r208 E) (valid E) h).trans (t207 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 208 = (s 3) := (pick_no (r208 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 209 = (c11 s u) := (pick_yes (r209 E) (valid E) h).trans (t35 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 209 = (s 4) := (pick_no (r209 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 210 = (c12 s u) := (pick_yes (r210 E) (valid E) h).trans (t45 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 210 = (s 5) := (pick_no (r210 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 211 = (c13 s u) := (pick_yes (r211 E) (valid E) h).trans (t47 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 211 = (s 6) := (pick_no (r211 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 212 = (0:ℝ) := (pick_yes (r212 E) (valid E) h).trans (n50 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 212 = (1:ℝ) := (pick_no (r212 E) (valid E) h).trans (n49 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 3357216970738437632019915151063422151200459721410790108657843372032 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 6427752177035961102167848369364650410088811975694121294102528 k = true → prog.defR s u k := closed_sound (C := 6427752177035961102167848369364650410088811975694121294102528) (K := []) (N := [22, 29]) (R := [22]) wf (by decide +kernel) trivial (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.2.1) 2) (Even.pow_nonneg (by decide) (u 7)))))) (And.intro (ne_of (t29 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (Real.sqrt_pos.2 (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.2.1) 2) (Even.pow_nonneg (by decide) (u 7)))))))) trivial)) (And.intro (nn_of (t22 (eqs s u)) (le_of_lt (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.2.2.2.2.2.1) 2) (Even.pow_nonneg (by decide) (u 7)))))) trivial)
theorem d166 (s u : ℕ → ℝ) : prog.defR s u 166 := (defR_ite (k := 150) (c := .gt) (a := 161) (b := 50) (x := 165) (y := 50) wf (by decide +kernel) (by decide +kernel) (dU s u 161 (by decide +kernel) (by decide +kernel)) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 87690098239854175092221089963272131336335118565376) (K := []) (N := [22, 29]) (R := [22]) wf (by decide +kernel) trivial (And.intro (ne_of (t22 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n50 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (u 7)))))) (And.intro (ne_of (t29 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c1 s u) from (Real.sqrt_pos.2 (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n50 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (u 7)))))))) trivial)) (And.intro (nn_of (t22 (eqs s u)) (le_of_lt (show (0:ℝ) < (c0 s u) from (add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n50 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.2.1.1.2.2)) 2) (Even.pow_nonneg (by decide) (u 7)))))) trivial) 165 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 50 (by decide +kernel) (by decide +kernel))))
theorem d198 (s u : ℕ → ℝ) : prog.defR s u 198 := (defR_ite (k := 182) (c := .gt) (a := 197) (b := 50) (x := 166) (y := 50) wf (by decide +kernel) (by decide +kernel) (dU s u 197 (by decide +kernel) (by decide +kernel)) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t0 => (d166 s u)) (fun t0 => (dU s u 50 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 17 := (dU s u 17 (by decide +kernel) (by decide +kernel))
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 183) (c := .gt) (a := 198) (b := 50) (x := 17) (y := 0) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 200 := (dU s u 200 (by decide +kernel) (by decide +kernel))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 185) (c := .gt) (a := 198) (b := 50) (x := 200) (y := 1) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 202 := dV h 202 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 187) (c := .gt) (a := 198) (b := 50) (x := 202) (y := 2) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 207 := (dU s u 207 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 192) (c := .gt) (a := 198) (b := 50) (x := 207) (y := 3) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 35 := dV h 35 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 193) (c := .gt) (a := 198) (b := 50) (x := 35) (y := 4) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 45 := dV h 45 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 194) (c := .gt) (a := 198) (b := 50) (x := 45) (y := 5) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 47 := dV h 47 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 195) (c := .gt) (a := 198) (b := 50) (x := 47) (y := 6) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 50 := (dU s u 50 (by decide +kernel) (by decide +kernel))
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 196) (c := .gt) (a := 198) (b := 50) (x := 50) (y := 49) wf (by decide +kernel) (by decide +kernel) (d198 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 49 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 8 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 8 7 Valid next := judged

#print axioms verdict
