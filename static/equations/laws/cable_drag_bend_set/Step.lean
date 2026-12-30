import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract cable_drag_bend_set, SHA-256 5cb29555ab2bc06afba7f319a8c3c9eacab13257b69ccd3ff9b6b73ae9411edd. `s j` are the states, `u k` the inputs:
(s 0) s_cab
(s 1) v_cab
(s 2) kappa_set
(s 3) curl_snag
(s 4) F_drag
(s 5) M_bend
(s 6) P_diss
(s 7) invalid
(u 0) m_cab
(u 1) F_norm
(u 2) mu_cab
(u 3) c_slide
(u 4) EI_bend
(u 5) tau_set
(u 6) dt
(u 7) F_pull
(u 8) kappa_cmd
-/

/-- d_kap -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 8) - (s 2))
/-- r_kap -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((c0 s u) / ((u 5) + (u 6)))
/-- kap_next -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 6) * (c1 s u)))
/-- F_dry -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 2) * (u 1))
/-- F_bend -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((1/2:ℝ) * (u 4)) * ((c0 s u) ^ 2))
/-- r_v -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((((u 7) - (c3 s u)) - (c4 s u)) - ((u 3) * (s 1))) / ((u 0) + ((u 6) * (u 3))))
/-- v_next -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 6) * (c5 s u)))
/-- r_s -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.s_cab -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 6) * (c7 s u)))
/-- next.v_cab -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 6) * (c5 s u)))
/-- next.kappa_set -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 6) * (c1 s u)))
/-- next.F_drag -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (((c3 s u) + (c4 s u)) + ((u 3) * (c6 s u)))
/-- next.M_bend -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((u 4) * ((u 8) - (c2 s u)))
/-- next.P_diss -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (((c3 s u) + ((u 3) * (c6 s u))) * (c6 s u))
/-- next.curl_snag -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (sel ((4:ℝ) ≤ (abs (c10 s u))) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-2:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (2:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (3/2:ℝ)) ∧ ((-8:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (8:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (10:ℝ)) ∧ ((1:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (300:ℝ)) ∧ ((1/20:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (9/10:ℝ)) ∧ ((1/2:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (200:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (2:ℝ)) ∧ ((1/50:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (50:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/20:ℝ)) ∧ ((0:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (300:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((-8:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (8:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((u 6) ≤ (u 5)) ∧ ((((-(4:ℝ)) * (u 6)) * (c5 s u)) ≤ (3/2:ℝ)) ∧ (((-(u 6)) * (c5 s u)) ≤ (s 1)) ∧ ((((4:ℝ) * (u 6)) * (c5 s u)) ≤ (3/2:ℝ)) ∧ (((u 6) * (c5 s u)) ≤ ((3/2:ℝ) - (s 1))) ∧ (((u 6) * (c7 s u)) ≤ ((2:ℝ) - (s 0)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c8 s u), (c9 s u), (c10 s u), (c14 s u), (c11 s u), (c12 s u), (c13 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 9, [
    .bin .mul 9 10,
    .bin .sub 15 17,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 12 19,
    .bin .sub 16 2,
    .bin .mul 21 21,
    .bin .mul 20 22,
    .bin .sub 18 23,
    .bin .mul 1 11,
    .bin .sub 24 25,
    .bin .mul 11 14,
    .bin .add 8 27,
    .una .rcp 28,
    .bin .mul 26 29,
    .bin .mul 14 30,
    .bin .add 1 31,
    .bin .mul 14 32,
    .bin .add 0 33,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xc000000000000000 (-2) 1,
    .bin .sub 38 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 39 40 36 40,
    .bin .sub 36 41,
    .bin .sub 0 37,
    .ite .gt 43 40 40 42,
    .una .neg 1,
    .ite .gt 45 40 36 40,
    .bin .sub 36 46,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .sub 1 48,
    .ite .gt 49 40 40 47,
    .ite .gt 44 40 50 40,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1,
    .bin .sub 53 2,
    .ite .gt 54 40 36 40,
    .bin .sub 36 55,
    .bin .sub 2 52,
    .ite .gt 57 40 40 56,
    .ite .gt 51 40 58 40,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 60 8,
    .ite .gt 61 40 36 40,
    .bin .sub 36 62,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 64,
    .ite .gt 65 40 40 63,
    .ite .gt 59 40 66 40,
    .bin .sub 36 9,
    .ite .gt 68 40 36 40,
    .bin .sub 36 69,
    .lit 0x4072c00000000000 (300) 1,
    .bin .sub 9 71,
    .ite .gt 72 40 40 70,
    .ite .gt 67 40 73 40,
    .bin .sub 60 10,
    .ite .gt 75 40 36 40,
    .bin .sub 36 76,
    .lit 0x3feccccccccccccd (9) 10,
    .bin .sub 10 78,
    .ite .gt 79 40 40 77,
    .ite .gt 74 40 80 40,
    .bin .sub 19 11,
    .ite .gt 82 40 36 40,
    .bin .sub 36 83,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 11 85,
    .ite .gt 86 40 40 84,
    .ite .gt 81 40 87 40,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 89 12,
    .ite .gt 90 40 36 40,
    .bin .sub 36 91,
    .bin .sub 12 37,
    .ite .gt 93 40 40 92,
    .ite .gt 88 40 94 40,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 96 13,
    .ite .gt 97 40 36 40,
    .bin .sub 36 98,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 13 100,
    .ite .gt 101 40 40 99,
    .ite .gt 95 40 102 40,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 104 14,
    .ite .gt 105 40 36 40,
    .bin .sub 36 106,
    .bin .sub 14 60,
    .ite .gt 108 40 40 107,
    .ite .gt 103 40 109 40,
    .una .neg 15,
    .ite .gt 111 40 36 40,
    .bin .sub 36 112,
    .bin .sub 15 71,
    .ite .gt 114 40 40 113,
    .ite .gt 110 40 115 40,
    .bin .sub 53 16,
    .ite .gt 117 40 36 40,
    .bin .sub 36 118,
    .bin .sub 16 52,
    .ite .gt 120 40 40 119,
    .ite .gt 116 40 121 40,
    .una .neg 3,
    .ite .gt 123 40 36 40,
    .bin .sub 36 124,
    .bin .sub 3 36,
    .ite .gt 126 40 40 125,
    .ite .gt 122 40 127 40,
    .bin .sub 14 13,
    .ite .gt 129 40 40 128,
    .lit 0xc010000000000000 (-4) 1,
    .bin .mul 14 131,
    .bin .mul 30 132,
    .bin .sub 133 48,
    .una .neg 14,
    .bin .mul 30 135,
    .bin .sub 136 1,
    .ite .gt 137 40 36 40,
    .bin .sub 36 138,
    .ite .gt 134 40 40 139,
    .ite .gt 130 40 140 40,
    .bin .mul 14 35,
    .bin .mul 30 142,
    .bin .sub 143 48,
    .bin .sub 48 1,
    .bin .sub 31 145,
    .ite .gt 146 40 36 40,
    .bin .sub 36 147,
    .ite .gt 144 40 40 148,
    .ite .gt 141 40 149 40,
    .bin .sub 37 0,
    .bin .sub 33 151,
    .ite .gt 152 40 36 40,
    .bin .sub 36 153,
    .ite .gt 150 40 154 40,
    .una .abs 0,
    .una .abs 1,
    .bin .add 156 157,
    .una .abs 2,
    .bin .add 158 159,
    .una .abs 3,
    .bin .add 160 161,
    .una .abs 7,
    .bin .add 162 163,
    .una .abs 8,
    .bin .add 164 165,
    .una .abs 9,
    .bin .add 166 167,
    .una .abs 10,
    .bin .add 168 169,
    .una .abs 11,
    .bin .add 170 171,
    .una .abs 12,
    .bin .add 172 173,
    .una .abs 13,
    .bin .add 174 175,
    .una .abs 14,
    .bin .add 176 177,
    .una .abs 15,
    .bin .add 178 179,
    .una .abs 16,
    .bin .add 180 181,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 183 182,
    .ite .gt 184 40 36 40,
    .una .neg 7,
    .ite .gt 186 40 40 185,
    .ite .gt 7 40 40 187,
    .ite .gt 188 40 155 40,
    .ite .gt 189 40 34 0,
    .ite .gt 189 40 32 1,
    .bin .add 13 14,
    .una .rcp 192,
    .bin .mul 21 193,
    .bin .mul 14 194,
    .bin .add 2 195,
    .ite .gt 189 40 196 2,
    .una .abs 196,
    .bin .sub 35 198,
    .ite .gt 199 40 3 36,
    .ite .gt 189 40 200 3,
    .bin .add 17 23,
    .bin .mul 11 32,
    .bin .add 202 203,
    .ite .gt 189 40 204 4,
    .bin .sub 16 196,
    .bin .mul 12 206,
    .ite .gt 189 40 207 5,
    .bin .add 17 203,
    .bin .mul 32 209,
    .ite .gt 189 40 210 6,
    .ite .gt 189 40 40 36,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [190, 191, 197, 201, 205, 208, 211, 212], [⟨.ge, 0, 38⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 40⟩, ⟨.le, 1, 48⟩, ⟨.ge, 2, 53⟩, ⟨.le, 2, 52⟩, ⟨.ge, 3, 40⟩, ⟨.le, 3, 36⟩, ⟨.ge, 7, 40⟩, ⟨.le, 7, 40⟩, ⟨.ge, 8, 213⟩, ⟨.le, 8, 64⟩, ⟨.ge, 9, 36⟩, ⟨.le, 9, 71⟩, ⟨.ge, 10, 213⟩, ⟨.le, 10, 214⟩, ⟨.ge, 11, 19⟩, ⟨.le, 11, 85⟩, ⟨.ge, 12, 215⟩, ⟨.le, 12, 37⟩, ⟨.ge, 13, 216⟩, ⟨.le, 13, 100⟩, ⟨.ge, 14, 217⟩, ⟨.le, 14, 213⟩, ⟨.ge, 15, 40⟩, ⟨.le, 15, 71⟩, ⟨.ge, 16, 53⟩, ⟨.le, 16, 52⟩]⟩

def B0 : List Node := [.bin .mul 9 10, .bin .sub 15 17, .lit 0x3fe0000000000000 (1) 2, .bin .mul 12 19, .bin .sub 16 2, .bin .mul 21 21, .bin .mul 20 22, .bin .sub 18 23, .bin .mul 1 11, .bin .sub 24 25, .bin .mul 11 14, .bin .add 8 27, .una .rcp 28, .bin .mul 26 29, .bin .mul 14 30, .bin .add 1 31, .bin .mul 14 32, .bin .add 0 33, .lit 0x4010000000000000 (4) 1, .lit 0x3ff0000000000000 (1) 1, .lit 0x4000000000000000 (2) 1, .lit 0xc000000000000000 (-2) 1, .bin .sub 38 0, .lit 0x0000000000000000 (0) 1, .ite .gt 39 40 36 40]
def B1 : List Node := [.bin .sub 36 41, .bin .sub 0 37, .ite .gt 43 40 40 42, .una .neg 1, .ite .gt 45 40 36 40, .bin .sub 36 46, .lit 0x3ff8000000000000 (3) 2, .bin .sub 1 48, .ite .gt 49 40 40 47, .ite .gt 44 40 50 40, .lit 0x4020000000000000 (8) 1, .lit 0xc020000000000000 (-8) 1, .bin .sub 53 2, .ite .gt 54 40 36 40, .bin .sub 36 55, .bin .sub 2 52, .ite .gt 57 40 40 56, .ite .gt 51 40 58 40, .lit 0x3fa999999999999a (1) 20, .bin .sub 60 8, .ite .gt 61 40 36 40, .bin .sub 36 62, .lit 0x4024000000000000 (10) 1, .bin .sub 8 64, .ite .gt 65 40 40 63]
def B2 : List Node := [.ite .gt 59 40 66 40, .bin .sub 36 9, .ite .gt 68 40 36 40, .bin .sub 36 69, .lit 0x4072c00000000000 (300) 1, .bin .sub 9 71, .ite .gt 72 40 40 70, .ite .gt 67 40 73 40, .bin .sub 60 10, .ite .gt 75 40 36 40, .bin .sub 36 76, .lit 0x3feccccccccccccd (9) 10, .bin .sub 10 78, .ite .gt 79 40 40 77, .ite .gt 74 40 80 40, .bin .sub 19 11, .ite .gt 82 40 36 40, .bin .sub 36 83, .lit 0x4069000000000000 (200) 1, .bin .sub 11 85, .ite .gt 86 40 40 84, .ite .gt 81 40 87 40, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 89 12, .ite .gt 90 40 36 40]
def B3 : List Node := [.bin .sub 36 91, .bin .sub 12 37, .ite .gt 93 40 40 92, .ite .gt 88 40 94 40, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 96 13, .ite .gt 97 40 36 40, .bin .sub 36 98, .lit 0x4049000000000000 (50) 1, .bin .sub 13 100, .ite .gt 101 40 40 99, .ite .gt 95 40 102 40, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 104 14, .ite .gt 105 40 36 40, .bin .sub 36 106, .bin .sub 14 60, .ite .gt 108 40 40 107, .ite .gt 103 40 109 40, .una .neg 15, .ite .gt 111 40 36 40, .bin .sub 36 112, .bin .sub 15 71, .ite .gt 114 40 40 113, .ite .gt 110 40 115 40]
def B4 : List Node := [.bin .sub 53 16, .ite .gt 117 40 36 40, .bin .sub 36 118, .bin .sub 16 52, .ite .gt 120 40 40 119, .ite .gt 116 40 121 40, .una .neg 3, .ite .gt 123 40 36 40, .bin .sub 36 124, .bin .sub 3 36, .ite .gt 126 40 40 125, .ite .gt 122 40 127 40, .bin .sub 14 13, .ite .gt 129 40 40 128, .lit 0xc010000000000000 (-4) 1, .bin .mul 14 131, .bin .mul 30 132, .bin .sub 133 48, .una .neg 14, .bin .mul 30 135, .bin .sub 136 1, .ite .gt 137 40 36 40, .bin .sub 36 138, .ite .gt 134 40 40 139, .ite .gt 130 40 140 40]
def B5 : List Node := [.bin .mul 14 35, .bin .mul 30 142, .bin .sub 143 48, .bin .sub 48 1, .bin .sub 31 145, .ite .gt 146 40 36 40, .bin .sub 36 147, .ite .gt 144 40 40 148, .ite .gt 141 40 149 40, .bin .sub 37 0, .bin .sub 33 151, .ite .gt 152 40 36 40, .bin .sub 36 153, .ite .gt 150 40 154 40, .una .abs 0, .una .abs 1, .bin .add 156 157, .una .abs 2, .bin .add 158 159, .una .abs 3, .bin .add 160 161, .una .abs 7, .bin .add 162 163, .una .abs 8, .bin .add 164 165]
def B6 : List Node := [.una .abs 9, .bin .add 166 167, .una .abs 10, .bin .add 168 169, .una .abs 11, .bin .add 170 171, .una .abs 12, .bin .add 172 173, .una .abs 13, .bin .add 174 175, .una .abs 14, .bin .add 176 177, .una .abs 15, .bin .add 178 179, .una .abs 16, .bin .add 180 181, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 183 182, .ite .gt 184 40 36 40, .una .neg 7, .ite .gt 186 40 40 185, .ite .gt 7 40 40 187, .ite .gt 188 40 155 40, .ite .gt 189 40 34 0, .ite .gt 189 40 32 1]
def B7 : List Node := [.bin .add 13 14, .una .rcp 192, .bin .mul 21 193, .bin .mul 14 194, .bin .add 2 195, .ite .gt 189 40 196 2, .una .abs 196, .bin .sub 35 198, .ite .gt 199 40 3 36, .ite .gt 189 40 200 3, .bin .add 17 23, .bin .mul 11 32, .bin .add 202 203, .ite .gt 189 40 204 4, .bin .sub 16 196, .bin .mul 12 206, .ite .gt 189 40 207 5, .bin .add 17 203, .bin .mul 32 209, .ite .gt 189 40 210 6, .ite .gt 189 40 40 36, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744]
def B8 : List Node := [.lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
theorem S0 (E : Eqs s u f) : f 17 = f 9 * f 10 ∧ f 18 = f 15 - f 17 ∧ f 19 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 20 = f 12 * f 19 ∧ f 21 = f 16 - f 2 ∧ f 22 = f 21 * f 21 ∧ f 23 = f 20 * f 22 ∧ f 24 = f 18 - f 23 ∧ f 25 = f 1 * f 11 ∧ f 26 = f 24 - f 25 ∧ f 27 = f 11 * f 14 ∧ f 28 = f 8 + f 27 ∧ f 29 = (f 28)⁻¹ ∧ f 30 = f 26 * f 29 ∧ f 31 = f 14 * f 30 ∧ f 32 = f 1 + f 31 ∧ f 33 = f 14 * f 32 ∧ f 34 = f 0 + f 33 ∧ f 35 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 36 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 37 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 39 = f 38 - f 0 ∧ f 40 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 41 = sel (f 40 < f 39) (f 36) (f 40) ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 9 * f 10 := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 15 - f 17 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 12 * f 19 := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 16 - f 2 := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 21 * f 21 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 20 * f 22 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 18 - f 23 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 1 * f 11 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 24 - f 25 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 11 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 8 + f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (f 28)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 26 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 14 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 1 + f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 14 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 0 + f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 38 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 40 < f 39) (f 36) (f 40) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = f 36 - f 41 ∧ f 43 = f 0 - f 37 ∧ f 44 = sel (f 40 < f 43) (f 40) (f 42) ∧ f 45 = -f 1 ∧ f 46 = sel (f 40 < f 45) (f 36) (f 40) ∧ f 47 = f 36 - f 46 ∧ f 48 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 49 = f 1 - f 48 ∧ f 50 = sel (f 40 < f 49) (f 40) (f 47) ∧ f 51 = sel (f 40 < f 44) (f 50) (f 40) ∧ f 52 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 53 = (((-8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 54 = f 53 - f 2 ∧ f 55 = sel (f 40 < f 54) (f 36) (f 40) ∧ f 56 = f 36 - f 55 ∧ f 57 = f 2 - f 52 ∧ f 58 = sel (f 40 < f 57) (f 40) (f 56) ∧ f 59 = sel (f 40 < f 51) (f 58) (f 40) ∧ f 60 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 61 = f 60 - f 8 ∧ f 62 = sel (f 40 < f 61) (f 36) (f 40) ∧ f 63 = f 36 - f 62 ∧ f 64 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 65 = f 8 - f 64 ∧ f 66 = sel (f 40 < f 65) (f 40) (f 63) ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = f 36 - f 41 := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 0 - f 37 := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 40 < f 43) (f 40) (f 42) := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = -f 1 := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 40 < f 45) (f 36) (f 40) := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 36 - f 46 := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 1 - f 48 := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 40 < f 49) (f 40) (f 47) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 40 < f 44) (f 50) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((-8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 53 - f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 40 < f 54) (f 36) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 36 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 2 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 40 < f 57) (f 40) (f 56) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 40 < f 51) (f 58) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 60 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 40 < f 61) (f 36) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 36 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 8 - f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 40 < f 65) (f 40) (f 63) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = sel (f 40 < f 59) (f 66) (f 40) ∧ f 68 = f 36 - f 9 ∧ f 69 = sel (f 40 < f 68) (f 36) (f 40) ∧ f 70 = f 36 - f 69 ∧ f 71 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 72 = f 9 - f 71 ∧ f 73 = sel (f 40 < f 72) (f 40) (f 70) ∧ f 74 = sel (f 40 < f 67) (f 73) (f 40) ∧ f 75 = f 60 - f 10 ∧ f 76 = sel (f 40 < f 75) (f 36) (f 40) ∧ f 77 = f 36 - f 76 ∧ f 78 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 79 = f 10 - f 78 ∧ f 80 = sel (f 40 < f 79) (f 40) (f 77) ∧ f 81 = sel (f 40 < f 74) (f 80) (f 40) ∧ f 82 = f 19 - f 11 ∧ f 83 = sel (f 40 < f 82) (f 36) (f 40) ∧ f 84 = f 36 - f 83 ∧ f 85 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 86 = f 11 - f 85 ∧ f 87 = sel (f 40 < f 86) (f 40) (f 84) ∧ f 88 = sel (f 40 < f 81) (f 87) (f 40) ∧ f 89 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 90 = f 89 - f 12 ∧ f 91 = sel (f 40 < f 90) (f 36) (f 40) ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 40 < f 59) (f 66) (f 40) := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = f 36 - f 9 := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 40 < f 68) (f 36) (f 40) := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 36 - f 69 := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 9 - f 71 := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 40 < f 72) (f 40) (f 70) := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 40 < f 67) (f 73) (f 40) := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 60 - f 10 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 40 < f 75) (f 36) (f 40) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 36 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 10 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 40 < f 79) (f 40) (f 77) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 40 < f 74) (f 80) (f 40) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 19 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 40 < f 82) (f 36) (f 40) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 36 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 11 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 40 < f 86) (f 40) (f 84) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 40 < f 81) (f 87) (f 40) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 89 - f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 40 < f 90) (f 36) (f 40) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = f 36 - f 91 ∧ f 93 = f 12 - f 37 ∧ f 94 = sel (f 40 < f 93) (f 40) (f 92) ∧ f 95 = sel (f 40 < f 88) (f 94) (f 40) ∧ f 96 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 97 = f 96 - f 13 ∧ f 98 = sel (f 40 < f 97) (f 36) (f 40) ∧ f 99 = f 36 - f 98 ∧ f 100 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 101 = f 13 - f 100 ∧ f 102 = sel (f 40 < f 101) (f 40) (f 99) ∧ f 103 = sel (f 40 < f 95) (f 102) (f 40) ∧ f 104 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 105 = f 104 - f 14 ∧ f 106 = sel (f 40 < f 105) (f 36) (f 40) ∧ f 107 = f 36 - f 106 ∧ f 108 = f 14 - f 60 ∧ f 109 = sel (f 40 < f 108) (f 40) (f 107) ∧ f 110 = sel (f 40 < f 103) (f 109) (f 40) ∧ f 111 = -f 15 ∧ f 112 = sel (f 40 < f 111) (f 36) (f 40) ∧ f 113 = f 36 - f 112 ∧ f 114 = f 15 - f 71 ∧ f 115 = sel (f 40 < f 114) (f 40) (f 113) ∧ f 116 = sel (f 40 < f 110) (f 115) (f 40) ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = f 36 - f 91 := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = f 12 - f 37 := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 40 < f 93) (f 40) (f 92) := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 40 < f 88) (f 94) (f 40) := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 96 - f 13 := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 40 < f 97) (f 36) (f 40) := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 36 - f 98 := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 13 - f 100 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 40 < f 101) (f 40) (f 99) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 40 < f 95) (f 102) (f 40) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 104 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 40 < f 105) (f 36) (f 40) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 36 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 14 - f 60 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 40 < f 108) (f 40) (f 107) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 40 < f 103) (f 109) (f 40) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = -f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 40 < f 111) (f 36) (f 40) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 36 - f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 15 - f 71 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 40 < f 114) (f 40) (f 113) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 40 < f 110) (f 115) (f 40) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = f 53 - f 16 ∧ f 118 = sel (f 40 < f 117) (f 36) (f 40) ∧ f 119 = f 36 - f 118 ∧ f 120 = f 16 - f 52 ∧ f 121 = sel (f 40 < f 120) (f 40) (f 119) ∧ f 122 = sel (f 40 < f 116) (f 121) (f 40) ∧ f 123 = -f 3 ∧ f 124 = sel (f 40 < f 123) (f 36) (f 40) ∧ f 125 = f 36 - f 124 ∧ f 126 = f 3 - f 36 ∧ f 127 = sel (f 40 < f 126) (f 40) (f 125) ∧ f 128 = sel (f 40 < f 122) (f 127) (f 40) ∧ f 129 = f 14 - f 13 ∧ f 130 = sel (f 40 < f 129) (f 40) (f 128) ∧ f 131 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 132 = f 14 * f 131 ∧ f 133 = f 30 * f 132 ∧ f 134 = f 133 - f 48 ∧ f 135 = -f 14 ∧ f 136 = f 30 * f 135 ∧ f 137 = f 136 - f 1 ∧ f 138 = sel (f 40 < f 137) (f 36) (f 40) ∧ f 139 = f 36 - f 138 ∧ f 140 = sel (f 40 < f 134) (f 40) (f 139) ∧ f 141 = sel (f 40 < f 130) (f 140) (f 40) ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = f 53 - f 16 := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 40 < f 117) (f 36) (f 40) := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = f 36 - f 118 := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 16 - f 52 := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 40 < f 120) (f 40) (f 119) := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 40 < f 116) (f 121) (f 40) := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = -f 3 := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 40 < f 123) (f 36) (f 40) := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 36 - f 124 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 3 - f 36 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 40 < f 126) (f 40) (f 125) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 40 < f 122) (f 127) (f 40) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 14 - f 13 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 40 < f 129) (f 40) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((-4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 14 * f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 30 * f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 133 - f 48 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = -f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 30 * f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 136 - f 1 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 40 < f 137) (f 36) (f 40) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 36 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 40 < f 134) (f 40) (f 139) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 40 < f 130) (f 140) (f 40) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = f 14 * f 35 ∧ f 143 = f 30 * f 142 ∧ f 144 = f 143 - f 48 ∧ f 145 = f 48 - f 1 ∧ f 146 = f 31 - f 145 ∧ f 147 = sel (f 40 < f 146) (f 36) (f 40) ∧ f 148 = f 36 - f 147 ∧ f 149 = sel (f 40 < f 144) (f 40) (f 148) ∧ f 150 = sel (f 40 < f 141) (f 149) (f 40) ∧ f 151 = f 37 - f 0 ∧ f 152 = f 33 - f 151 ∧ f 153 = sel (f 40 < f 152) (f 36) (f 40) ∧ f 154 = f 36 - f 153 ∧ f 155 = sel (f 40 < f 150) (f 154) (f 40) ∧ f 156 = |f 0| ∧ f 157 = |f 1| ∧ f 158 = f 156 + f 157 ∧ f 159 = |f 2| ∧ f 160 = f 158 + f 159 ∧ f 161 = |f 3| ∧ f 162 = f 160 + f 161 ∧ f 163 = |f 7| ∧ f 164 = f 162 + f 163 ∧ f 165 = |f 8| ∧ f 166 = f 164 + f 165 ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = f 14 * f 35 := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = f 30 * f 142 := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = f 143 - f 48 := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 48 - f 1 := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 31 - f 145 := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 40 < f 146) (f 36) (f 40) := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 36 - f 147 := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 40 < f 144) (f 40) (f 148) := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 40 < f 141) (f 149) (f 40) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 37 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 33 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 40 < f 152) (f 36) (f 40) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 36 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 40 < f 150) (f 154) (f 40) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = |f 0| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = |f 1| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 156 + f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = |f 2| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 158 + f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = |f 3| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 160 + f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = |f 7| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 162 + f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = |f 8| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 164 + f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = |f 9| ∧ f 168 = f 166 + f 167 ∧ f 169 = |f 10| ∧ f 170 = f 168 + f 169 ∧ f 171 = |f 11| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 12| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 13| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 14| ∧ f 178 = f 176 + f 177 ∧ f 179 = |f 15| ∧ f 180 = f 178 + f 179 ∧ f 181 = |f 16| ∧ f 182 = f 180 + f 181 ∧ f 183 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 184 = f 183 - f 182 ∧ f 185 = sel (f 40 < f 184) (f 36) (f 40) ∧ f 186 = -f 7 ∧ f 187 = sel (f 40 < f 186) (f 40) (f 185) ∧ f 188 = sel (f 40 < f 7) (f 40) (f 187) ∧ f 189 = sel (f 40 < f 188) (f 155) (f 40) ∧ f 190 = sel (f 40 < f 189) (f 34) (f 0) ∧ f 191 = sel (f 40 < f 189) (f 32) (f 1) ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = |f 9| := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 166 + f 167 := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = |f 10| := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 168 + f 169 := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 11| := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 12| := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = |f 15| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 + f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 16| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 183 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 40 < f 184) (f 36) (f 40) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = -f 7 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 40 < f 186) (f 40) (f 185) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 40 < f 7) (f 40) (f 187) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 40 < f 188) (f 155) (f 40) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 40 < f 189) (f 34) (f 0) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 40 < f 189) (f 32) (f 1) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = f 13 + f 14 ∧ f 193 = (f 192)⁻¹ ∧ f 194 = f 21 * f 193 ∧ f 195 = f 14 * f 194 ∧ f 196 = f 2 + f 195 ∧ f 197 = sel (f 40 < f 189) (f 196) (f 2) ∧ f 198 = |f 196| ∧ f 199 = f 35 - f 198 ∧ f 200 = sel (f 40 < f 199) (f 3) (f 36) ∧ f 201 = sel (f 40 < f 189) (f 200) (f 3) ∧ f 202 = f 17 + f 23 ∧ f 203 = f 11 * f 32 ∧ f 204 = f 202 + f 203 ∧ f 205 = sel (f 40 < f 189) (f 204) (f 4) ∧ f 206 = f 16 - f 196 ∧ f 207 = f 12 * f 206 ∧ f 208 = sel (f 40 < f 189) (f 207) (f 5) ∧ f 209 = f 17 + f 203 ∧ f 210 = f 32 * f 209 ∧ f 211 = sel (f 40 < f 189) (f 210) (f 6) ∧ f 212 = sel (f 40 < f 189) (f 40) (f 36) ∧ f 213 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 214 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 215 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 216 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := (k7 E).1
theorem r192 (E : Eqs s u f) : f 192 = f 13 + f 14 := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = (f 192)⁻¹ := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = f 21 * f 193 := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = f 14 * f 194 := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 2 + f 195 := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 40 < f 189) (f 196) (f 2) := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = |f 196| := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 35 - f 198 := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 40 < f 199) (f 3) (f 36) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 40 < f 189) (f 200) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 17 + f 23 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 11 * f 32 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 40 < f 189) (f 204) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 16 - f 196 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 12 * f 206 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 40 < f 189) (f 207) (f 5) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 17 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 32 * f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 40 < f 189) (f 210) (f 6) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = sel (f 40 < f 189) (f 40) (f 36) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 217 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a8 E
theorem r217 (E : Eqs s u f) : f 217 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).1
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
theorem n19 (E : Eqs s u f) : f 19 = (1/2:ℝ) := lit_of (r19 E) (by norm_num)
theorem n35 (E : Eqs s u f) : f 35 = (4:ℝ) := lit_of (r35 E) (by norm_num)
theorem n36 (E : Eqs s u f) : f 36 = (1:ℝ) := lit_of (r36 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (2:ℝ) := lit_of (r37 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (-2:ℝ) := lit_of (r38 E) (by norm_num)
theorem n40 (E : Eqs s u f) : f 40 = (0:ℝ) := lit_of (r40 E) (by norm_num)
theorem n48 (E : Eqs s u f) : f 48 = (3/2:ℝ) := lit_of (r48 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (8:ℝ) := lit_of (r52 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (-8:ℝ) := lit_of (r53 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (1/20:ℝ) := lit_of (r60 E) (by norm_num)
theorem n64 (E : Eqs s u f) : f 64 = (10:ℝ) := lit_of (r64 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (300:ℝ) := lit_of (r71 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (9/10:ℝ) := lit_of (r78 E) (by norm_num)
theorem n85 (E : Eqs s u f) : f 85 = (200:ℝ) := lit_of (r85 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (1/1000:ℝ) := lit_of (r89 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (1/50:ℝ) := lit_of (r96 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (50:ℝ) := lit_of (r100 E) (by norm_num)
theorem n104 (E : Eqs s u f) : f 104 = (1/100000:ℝ) := lit_of (r104 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (-4:ℝ) := lit_of (r131 E) (by norm_num)
theorem n183 (E : Eqs s u f) : f 183 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r183 E) (by norm_num)
theorem n213 (E : Eqs s u f) : f 213 = (3602879701896397/72057594037927936:ℝ) := lit_of (r213 E) (by norm_num)
theorem n214 (E : Eqs s u f) : f 214 = (8106479329266893/9007199254740992:ℝ) := lit_of (r214 E) (by norm_num)
theorem n215 (E : Eqs s u f) : f 215 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r215 E) (by norm_num)
theorem n216 (E : Eqs s u f) : f 216 = (5764607523034235/288230376151711744:ℝ) := lit_of (r216 E) (by norm_num)
theorem n217 (E : Eqs s u f) : f 217 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r217 E) (by norm_num)
def P41 (f : ℕ → ℝ) : Prop := (f 40 < f 39)
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_if (r41 E) (n36 E) (n40 E) Iff.rfl
def P42 (f : ℕ → ℝ) : Prop := ¬P41 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_not (r42 E) (n36 E) (b41 E)
def P44 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 43) ∧ P42 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and_not (r44 E) Iff.rfl (n40 E) (b42 E)
def P46 (f : ℕ → ℝ) : Prop := (f 40 < f 45)
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_if (r46 E) (n36 E) (n40 E) Iff.rfl
def P47 (f : ℕ → ℝ) : Prop := ¬P46 f
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_not (r47 E) (n36 E) (b46 E)
def P50 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 49) ∧ P47 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and_not (r50 E) Iff.rfl (n40 E) (b47 E)
def P51 (f : ℕ → ℝ) : Prop := P44 f ∧ P50 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and (r51 E) ((gt_zero (n40 E) rfl).trans (says_pos (b44 E))) (b50 E) (n40 E)
def P55 (f : ℕ → ℝ) : Prop := (f 40 < f 54)
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_if (r55 E) (n36 E) (n40 E) Iff.rfl
def P56 (f : ℕ → ℝ) : Prop := ¬P55 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_not (r56 E) (n36 E) (b55 E)
def P58 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 57) ∧ P56 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and_not (r58 E) Iff.rfl (n40 E) (b56 E)
def P59 (f : ℕ → ℝ) : Prop := P51 f ∧ P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and (r59 E) ((gt_zero (n40 E) rfl).trans (says_pos (b51 E))) (b58 E) (n40 E)
def P62 (f : ℕ → ℝ) : Prop := (f 40 < f 61)
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_if (r62 E) (n36 E) (n40 E) Iff.rfl
def P63 (f : ℕ → ℝ) : Prop := ¬P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_not (r63 E) (n36 E) (b62 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 65) ∧ P63 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n40 E) (b63 E)
def P67 (f : ℕ → ℝ) : Prop := P59 f ∧ P66 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and (r67 E) ((gt_zero (n40 E) rfl).trans (says_pos (b59 E))) (b66 E) (n40 E)
def P69 (f : ℕ → ℝ) : Prop := (f 40 < f 68)
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_if (r69 E) (n36 E) (n40 E) Iff.rfl
def P70 (f : ℕ → ℝ) : Prop := ¬P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_not (r70 E) (n36 E) (b69 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 72) ∧ P70 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n40 E) (b70 E)
def P74 (f : ℕ → ℝ) : Prop := P67 f ∧ P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and (r74 E) ((gt_zero (n40 E) rfl).trans (says_pos (b67 E))) (b73 E) (n40 E)
def P76 (f : ℕ → ℝ) : Prop := (f 40 < f 75)
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_if (r76 E) (n36 E) (n40 E) Iff.rfl
def P77 (f : ℕ → ℝ) : Prop := ¬P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_not (r77 E) (n36 E) (b76 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 79) ∧ P77 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n40 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := P74 f ∧ P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and (r81 E) ((gt_zero (n40 E) rfl).trans (says_pos (b74 E))) (b80 E) (n40 E)
def P83 (f : ℕ → ℝ) : Prop := (f 40 < f 82)
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_if (r83 E) (n36 E) (n40 E) Iff.rfl
def P84 (f : ℕ → ℝ) : Prop := ¬P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_not (r84 E) (n36 E) (b83 E)
def P87 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 86) ∧ P84 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and_not (r87 E) Iff.rfl (n40 E) (b84 E)
def P88 (f : ℕ → ℝ) : Prop := P81 f ∧ P87 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and (r88 E) ((gt_zero (n40 E) rfl).trans (says_pos (b81 E))) (b87 E) (n40 E)
def P91 (f : ℕ → ℝ) : Prop := (f 40 < f 90)
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_if (r91 E) (n36 E) (n40 E) Iff.rfl
def P92 (f : ℕ → ℝ) : Prop := ¬P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_not (r92 E) (n36 E) (b91 E)
def P94 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 93) ∧ P92 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and_not (r94 E) Iff.rfl (n40 E) (b92 E)
def P95 (f : ℕ → ℝ) : Prop := P88 f ∧ P94 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and (r95 E) ((gt_zero (n40 E) rfl).trans (says_pos (b88 E))) (b94 E) (n40 E)
def P98 (f : ℕ → ℝ) : Prop := (f 40 < f 97)
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_if (r98 E) (n36 E) (n40 E) Iff.rfl
def P99 (f : ℕ → ℝ) : Prop := ¬P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_not (r99 E) (n36 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 101) ∧ P99 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n40 E) (b99 E)
def P103 (f : ℕ → ℝ) : Prop := P95 f ∧ P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and (r103 E) ((gt_zero (n40 E) rfl).trans (says_pos (b95 E))) (b102 E) (n40 E)
def P106 (f : ℕ → ℝ) : Prop := (f 40 < f 105)
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_if (r106 E) (n36 E) (n40 E) Iff.rfl
def P107 (f : ℕ → ℝ) : Prop := ¬P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_not (r107 E) (n36 E) (b106 E)
def P109 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 108) ∧ P107 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and_not (r109 E) Iff.rfl (n40 E) (b107 E)
def P110 (f : ℕ → ℝ) : Prop := P103 f ∧ P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_and (r110 E) ((gt_zero (n40 E) rfl).trans (says_pos (b103 E))) (b109 E) (n40 E)
def P112 (f : ℕ → ℝ) : Prop := (f 40 < f 111)
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_if (r112 E) (n36 E) (n40 E) Iff.rfl
def P113 (f : ℕ → ℝ) : Prop := ¬P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_not (r113 E) (n36 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 114) ∧ P113 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and_not (r115 E) Iff.rfl (n40 E) (b113 E)
def P116 (f : ℕ → ℝ) : Prop := P110 f ∧ P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and (r116 E) ((gt_zero (n40 E) rfl).trans (says_pos (b110 E))) (b115 E) (n40 E)
def P118 (f : ℕ → ℝ) : Prop := (f 40 < f 117)
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_if (r118 E) (n36 E) (n40 E) Iff.rfl
def P119 (f : ℕ → ℝ) : Prop := ¬P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_not (r119 E) (n36 E) (b118 E)
def P121 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 120) ∧ P119 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and_not (r121 E) Iff.rfl (n40 E) (b119 E)
def P122 (f : ℕ → ℝ) : Prop := P116 f ∧ P121 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and (r122 E) ((gt_zero (n40 E) rfl).trans (says_pos (b116 E))) (b121 E) (n40 E)
def P124 (f : ℕ → ℝ) : Prop := (f 40 < f 123)
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_if (r124 E) (n36 E) (n40 E) Iff.rfl
def P125 (f : ℕ → ℝ) : Prop := ¬P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_not (r125 E) (n36 E) (b124 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 126) ∧ P125 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n40 E) (b125 E)
def P128 (f : ℕ → ℝ) : Prop := P122 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n40 E) rfl).trans (says_pos (b122 E))) (b127 E) (n40 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 129) ∧ P128 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n40 E) (b128 E)
def P138 (f : ℕ → ℝ) : Prop := (f 40 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n36 E) (n40 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n36 E) (b138 E)
def P140 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 134) ∧ P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and_not (r140 E) Iff.rfl (n40 E) (b139 E)
def P141 (f : ℕ → ℝ) : Prop := P130 f ∧ P140 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and (r141 E) ((gt_zero (n40 E) rfl).trans (says_pos (b130 E))) (b140 E) (n40 E)
def P147 (f : ℕ → ℝ) : Prop := (f 40 < f 146)
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_if (r147 E) (n36 E) (n40 E) Iff.rfl
def P148 (f : ℕ → ℝ) : Prop := ¬P147 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_not (r148 E) (n36 E) (b147 E)
def P149 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 144) ∧ P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and_not (r149 E) Iff.rfl (n40 E) (b148 E)
def P150 (f : ℕ → ℝ) : Prop := P141 f ∧ P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n40 E) rfl).trans (says_pos (b141 E))) (b149 E) (n40 E)
def P153 (f : ℕ → ℝ) : Prop := (f 40 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n36 E) (n40 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n36 E) (b153 E)
def P155 (f : ℕ → ℝ) : Prop := P150 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n40 E) rfl).trans (says_pos (b150 E))) (b154 E) (n40 E)
def P185 (f : ℕ → ℝ) : Prop := (f 40 < f 184)
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_if (r185 E) (n36 E) (n40 E) Iff.rfl
def P187 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 186) ∧ P185 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_and_not (r187 E) Iff.rfl (n40 E) (b185 E)
def P188 (f : ℕ → ℝ) : Prop := ¬(f 40 < f 7) ∧ P187 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and_not (r188 E) Iff.rfl (n40 E) (b187 E)
def P189 (f : ℕ → ℝ) : Prop := P188 f ∧ P155 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_and (r189 E) ((gt_zero (n40 E) rfl).trans (says_pos (b188 E))) (b155 E) (n40 E)
def P212 (f : ℕ → ℝ) : Prop := ¬P189 f
theorem b212 (E : Eqs s u f) : Says (f 212) (P212 f) := says_unless (r212 E) (n40 E) (n36 E) ((gt_zero (n40 E) rfl).trans (says_pos (b189 E)))
theorem g0 (E : Eqs s u f) : ¬(f 40 < f 39) ↔ ((-2:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r39 E) (n38 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 40 < f 43) ↔ ((s 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r43 E) (l0 E) (n37 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g2 (E : Eqs s u f) : ¬(f 40 < f 45) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((neg_of (r45 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 40 < f 49) ↔ ((s 1) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r49 E) (l1 E) (n48 E))))
theorem g4 (E : Eqs s u f) : ¬(f 40 < f 54) ↔ ((-8:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r54 E) (n53 E) (l2 E))))
theorem g5 (E : Eqs s u f) : ¬(f 40 < f 57) ↔ ((s 2) ≤ (8:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r57 E) (l2 E) (n52 E))))
theorem g6 (E : Eqs s u f) : ¬(f 40 < f 123) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((neg_of (r123 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 40 < f 126) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r126 E) (l3 E) (n36 E))))
theorem g8 (E : Eqs s u f) : ¬(f 40 < f 61) ↔ ((1/20:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r61 E) (n60 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 40 < f 65) ↔ ((u 0) ≤ (10:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r65 E) (l8 E) (n64 E))))
theorem g10 (E : Eqs s u f) : ¬(f 40 < f 68) ↔ ((1:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r68 E) (n36 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 40 < f 72) ↔ ((u 1) ≤ (300:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r72 E) (l9 E) (n71 E))))
theorem g12 (E : Eqs s u f) : ¬(f 40 < f 75) ↔ ((1/20:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r75 E) (n60 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 40 < f 79) ↔ ((u 2) ≤ (9/10:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r79 E) (l10 E) (n78 E))))
theorem g14 (E : Eqs s u f) : ¬(f 40 < f 82) ↔ ((1/2:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r82 E) (n19 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 40 < f 86) ↔ ((u 3) ≤ (200:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r86 E) (l11 E) (n85 E))))
theorem g16 (E : Eqs s u f) : ¬(f 40 < f 90) ↔ ((1/1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r90 E) (n89 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 40 < f 93) ↔ ((u 4) ≤ (2:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r93 E) (l12 E) (n37 E))))
theorem g18 (E : Eqs s u f) : ¬(f 40 < f 97) ↔ ((1/50:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r97 E) (n96 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 40 < f 101) ↔ ((u 5) ≤ (50:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r101 E) (l13 E) (n100 E))))
theorem g20 (E : Eqs s u f) : ¬(f 40 < f 105) ↔ ((1/100000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r105 E) (n104 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 40 < f 108) ↔ ((u 6) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r108 E) (l14 E) (n60 E))))
theorem g22 (E : Eqs s u f) : ¬(f 40 < f 111) ↔ ((0:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((neg_of (r111 E) (l15 E)).trans (e0 (u 7)))))
theorem g23 (E : Eqs s u f) : ¬(f 40 < f 114) ↔ ((u 7) ≤ (300:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r114 E) (l15 E) (n71 E))))
theorem g24 (E : Eqs s u f) : ¬(f 40 < f 117) ↔ ((-8:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r117 E) (n53 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 40 < f 120) ↔ ((u 8) ≤ (8:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r120 E) (l16 E) (n52 E))))
theorem g26 (E : Eqs s u f) : ¬(f 40 < f 186) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((neg_of (r186 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 40 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem g28 (E : Eqs s u f) : ¬(f 40 < f 129) ↔ ((u 6) ≤ (u 5)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r129 E) (l14 E) (l13 E))))
theorem e2 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t17 (E : Eqs s u f) : f 17 = (c3 s u) := ((mul_of (r17 E) (l9 E) (l10 E)).trans (e2 (u 1) (u 2)))
theorem t21 (E : Eqs s u f) : f 21 = (c0 s u) := (sub_of (r21 E) (l16 E) (l2 E))
theorem e3 (x0 x1 : ℝ) : ((x0 * (1/2:ℝ)) * (x1 * x1)) = (((1/2:ℝ) * x0) * (x1 ^ 2)) := by field_identity
theorem t23 (E : Eqs s u f) : f 23 = (c4 s u) := ((mul_of (r23 E) (mul_of (r20 E) (l12 E) (n19 E)) (mul_of (r22 E) (t21 E) (t21 E))).trans (e3 (u 4) (c0 s u)))
theorem e4 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((((x0 - x1) - x2) - (x3 * x4)) * ((x5 + (x4 * x6))⁻¹)) = ((((x0 - x1) - x2) - (x4 * x3)) / (x5 + (x6 * x4))) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c5 s u) := ((mul_of (r30 E) (sub_of (r26 E) (sub_of (r24 E) (sub_of (r18 E) (l15 E) (t17 E)) (t23 E)) (mul_of (r25 E) (l1 E) (l11 E))) (rcp_of (r29 E) (add_of (r28 E) (l8 E) (mul_of (r27 E) (l11 E) (l14 E))))).trans (e4 (u 7) (c3 s u) (c4 s u) (s 1) (u 3) (u 0) (u 6)))
theorem e5 (x0 x1 : ℝ) : ((x0 * (x1 * (-4:ℝ))) - (3/2:ℝ)) = ((((-(4:ℝ)) * x1) * x0) - (3/2:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 40 < f 134) ↔ ((((-(4:ℝ)) * (u 6)) * (c5 s u)) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((sub_of (r134 E) (mul_of (r133 E) (t30 E) (mul_of (r132 E) (l14 E) (n131 E))) (n48 E)).trans (e5 (c5 s u) (u 6)))))
theorem e6 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - x2) = (((-x1) * x0) - x2) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 40 < f 137) ↔ (((-(u 6)) * (c5 s u)) ≤ (s 1)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((sub_of (r137 E) (mul_of (r136 E) (t30 E) (neg_of (r135 E) (l14 E))) (l1 E)).trans (e6 (c5 s u) (u 6) (s 1)))))
theorem e7 (x0 x1 : ℝ) : ((x0 * (x1 * (4:ℝ))) - (3/2:ℝ)) = ((((4:ℝ) * x1) * x0) - (3/2:ℝ)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 40 < f 144) ↔ ((((4:ℝ) * (u 6)) * (c5 s u)) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff ((sub_of (r144 E) (mul_of (r143 E) (t30 E) (mul_of (r142 E) (l14 E) (n35 E))) (n48 E)).trans (e7 (c5 s u) (u 6)))))
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c5 s u))
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (mul_of (r31 E) (l14 E) (t30 E))
theorem g32 (E : Eqs s u f) : ¬(f 40 < f 146) ↔ (((u 6) * (c5 s u)) ≤ ((3/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r146 E) (t31 E) (sub_of (r145 E) (n48 E) (l1 E)))))
theorem t32 (E : Eqs s u f) : f 32 = (c6 s u) := (add_of (r32 E) (l1 E) (t31 E))
noncomputable def p33 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c6 s u))
theorem t33 (E : Eqs s u f) : f 33 = (p33 s u) := (mul_of (r33 E) (l14 E) (t32 E))
theorem g33 (E : Eqs s u f) : ¬(f 40 < f 152) ↔ (((u 6) * (c7 s u)) ≤ ((2:ℝ) - (s 0))) := ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r152 E) (t33 E) (sub_of (r151 E) (n37 E) (l0 E)))))
theorem m156 (E : Eqs s u f) (h : Valid s u) : f 156 ≤ (2:ℝ) := abs_le_of (r156 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m157 (E : Eqs s u f) (h : Valid s u) : f 157 ≤ (3/2:ℝ) := abs_le_of (r157 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m158 (E : Eqs s u f) (h : Valid s u) : f 158 ≤ (7/2:ℝ) := add_bound (r158 E) (m156 E h) (m157 E h) (by norm_num)
theorem m159 (E : Eqs s u f) (h : Valid s u) : f 159 ≤ (8:ℝ) := abs_le_of (r159 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m160 (E : Eqs s u f) (h : Valid s u) : f 160 ≤ (23/2:ℝ) := add_bound (r160 E) (m158 E h) (m159 E h) (by norm_num)
theorem m161 (E : Eqs s u f) (h : Valid s u) : f 161 ≤ (1:ℝ) := abs_le_of (r161 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m162 (E : Eqs s u f) (h : Valid s u) : f 162 ≤ (25/2:ℝ) := add_bound (r162 E) (m160 E h) (m161 E h) (by norm_num)
theorem m163 (E : Eqs s u f) (h : Valid s u) : f 163 ≤ (0:ℝ) := abs_le_of (r163 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m164 (E : Eqs s u f) (h : Valid s u) : f 164 ≤ (25/2:ℝ) := add_bound (r164 E) (m162 E h) (m163 E h) (by norm_num)
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (10:ℝ) := abs_le_of (r165 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (45/2:ℝ) := add_bound (r166 E) (m164 E h) (m165 E h) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (300:ℝ) := abs_le_of (r167 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (645/2:ℝ) := add_bound (r168 E) (m166 E h) (m167 E h) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (9/10:ℝ) := abs_le_of (r169 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (1617/5:ℝ) := add_bound (r170 E) (m168 E h) (m169 E h) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (200:ℝ) := abs_le_of (r171 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (2617/5:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (2:ℝ) := abs_le_of (r173 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (2627/5:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (50:ℝ) := abs_le_of (r175 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (2877/5:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (1/20:ℝ) := abs_le_of (r177 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (11509/20:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (300:ℝ) := abs_le_of (r179 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (17509/20:ℝ) := add_bound (r180 E) (m178 E h) (m179 E h) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (8:ℝ) := abs_le_of (r181 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (17669/20:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P189 f) : Valid s u := by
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
  have q64 := q11.1
  have q65 := q11.2
  have q66 := q9.1
  have q67 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q39) (And.intro ((g1 E).1 q38) (And.intro ((g2 E).1 q41) (And.intro ((g3 E).1 q40) (And.intro ((g4 E).1 q43) (And.intro ((g5 E).1 q42) (And.intro ((g6 E).1 q63) ((g7 E).1 q62)))))))) (And.intro (And.intro ((g8 E).1 q45) (And.intro ((g9 E).1 q44) (And.intro ((g10 E).1 q47) (And.intro ((g11 E).1 q46) (And.intro ((g12 E).1 q49) (And.intro ((g13 E).1 q48) (And.intro ((g14 E).1 q51) ((g15 E).1 q50)))))))) (And.intro (And.intro ((g16 E).1 q53) (And.intro ((g17 E).1 q52) (And.intro ((g18 E).1 q55) (And.intro ((g19 E).1 q54) (And.intro ((g20 E).1 q57) (And.intro ((g21 E).1 q56) (And.intro ((g22 E).1 q59) ((g23 E).1 q58)))))))) (And.intro ((g24 E).1 q61) ((g25 E).1 q60))))) (And.intro ((g26 E).1 q4) (And.intro ((g27 E).1 q2) (And.intro ((g28 E).1 q12) (And.intro ((g29 E).1 q64) (And.intro ((g30 E).1 q65) (And.intro ((g31 E).1 q66) (And.intro ((g32 E).1 q67) ((g33 E).1 q7)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P189 f := by
  have v44 : P44 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v50 : P50 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v51 : P51 f := And.intro v44 v50
  have v58 : P58 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v59 : P59 f := And.intro v51 v58
  have v66 : P66 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v67 : P67 f := And.intro v59 v66
  have v73 : P73 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v74 : P74 f := And.intro v67 v73
  have v80 : P80 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v81 : P81 f := And.intro v74 v80
  have v87 : P87 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v88 : P88 f := And.intro v81 v87
  have v94 : P94 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v95 : P95 f := And.intro v88 v94
  have v102 : P102 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v103 : P103 f := And.intro v95 v102
  have v109 : P109 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v110 : P110 f := And.intro v103 v109
  have v115 : P115 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v116 : P116 f := And.intro v110 v115
  have v121 : P121 f := And.intro ((g25 E).2 h.1.2.2.2.2) ((g24 E).2 h.1.2.2.2.1)
  have v122 : P122 f := And.intro v116 v121
  have v127 : P127 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v128 : P128 f := And.intro v122 v127
  have v130 : P130 f := And.intro ((g28 E).2 h.2.2.2.1) v128
  have v140 : P140 f := And.intro ((g29 E).2 h.2.2.2.2.1) ((g30 E).2 h.2.2.2.2.2.1)
  have v141 : P141 f := And.intro v130 v140
  have v149 : P149 f := And.intro ((g31 E).2 h.2.2.2.2.2.2.1) ((g32 E).2 h.2.2.2.2.2.2.2.1)
  have v150 : P150 f := And.intro v141 v149
  have v155 : P155 f := And.intro v150 ((g33 E).2 h.2.2.2.2.2.2.2.2)
  have v187 : P187 f := And.intro ((g26 E).2 h.2.1) ((gt_zero (n40 E) rfl).2 (fits (r184 E) (n183 E) (m182 E h) (by norm_num)))
  have v188 : P188 f := And.intro ((g27 E).2 h.2.2.1) v187
  have v189 : P189 f := And.intro v188 v155
  exact v189
theorem valid (E : Eqs s u f) : f 40 < f 189 ↔ Valid s u :=
  ((gt_zero (n40 E) rfl).trans (says_pos (b189 E))).trans ⟨back E, forth E⟩
theorem t34 (E : Eqs s u f) : f 34 = (c8 s u) := (add_of (r34 E) (l0 E) (t33 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 190 = (c8 s u) := (pick_yes (r190 E) (valid E) h).trans (t34 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 190 = (s 0) := (pick_no (r190 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 191 = (c9 s u) := (pick_yes (r191 E) (valid E) h).trans (t32 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 191 = (s 1) := (pick_no (r191 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e8 (x0 x1 x2 : ℝ) : (x0 * ((x1 + x2)⁻¹)) = (x0 / (x1 + x2)) := by field_identity
theorem t194 (E : Eqs s u f) : f 194 = (c1 s u) := ((mul_of (r194 E) (t21 E) (rcp_of (r193 E) (add_of (r192 E) (l13 E) (l14 E)))).trans (e8 (c0 s u) (u 5) (u 6)))
theorem t196 (E : Eqs s u f) : f 196 = (c2 s u) := (add_of (r196 E) (l2 E) (mul_of (r195 E) (l14 E) (t194 E)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 197 = (c10 s u) := (pick_yes (r197 E) (valid E) h).trans (t196 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 197 = (s 2) := (pick_no (r197 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t198 (E : Eqs s u f) : f 198 = (abs (c10 s u)) := (abs_of (r198 E) (t196 E))
theorem t200 (E : Eqs s u f) : f 200 = (c14 s u) := (unless_of (r200 E) ((not_congr (gt_zero (n40 E) rfl)).trans (le_iff (sub_of (r199 E) (n35 E) (t198 E)))) (l3 E) (n36 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 201 = (c14 s u) := (pick_yes (r201 E) (valid E) h).trans (t200 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 201 = (s 3) := (pick_no (r201 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p203 (s u : ℕ → ℝ) : ℝ := ((u 3) * (c6 s u))
theorem t203 (E : Eqs s u f) : f 203 = (p203 s u) := (mul_of (r203 E) (l11 E) (t32 E))
theorem t204 (E : Eqs s u f) : f 204 = (c11 s u) := (add_of (r204 E) (add_of (r202 E) (t17 E) (t23 E)) (t203 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 205 = (c11 s u) := (pick_yes (r205 E) (valid E) h).trans (t204 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 205 = (s 4) := (pick_no (r205 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t207 (E : Eqs s u f) : f 207 = (c12 s u) := (mul_of (r207 E) (l12 E) (sub_of (r206 E) (l16 E) (t196 E)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 208 = (c12 s u) := (pick_yes (r208 E) (valid E) h).trans (t207 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 208 = (s 5) := (pick_no (r208 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e9 (x0 x1 x2 : ℝ) : (x0 * (x1 + (x2 * x0))) = ((x1 + (x2 * x0)) * x0) := by field_identity
theorem t210 (E : Eqs s u f) : f 210 = (c13 s u) := ((mul_of (r210 E) (t32 E) (add_of (r209 E) (t17 E) (t203 E))).trans (e9 (c6 s u) (c3 s u) (u 3)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 211 = (c13 s u) := (pick_yes (r211 E) (valid E) h).trans (t210 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 211 = (s 6) := (pick_no (r211 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 212 = (0:ℝ) := (pick_yes (r212 E) (valid E) h).trans (n40 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 212 = (1:ℝ) := (pick_no (r212 E) (valid E) h).trans (n36 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 408091565029575586637111258611961279621362181004434761710584070144 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 2824789937450037143937562777284798002242301485340483728271343616 k = true → prog.defR s u k := closed_sound (C := 2824789937450037143937562777284798002242301485340483728271343616) (K := []) (N := [28, 192]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l11 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1))))) (And.intro (ne_of (add_of (r192 (eqs s u)) (l13 (eqs s u)) (l14 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1)))) trivial)) trivial
theorem d141 (s u : ℕ → ℝ) : prog.defR s u 141 := (defR_ite (k := 124) (c := .gt) (a := 130) (b := 40) (x := 140) (y := 40) wf (by decide +kernel) (by decide +kernel) (dU s u 130 (by decide +kernel) (by decide +kernel)) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 2784870890880960384984257787504236397723648) (K := []) (N := [28]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l11 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b130 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b130 (eqs s u)))).1 t0).2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b130 (eqs s u)))).1 t0).2.1.1.1.2.2)))))) trivial) trivial 140 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 40 (by decide +kernel) (by decide +kernel))))
theorem d150 (s u : ℕ → ℝ) : prog.defR s u 150 := (defR_ite (k := 133) (c := .gt) (a := 141) (b := 40) (x := 149) (y := 40) wf (by decide +kernel) (by decide +kernel) (d141 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1421672506406327225272902039881615727868641280) (K := []) (N := [28]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l11 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b141 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b141 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b141 (eqs s u)))).1 t0).1.2.1.1.1.2.2)))))) trivial) trivial 149 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 40 (by decide +kernel) (by decide +kernel))))
theorem d155 (s u : ℕ → ℝ) : prog.defR s u 155 := (defR_ite (k := 138) (c := .gt) (a := 150) (b := 40) (x := 154) (y := 40) wf (by decide +kernel) (by decide +kernel) (d150 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 42817430781178796431748579083484855414332194816) (K := []) (N := [28]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l11 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n40 (eqs s u)) rfl).trans (says_pos (b150 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2)))))) trivial) trivial 154 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 40 (by decide +kernel) (by decide +kernel))))
theorem d189 (s u : ℕ → ℝ) : prog.defR s u 189 := (defR_ite (k := 172) (c := .gt) (a := 188) (b := 40) (x := 155) (y := 40) wf (by decide +kernel) (by decide +kernel) (dU s u 188 (by decide +kernel) (by decide +kernel)) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t0 => (d155 s u)) (fun t0 => (dU s u 40 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 34 := dV h 34 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 173) (c := .gt) (a := 189) (b := 40) (x := 34) (y := 0) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 32 := dV h 32 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 174) (c := .gt) (a := 189) (b := 40) (x := 32) (y := 1) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 196 := dV h 196 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 180) (c := .gt) (a := 189) (b := 40) (x := 196) (y := 2) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 200 := dV h 200 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 184) (c := .gt) (a := 189) (b := 40) (x := 200) (y := 3) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 204 := dV h 204 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 188) (c := .gt) (a := 189) (b := 40) (x := 204) (y := 4) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 207 := dV h 207 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 191) (c := .gt) (a := 189) (b := 40) (x := 207) (y := 5) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 210 := dV h 210 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 194) (c := .gt) (a := 189) (b := 40) (x := 210) (y := 6) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 40 := dV h 40 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 195) (c := .gt) (a := 189) (b := 40) (x := 40) (y := 36) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 40 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 36 (by decide +kernel) (by decide +kernel)))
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
