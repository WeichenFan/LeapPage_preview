import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract dusty_fingertip_grip_loss, SHA-256 646cc88bb492ae47eb1b91da33f8d4983640c34386ccdc4a53abb12cc19f4208. `s j` are the states, `u k` the inputs:
(s 0) z_slip
(s 1) v_slip
(s 2) c_dust
(s 3) part_slipped
(s 4) F_grip_lim
(s 5) F_fric
(s 6) P_diss
(s 7) invalid
(u 0) m_obj
(u 1) mu_clean
(u 2) mu_dust
(u 3) k_wipe
(u 4) b_pad
(u 5) c_stick
(u 6) dt
(u 7) F_clamp
(u 8) F_load
-/

/-- mu_val -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) - (((u 1) - (u 2)) * (s 2)))
/-- Fg_lim -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((c0 s u) * (u 7))
/-- R_imp -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + ((u 6) * (u 8)))
/-- F_st -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 5) * (c2 s u)) / ((u 0) + ((u 6) * ((u 4) + (u 5)))))
/-- Ff_val -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (min (c1 s u) (max (-(c1 s u)) (c3 s u)))
/-- r_v -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((((u 8) - (c4 s u)) - ((u 4) * (s 1))) / ((u 0) + ((u 6) * (u 4))))
/-- v_next -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 6) * (c5 s u)))
/-- r_z -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- r_c -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((((-(u 3)) * (abs (c6 s u))) * (s 2)) / ((1:ℝ) + (((u 6) * (u 3)) * (abs (c6 s u)))))
/-- next.z_slip -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 6) * (c7 s u)))
/-- next.v_slip -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 6) * (c5 s u)))
/-- next.c_dust -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 6) * (c8 s u)))
/-- next.F_grip_lim -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- next.F_fric -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.P_diss -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (((c4 s u) * (c6 s u)) + ((u 4) * ((c6 s u) ^ 2)))
/-- next.part_slipped -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (sel ((1/50:ℝ) ≤ (abs (c9 s u))) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-3/20:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/20:ℝ)) ∧ ((-3/2:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (3/2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (50:ℝ)) ∧ ((3/10:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (11/10:ℝ)) ∧ ((3/20:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (9/10:ℝ)) ∧ ((1/10:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (40:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/2:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (250:ℝ)) ∧ ((500:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (100000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/20:ℝ)) ∧ ((5:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (650:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((-650:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (650:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((u 2) ≤ (u 1)) ∧ ((((((u 6) ^ 2) * (u 3)) * ((u 1) - (u 2))) * (u 7)) ≤ ((u 0) + ((u 6) * (u 4)))) ∧ (((-3/2:ℝ) - (s 1)) ≤ ((u 6) * (c5 s u))) ∧ (((u 6) * (c5 s u)) ≤ ((3/2:ℝ) - (s 1))) ∧ (((-3/20:ℝ) - (s 0)) ≤ ((u 6) * (c7 s u))) ∧ (((u 6) * (c7 s u)) ≤ ((3/20:ℝ) - (s 0)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c9 s u), (c10 s u), (c11 s u), (c15 s u), (c12 s u), (c13 s u), (c14 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 9, [
    .bin .sub 9 10,
    .bin .mul 2 17,
    .bin .sub 9 18,
    .bin .mul 15 19,
    .una .neg 20,
    .bin .mul 1 8,
    .bin .mul 14 16,
    .bin .add 22 23,
    .bin .mul 13 24,
    .bin .add 12 13,
    .bin .mul 14 26,
    .bin .add 8 27,
    .una .rcp 28,
    .bin .mul 25 29,
    .bin .sub 21 30,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 31 32 21 30,
    .bin .sub 20 33,
    .ite .gt 34 32 33 20,
    .bin .sub 16 35,
    .bin .mul 1 12,
    .bin .sub 36 37,
    .bin .mul 12 14,
    .bin .add 8 39,
    .una .rcp 40,
    .bin .mul 38 41,
    .bin .mul 14 42,
    .bin .add 1 43,
    .bin .mul 14 44,
    .bin .add 0 45,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fc3333333333333 (3) 20,
    .lit 0xbfc3333333333333 (-3) 20,
    .bin .sub 49 0,
    .ite .gt 50 32 47 32,
    .bin .sub 47 51,
    .bin .sub 0 48,
    .ite .gt 53 32 32 52,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0xbff8000000000000 (-3) 2,
    .bin .sub 56 1,
    .ite .gt 57 32 47 32,
    .bin .sub 47 58,
    .bin .sub 1 55,
    .ite .gt 60 32 32 59,
    .ite .gt 54 32 61 32,
    .una .neg 2,
    .ite .gt 63 32 47 32,
    .bin .sub 47 64,
    .bin .sub 2 47,
    .ite .gt 66 32 32 65,
    .ite .gt 62 32 67 32,
    .una .neg 3,
    .ite .gt 69 32 47 32,
    .bin .sub 47 70,
    .bin .sub 3 47,
    .ite .gt 72 32 32 71,
    .ite .gt 68 32 73 32,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 75 8,
    .ite .gt 76 32 47 32,
    .bin .sub 47 77,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 8 79,
    .ite .gt 80 32 32 78,
    .ite .gt 74 32 81 32,
    .lit 0x3fd3333333333333 (3) 10,
    .bin .sub 83 9,
    .ite .gt 84 32 47 32,
    .bin .sub 47 85,
    .lit 0x3ff199999999999a (11) 10,
    .bin .sub 9 87,
    .ite .gt 88 32 32 86,
    .ite .gt 82 32 89 32,
    .bin .sub 48 10,
    .ite .gt 91 32 47 32,
    .bin .sub 47 92,
    .lit 0x3feccccccccccccd (9) 10,
    .bin .sub 10 94,
    .ite .gt 95 32 32 93,
    .ite .gt 90 32 96 32,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 98 11,
    .ite .gt 99 32 47 32,
    .bin .sub 47 100,
    .lit 0x4044000000000000 (40) 1,
    .bin .sub 11 102,
    .ite .gt 103 32 32 101,
    .ite .gt 97 32 104 32,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 106 12,
    .ite .gt 107 32 47 32,
    .bin .sub 47 108,
    .lit 0x406f400000000000 (250) 1,
    .bin .sub 12 110,
    .ite .gt 111 32 32 109,
    .ite .gt 105 32 112 32,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 114 13,
    .ite .gt 115 32 47 32,
    .bin .sub 47 116,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 13 118,
    .ite .gt 119 32 32 117,
    .ite .gt 113 32 120 32,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 122 14,
    .ite .gt 123 32 47 32,
    .bin .sub 47 124,
    .bin .sub 14 75,
    .ite .gt 126 32 32 125,
    .ite .gt 121 32 127 32,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 129 15,
    .ite .gt 130 32 47 32,
    .bin .sub 47 131,
    .lit 0x4084500000000000 (650) 1,
    .bin .sub 15 133,
    .ite .gt 134 32 32 132,
    .ite .gt 128 32 135 32,
    .lit 0xc084500000000000 (-650) 1,
    .bin .sub 137 16,
    .ite .gt 138 32 47 32,
    .bin .sub 47 139,
    .bin .sub 16 133,
    .ite .gt 141 32 32 140,
    .ite .gt 136 32 142 32,
    .bin .sub 10 9,
    .ite .gt 144 32 32 143,
    .bin .mul 14 14,
    .bin .mul 11 146,
    .bin .mul 17 147,
    .bin .mul 15 148,
    .bin .sub 149 40,
    .ite .gt 150 32 32 145,
    .bin .sub 57 43,
    .ite .gt 152 32 47 32,
    .bin .sub 47 153,
    .ite .gt 151 32 154 32,
    .bin .sub 55 1,
    .bin .sub 43 156,
    .ite .gt 157 32 47 32,
    .bin .sub 47 158,
    .ite .gt 155 32 159 32,
    .bin .sub 50 45,
    .ite .gt 161 32 47 32,
    .bin .sub 47 162,
    .ite .gt 160 32 163 32,
    .bin .sub 48 0,
    .bin .sub 45 165,
    .ite .gt 166 32 47 32,
    .bin .sub 47 167,
    .ite .gt 164 32 168 32,
    .una .abs 0,
    .una .abs 1,
    .bin .add 170 171,
    .una .abs 2,
    .bin .add 172 173,
    .una .abs 3,
    .bin .add 174 175,
    .una .abs 7,
    .bin .add 176 177,
    .una .abs 8,
    .bin .add 178 179,
    .una .abs 9,
    .bin .add 180 181,
    .una .abs 10,
    .bin .add 182 183,
    .una .abs 11,
    .bin .add 184 185,
    .una .abs 12,
    .bin .add 186 187,
    .una .abs 13,
    .bin .add 188 189,
    .una .abs 14,
    .bin .add 190 191,
    .una .abs 15,
    .bin .add 192 193,
    .una .abs 16,
    .bin .add 194 195,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 197 196,
    .ite .gt 198 32 47 32,
    .una .neg 7,
    .ite .gt 200 32 32 199,
    .ite .gt 7 32 32 201,
    .ite .gt 202 32 169 32,
    .ite .gt 203 32 46 0,
    .ite .gt 203 32 44 1,
    .una .neg 11,
    .una .abs 44,
    .bin .mul 206 207,
    .bin .mul 2 208,
    .bin .mul 11 14,
    .bin .mul 207 210,
    .bin .add 47 211,
    .una .rcp 212,
    .bin .mul 209 213,
    .bin .mul 14 214,
    .bin .add 2 215,
    .ite .gt 203 32 216 2,
    .lit 0x3f947ae147ae147b (1) 50,
    .una .abs 46,
    .bin .sub 218 219,
    .ite .gt 220 32 3 47,
    .ite .gt 203 32 221 3,
    .ite .gt 203 32 20 4,
    .ite .gt 203 32 35 5,
    .bin .mul 35 44,
    .bin .mul 44 44,
    .bin .mul 12 226,
    .bin .add 225 227,
    .ite .gt 203 32 228 6,
    .ite .gt 203 32 32 47,
    .lit 0xbfc3333333333333 (-5404319552844595) 36028797018963968,
    .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984,
    .lit 0x3ff199999999999a (2476979795053773) 2251799813685248,
    .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [204, 205, 217, 222, 223, 224, 229, 230], [⟨.ge, 0, 231⟩, ⟨.le, 0, 232⟩, ⟨.ge, 1, 56⟩, ⟨.le, 1, 55⟩, ⟨.ge, 2, 32⟩, ⟨.le, 2, 47⟩, ⟨.ge, 3, 32⟩, ⟨.le, 3, 47⟩, ⟨.ge, 7, 32⟩, ⟨.le, 7, 32⟩, ⟨.ge, 8, 233⟩, ⟨.le, 8, 79⟩, ⟨.ge, 9, 234⟩, ⟨.le, 9, 235⟩, ⟨.ge, 10, 232⟩, ⟨.le, 10, 236⟩, ⟨.ge, 11, 237⟩, ⟨.le, 11, 102⟩, ⟨.ge, 12, 106⟩, ⟨.le, 12, 110⟩, ⟨.ge, 13, 114⟩, ⟨.le, 13, 118⟩, ⟨.ge, 14, 238⟩, ⟨.le, 14, 233⟩, ⟨.ge, 15, 129⟩, ⟨.le, 15, 133⟩, ⟨.ge, 16, 137⟩, ⟨.le, 16, 133⟩]⟩

def B0 : List Node := [.bin .sub 9 10, .bin .mul 2 17, .bin .sub 9 18, .bin .mul 15 19, .una .neg 20, .bin .mul 1 8, .bin .mul 14 16, .bin .add 22 23, .bin .mul 13 24, .bin .add 12 13, .bin .mul 14 26, .bin .add 8 27, .una .rcp 28, .bin .mul 25 29, .bin .sub 21 30, .lit 0x0000000000000000 (0) 1, .ite .gt 31 32 21 30, .bin .sub 20 33, .ite .gt 34 32 33 20, .bin .sub 16 35, .bin .mul 1 12, .bin .sub 36 37, .bin .mul 12 14, .bin .add 8 39, .una .rcp 40]
def B1 : List Node := [.bin .mul 38 41, .bin .mul 14 42, .bin .add 1 43, .bin .mul 14 44, .bin .add 0 45, .lit 0x3ff0000000000000 (1) 1, .lit 0x3fc3333333333333 (3) 20, .lit 0xbfc3333333333333 (-3) 20, .bin .sub 49 0, .ite .gt 50 32 47 32, .bin .sub 47 51, .bin .sub 0 48, .ite .gt 53 32 32 52, .lit 0x3ff8000000000000 (3) 2, .lit 0xbff8000000000000 (-3) 2, .bin .sub 56 1, .ite .gt 57 32 47 32, .bin .sub 47 58, .bin .sub 1 55, .ite .gt 60 32 32 59, .ite .gt 54 32 61 32, .una .neg 2, .ite .gt 63 32 47 32, .bin .sub 47 64, .bin .sub 2 47]
def B2 : List Node := [.ite .gt 66 32 32 65, .ite .gt 62 32 67 32, .una .neg 3, .ite .gt 69 32 47 32, .bin .sub 47 70, .bin .sub 3 47, .ite .gt 72 32 32 71, .ite .gt 68 32 73 32, .lit 0x3fa999999999999a (1) 20, .bin .sub 75 8, .ite .gt 76 32 47 32, .bin .sub 47 77, .lit 0x4049000000000000 (50) 1, .bin .sub 8 79, .ite .gt 80 32 32 78, .ite .gt 74 32 81 32, .lit 0x3fd3333333333333 (3) 10, .bin .sub 83 9, .ite .gt 84 32 47 32, .bin .sub 47 85, .lit 0x3ff199999999999a (11) 10, .bin .sub 9 87, .ite .gt 88 32 32 86, .ite .gt 82 32 89 32, .bin .sub 48 10]
def B3 : List Node := [.ite .gt 91 32 47 32, .bin .sub 47 92, .lit 0x3feccccccccccccd (9) 10, .bin .sub 10 94, .ite .gt 95 32 32 93, .ite .gt 90 32 96 32, .lit 0x3fb999999999999a (1) 10, .bin .sub 98 11, .ite .gt 99 32 47 32, .bin .sub 47 100, .lit 0x4044000000000000 (40) 1, .bin .sub 11 102, .ite .gt 103 32 32 101, .ite .gt 97 32 104 32, .lit 0x3fe0000000000000 (1) 2, .bin .sub 106 12, .ite .gt 107 32 47 32, .bin .sub 47 108, .lit 0x406f400000000000 (250) 1, .bin .sub 12 110, .ite .gt 111 32 32 109, .ite .gt 105 32 112 32, .lit 0x407f400000000000 (500) 1, .bin .sub 114 13, .ite .gt 115 32 47 32]
def B4 : List Node := [.bin .sub 47 116, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 13 118, .ite .gt 119 32 32 117, .ite .gt 113 32 120 32, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 122 14, .ite .gt 123 32 47 32, .bin .sub 47 124, .bin .sub 14 75, .ite .gt 126 32 32 125, .ite .gt 121 32 127 32, .lit 0x4014000000000000 (5) 1, .bin .sub 129 15, .ite .gt 130 32 47 32, .bin .sub 47 131, .lit 0x4084500000000000 (650) 1, .bin .sub 15 133, .ite .gt 134 32 32 132, .ite .gt 128 32 135 32, .lit 0xc084500000000000 (-650) 1, .bin .sub 137 16, .ite .gt 138 32 47 32, .bin .sub 47 139, .bin .sub 16 133]
def B5 : List Node := [.ite .gt 141 32 32 140, .ite .gt 136 32 142 32, .bin .sub 10 9, .ite .gt 144 32 32 143, .bin .mul 14 14, .bin .mul 11 146, .bin .mul 17 147, .bin .mul 15 148, .bin .sub 149 40, .ite .gt 150 32 32 145, .bin .sub 57 43, .ite .gt 152 32 47 32, .bin .sub 47 153, .ite .gt 151 32 154 32, .bin .sub 55 1, .bin .sub 43 156, .ite .gt 157 32 47 32, .bin .sub 47 158, .ite .gt 155 32 159 32, .bin .sub 50 45, .ite .gt 161 32 47 32, .bin .sub 47 162, .ite .gt 160 32 163 32, .bin .sub 48 0, .bin .sub 45 165]
def B6 : List Node := [.ite .gt 166 32 47 32, .bin .sub 47 167, .ite .gt 164 32 168 32, .una .abs 0, .una .abs 1, .bin .add 170 171, .una .abs 2, .bin .add 172 173, .una .abs 3, .bin .add 174 175, .una .abs 7, .bin .add 176 177, .una .abs 8, .bin .add 178 179, .una .abs 9, .bin .add 180 181, .una .abs 10, .bin .add 182 183, .una .abs 11, .bin .add 184 185, .una .abs 12, .bin .add 186 187, .una .abs 13, .bin .add 188 189, .una .abs 14]
def B7 : List Node := [.bin .add 190 191, .una .abs 15, .bin .add 192 193, .una .abs 16, .bin .add 194 195, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 197 196, .ite .gt 198 32 47 32, .una .neg 7, .ite .gt 200 32 32 199, .ite .gt 7 32 32 201, .ite .gt 202 32 169 32, .ite .gt 203 32 46 0, .ite .gt 203 32 44 1, .una .neg 11, .una .abs 44, .bin .mul 206 207, .bin .mul 2 208, .bin .mul 11 14, .bin .mul 207 210, .bin .add 47 211, .una .rcp 212, .bin .mul 209 213, .bin .mul 14 214, .bin .add 2 215]
def B8 : List Node := [.ite .gt 203 32 216 2, .lit 0x3f947ae147ae147b (1) 50, .una .abs 46, .bin .sub 218 219, .ite .gt 220 32 3 47, .ite .gt 203 32 221 3, .ite .gt 203 32 20 4, .ite .gt 203 32 35 5, .bin .mul 35 44, .bin .mul 44 44, .bin .mul 12 226, .bin .add 225 227, .ite .gt 203 32 228 6, .ite .gt 203 32 32 47, .lit 0xbfc3333333333333 (-5404319552844595) 36028797018963968, .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fd3333333333333 (5404319552844595) 18014398509481984, .lit 0x3ff199999999999a (2476979795053773) 2251799813685248, .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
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
theorem S0 (E : Eqs s u f) : f 17 = f 9 - f 10 ∧ f 18 = f 2 * f 17 ∧ f 19 = f 9 - f 18 ∧ f 20 = f 15 * f 19 ∧ f 21 = -f 20 ∧ f 22 = f 1 * f 8 ∧ f 23 = f 14 * f 16 ∧ f 24 = f 22 + f 23 ∧ f 25 = f 13 * f 24 ∧ f 26 = f 12 + f 13 ∧ f 27 = f 14 * f 26 ∧ f 28 = f 8 + f 27 ∧ f 29 = (f 28)⁻¹ ∧ f 30 = f 25 * f 29 ∧ f 31 = f 21 - f 30 ∧ f 32 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 33 = sel (f 32 < f 31) (f 21) (f 30) ∧ f 34 = f 20 - f 33 ∧ f 35 = sel (f 32 < f 34) (f 33) (f 20) ∧ f 36 = f 16 - f 35 ∧ f 37 = f 1 * f 12 ∧ f 38 = f 36 - f 37 ∧ f 39 = f 12 * f 14 ∧ f 40 = f 8 + f 39 ∧ f 41 = (f 40)⁻¹ ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 9 - f 10 := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 2 * f 17 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = f 9 - f 18 := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 15 * f 19 := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = -f 20 := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 1 * f 8 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 14 * f 16 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 22 + f 23 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 13 * f 24 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 12 + f 13 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 14 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 8 + f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (f 28)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 25 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 21 - f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 32 < f 31) (f 21) (f 30) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 20 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 32 < f 34) (f 33) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 16 - f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 1 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 36 - f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 12 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 8 + f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (f 40)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = f 38 * f 41 ∧ f 43 = f 14 * f 42 ∧ f 44 = f 1 + f 43 ∧ f 45 = f 14 * f 44 ∧ f 46 = f 0 + f 45 ∧ f 47 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 48 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 49 = (((-3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 50 = f 49 - f 0 ∧ f 51 = sel (f 32 < f 50) (f 47) (f 32) ∧ f 52 = f 47 - f 51 ∧ f 53 = f 0 - f 48 ∧ f 54 = sel (f 32 < f 53) (f 32) (f 52) ∧ f 55 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 56 = (((-3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 57 = f 56 - f 1 ∧ f 58 = sel (f 32 < f 57) (f 47) (f 32) ∧ f 59 = f 47 - f 58 ∧ f 60 = f 1 - f 55 ∧ f 61 = sel (f 32 < f 60) (f 32) (f 59) ∧ f 62 = sel (f 32 < f 54) (f 61) (f 32) ∧ f 63 = -f 2 ∧ f 64 = sel (f 32 < f 63) (f 47) (f 32) ∧ f 65 = f 47 - f 64 ∧ f 66 = f 2 - f 47 ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = f 38 * f 41 := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 14 * f 42 := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = f 1 + f 43 := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 14 * f 44 := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 0 + f 45 := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((-3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 49 - f 0 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 32 < f 50) (f 47) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 47 - f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 0 - f 48 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 32 < f 53) (f 32) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((-3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 56 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 32 < f 57) (f 47) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 47 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 1 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 32 < f 60) (f 32) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 32 < f 54) (f 61) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 32 < f 63) (f 47) (f 32) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 47 - f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 2 - f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = sel (f 32 < f 66) (f 32) (f 65) ∧ f 68 = sel (f 32 < f 62) (f 67) (f 32) ∧ f 69 = -f 3 ∧ f 70 = sel (f 32 < f 69) (f 47) (f 32) ∧ f 71 = f 47 - f 70 ∧ f 72 = f 3 - f 47 ∧ f 73 = sel (f 32 < f 72) (f 32) (f 71) ∧ f 74 = sel (f 32 < f 68) (f 73) (f 32) ∧ f 75 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 76 = f 75 - f 8 ∧ f 77 = sel (f 32 < f 76) (f 47) (f 32) ∧ f 78 = f 47 - f 77 ∧ f 79 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 80 = f 8 - f 79 ∧ f 81 = sel (f 32 < f 80) (f 32) (f 78) ∧ f 82 = sel (f 32 < f 74) (f 81) (f 32) ∧ f 83 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 84 = f 83 - f 9 ∧ f 85 = sel (f 32 < f 84) (f 47) (f 32) ∧ f 86 = f 47 - f 85 ∧ f 87 = (((11) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 88 = f 9 - f 87 ∧ f 89 = sel (f 32 < f 88) (f 32) (f 86) ∧ f 90 = sel (f 32 < f 82) (f 89) (f 32) ∧ f 91 = f 48 - f 10 ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 32 < f 66) (f 32) (f 65) := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 32 < f 62) (f 67) (f 32) := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = -f 3 := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 32 < f 69) (f 47) (f 32) := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 47 - f 70 := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 3 - f 47 := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 32 < f 72) (f 32) (f 71) := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 32 < f 68) (f 73) (f 32) := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 75 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 32 < f 76) (f 47) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 47 - f 77 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 8 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 32 < f 80) (f 32) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 32 < f 74) (f 81) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((3) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 83 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 32 < f 84) (f 47) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 47 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((11) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 9 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 32 < f 88) (f 32) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 32 < f 82) (f 89) (f 32) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 48 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = sel (f 32 < f 91) (f 47) (f 32) ∧ f 93 = f 47 - f 92 ∧ f 94 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 95 = f 10 - f 94 ∧ f 96 = sel (f 32 < f 95) (f 32) (f 93) ∧ f 97 = sel (f 32 < f 90) (f 96) (f 32) ∧ f 98 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 99 = f 98 - f 11 ∧ f 100 = sel (f 32 < f 99) (f 47) (f 32) ∧ f 101 = f 47 - f 100 ∧ f 102 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 103 = f 11 - f 102 ∧ f 104 = sel (f 32 < f 103) (f 32) (f 101) ∧ f 105 = sel (f 32 < f 97) (f 104) (f 32) ∧ f 106 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 107 = f 106 - f 12 ∧ f 108 = sel (f 32 < f 107) (f 47) (f 32) ∧ f 109 = f 47 - f 108 ∧ f 110 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 111 = f 12 - f 110 ∧ f 112 = sel (f 32 < f 111) (f 32) (f 109) ∧ f 113 = sel (f 32 < f 105) (f 112) (f 32) ∧ f 114 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 115 = f 114 - f 13 ∧ f 116 = sel (f 32 < f 115) (f 47) (f 32) ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 32 < f 91) (f 47) (f 32) := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = f 47 - f 92 := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 10 - f 94 := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 32 < f 95) (f 32) (f 93) := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 32 < f 90) (f 96) (f 32) := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 98 - f 11 := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 32 < f 99) (f 47) (f 32) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 47 - f 100 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 11 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 32 < f 103) (f 32) (f 101) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 32 < f 97) (f 104) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 106 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 32 < f 107) (f 47) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 47 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 12 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 32 < f 111) (f 32) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 32 < f 105) (f 112) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 114 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 32 < f 115) (f 47) (f 32) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = f 47 - f 116 ∧ f 118 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 119 = f 13 - f 118 ∧ f 120 = sel (f 32 < f 119) (f 32) (f 117) ∧ f 121 = sel (f 32 < f 113) (f 120) (f 32) ∧ f 122 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 123 = f 122 - f 14 ∧ f 124 = sel (f 32 < f 123) (f 47) (f 32) ∧ f 125 = f 47 - f 124 ∧ f 126 = f 14 - f 75 ∧ f 127 = sel (f 32 < f 126) (f 32) (f 125) ∧ f 128 = sel (f 32 < f 121) (f 127) (f 32) ∧ f 129 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 130 = f 129 - f 15 ∧ f 131 = sel (f 32 < f 130) (f 47) (f 32) ∧ f 132 = f 47 - f 131 ∧ f 133 = (((650) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 134 = f 15 - f 133 ∧ f 135 = sel (f 32 < f 134) (f 32) (f 132) ∧ f 136 = sel (f 32 < f 128) (f 135) (f 32) ∧ f 137 = (((-650) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 138 = f 137 - f 16 ∧ f 139 = sel (f 32 < f 138) (f 47) (f 32) ∧ f 140 = f 47 - f 139 ∧ f 141 = f 16 - f 133 ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = f 47 - f 116 := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = f 13 - f 118 := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 32 < f 119) (f 32) (f 117) := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 32 < f 113) (f 120) (f 32) := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 122 - f 14 := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 32 < f 123) (f 47) (f 32) := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 47 - f 124 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 14 - f 75 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 32 < f 126) (f 32) (f 125) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 32 < f 121) (f 127) (f 32) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 129 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 32 < f 130) (f 47) (f 32) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 47 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((650) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 15 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 32 < f 134) (f 32) (f 132) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 32 < f 128) (f 135) (f 32) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = (((-650) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 137 - f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 32 < f 138) (f 47) (f 32) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 47 - f 139 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 16 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = sel (f 32 < f 141) (f 32) (f 140) ∧ f 143 = sel (f 32 < f 136) (f 142) (f 32) ∧ f 144 = f 10 - f 9 ∧ f 145 = sel (f 32 < f 144) (f 32) (f 143) ∧ f 146 = f 14 * f 14 ∧ f 147 = f 11 * f 146 ∧ f 148 = f 17 * f 147 ∧ f 149 = f 15 * f 148 ∧ f 150 = f 149 - f 40 ∧ f 151 = sel (f 32 < f 150) (f 32) (f 145) ∧ f 152 = f 57 - f 43 ∧ f 153 = sel (f 32 < f 152) (f 47) (f 32) ∧ f 154 = f 47 - f 153 ∧ f 155 = sel (f 32 < f 151) (f 154) (f 32) ∧ f 156 = f 55 - f 1 ∧ f 157 = f 43 - f 156 ∧ f 158 = sel (f 32 < f 157) (f 47) (f 32) ∧ f 159 = f 47 - f 158 ∧ f 160 = sel (f 32 < f 155) (f 159) (f 32) ∧ f 161 = f 50 - f 45 ∧ f 162 = sel (f 32 < f 161) (f 47) (f 32) ∧ f 163 = f 47 - f 162 ∧ f 164 = sel (f 32 < f 160) (f 163) (f 32) ∧ f 165 = f 48 - f 0 ∧ f 166 = f 45 - f 165 ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 32 < f 141) (f 32) (f 140) := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 32 < f 136) (f 142) (f 32) := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = f 10 - f 9 := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 32 < f 144) (f 32) (f 143) := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 14 * f 14 := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 11 * f 146 := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 17 * f 147 := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 15 * f 148 := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 149 - f 40 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 32 < f 150) (f 32) (f 145) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 57 - f 43 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 32 < f 152) (f 47) (f 32) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 47 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 32 < f 151) (f 154) (f 32) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 55 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 43 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 32 < f 157) (f 47) (f 32) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 47 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 32 < f 155) (f 159) (f 32) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 50 - f 45 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 32 < f 161) (f 47) (f 32) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 47 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 32 < f 160) (f 163) (f 32) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 48 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 45 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = sel (f 32 < f 166) (f 47) (f 32) ∧ f 168 = f 47 - f 167 ∧ f 169 = sel (f 32 < f 164) (f 168) (f 32) ∧ f 170 = |f 0| ∧ f 171 = |f 1| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 2| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 3| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 7| ∧ f 178 = f 176 + f 177 ∧ f 179 = |f 8| ∧ f 180 = f 178 + f 179 ∧ f 181 = |f 9| ∧ f 182 = f 180 + f 181 ∧ f 183 = |f 10| ∧ f 184 = f 182 + f 183 ∧ f 185 = |f 11| ∧ f 186 = f 184 + f 185 ∧ f 187 = |f 12| ∧ f 188 = f 186 + f 187 ∧ f 189 = |f 13| ∧ f 190 = f 188 + f 189 ∧ f 191 = |f 14| ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 32 < f 166) (f 47) (f 32) := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 47 - f 167 := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 32 < f 164) (f 168) (f 32) := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 0| := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 1| := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 2| := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 3| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 + f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 182 + f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 184 + f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 186 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = f 190 + f 191 ∧ f 193 = |f 15| ∧ f 194 = f 192 + f 193 ∧ f 195 = |f 16| ∧ f 196 = f 194 + f 195 ∧ f 197 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 198 = f 197 - f 196 ∧ f 199 = sel (f 32 < f 198) (f 47) (f 32) ∧ f 200 = -f 7 ∧ f 201 = sel (f 32 < f 200) (f 32) (f 199) ∧ f 202 = sel (f 32 < f 7) (f 32) (f 201) ∧ f 203 = sel (f 32 < f 202) (f 169) (f 32) ∧ f 204 = sel (f 32 < f 203) (f 46) (f 0) ∧ f 205 = sel (f 32 < f 203) (f 44) (f 1) ∧ f 206 = -f 11 ∧ f 207 = |f 44| ∧ f 208 = f 206 * f 207 ∧ f 209 = f 2 * f 208 ∧ f 210 = f 11 * f 14 ∧ f 211 = f 207 * f 210 ∧ f 212 = f 47 + f 211 ∧ f 213 = (f 212)⁻¹ ∧ f 214 = f 209 * f 213 ∧ f 215 = f 14 * f 214 ∧ f 216 = f 2 + f 215 ∧ True := (k7 E).1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = |f 15| := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 16| := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 197 - f 196 := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 32 < f 198) (f 47) (f 32) := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = -f 7 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 32 < f 200) (f 32) (f 199) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 32 < f 7) (f 32) (f 201) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 32 < f 202) (f 169) (f 32) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 32 < f 203) (f 46) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 32 < f 203) (f 44) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = -f 11 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 44| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 * f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 2 * f 208 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 11 * f 14 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 207 * f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 47 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = (f 212)⁻¹ := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 209 * f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 14 * f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 2 + f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 217 = sel (f 32 < f 203) (f 216) (f 2) ∧ f 218 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 219 = |f 46| ∧ f 220 = f 218 - f 219 ∧ f 221 = sel (f 32 < f 220) (f 3) (f 47) ∧ f 222 = sel (f 32 < f 203) (f 221) (f 3) ∧ f 223 = sel (f 32 < f 203) (f 20) (f 4) ∧ f 224 = sel (f 32 < f 203) (f 35) (f 5) ∧ f 225 = f 35 * f 44 ∧ f 226 = f 44 * f 44 ∧ f 227 = f 12 * f 226 ∧ f 228 = f 225 + f 227 ∧ f 229 = sel (f 32 < f 203) (f 228) (f 6) ∧ f 230 = sel (f 32 < f 203) (f 32) (f 47) ∧ f 231 = (((-5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 232 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 233 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 234 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 235 = (((2476979795053773) : ℤ) : ℝ) / ((2251799813685248 : ℕ) : ℝ) ∧ f 236 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 237 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 238 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a8 E
theorem r217 (E : Eqs s u f) : f 217 = sel (f 32 < f 203) (f 216) (f 2) := (S8 E).1
theorem r218 (E : Eqs s u f) : f 218 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S8 E).2.1
theorem r219 (E : Eqs s u f) : f 219 = |f 46| := (S8 E).2.2.1
theorem r220 (E : Eqs s u f) : f 220 = f 218 - f 219 := (S8 E).2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = sel (f 32 < f 220) (f 3) (f 47) := (S8 E).2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = sel (f 32 < f 203) (f 221) (f 3) := (S8 E).2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 32 < f 203) (f 20) (f 4) := (S8 E).2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 32 < f 203) (f 35) (f 5) := (S8 E).2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 35 * f 44 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = f 44 * f 44 := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 12 * f 226 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = f 225 + f 227 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = sel (f 32 < f 203) (f 228) (f 6) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = sel (f 32 < f 203) (f 32) (f 47) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = (((-5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = (((5404319552844595) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = (((2476979795053773) : ℤ) : ℝ) / ((2251799813685248 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n32 (E : Eqs s u f) : f 32 = (0:ℝ) := lit_of (r32 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (1:ℝ) := lit_of (r47 E) (by norm_num)
theorem n48 (E : Eqs s u f) : f 48 = (3/20:ℝ) := lit_of (r48 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (-3/20:ℝ) := lit_of (r49 E) (by norm_num)
theorem n55 (E : Eqs s u f) : f 55 = (3/2:ℝ) := lit_of (r55 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (-3/2:ℝ) := lit_of (r56 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (1/20:ℝ) := lit_of (r75 E) (by norm_num)
theorem n79 (E : Eqs s u f) : f 79 = (50:ℝ) := lit_of (r79 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (3/10:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (11/10:ℝ) := lit_of (r87 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (9/10:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (1/10:ℝ) := lit_of (r98 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (40:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (1/2:ℝ) := lit_of (r106 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (250:ℝ) := lit_of (r110 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (500:ℝ) := lit_of (r114 E) (by norm_num)
theorem n118 (E : Eqs s u f) : f 118 = (100000:ℝ) := lit_of (r118 E) (by norm_num)
theorem n122 (E : Eqs s u f) : f 122 = (1/100000:ℝ) := lit_of (r122 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (5:ℝ) := lit_of (r129 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (650:ℝ) := lit_of (r133 E) (by norm_num)
theorem n137 (E : Eqs s u f) : f 137 = (-650:ℝ) := lit_of (r137 E) (by norm_num)
theorem n197 (E : Eqs s u f) : f 197 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r197 E) (by norm_num)
theorem n218 (E : Eqs s u f) : f 218 = (1/50:ℝ) := lit_of (r218 E) (by norm_num)
theorem n231 (E : Eqs s u f) : f 231 = (-5404319552844595/36028797018963968:ℝ) := lit_of (r231 E) (by norm_num)
theorem n232 (E : Eqs s u f) : f 232 = (5404319552844595/36028797018963968:ℝ) := lit_of (r232 E) (by norm_num)
theorem n233 (E : Eqs s u f) : f 233 = (3602879701896397/72057594037927936:ℝ) := lit_of (r233 E) (by norm_num)
theorem n234 (E : Eqs s u f) : f 234 = (5404319552844595/18014398509481984:ℝ) := lit_of (r234 E) (by norm_num)
theorem n235 (E : Eqs s u f) : f 235 = (2476979795053773/2251799813685248:ℝ) := lit_of (r235 E) (by norm_num)
theorem n236 (E : Eqs s u f) : f 236 = (8106479329266893/9007199254740992:ℝ) := lit_of (r236 E) (by norm_num)
theorem n237 (E : Eqs s u f) : f 237 = (3602879701896397/36028797018963968:ℝ) := lit_of (r237 E) (by norm_num)
theorem n238 (E : Eqs s u f) : f 238 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r238 E) (by norm_num)
def P51 (f : ℕ → ℝ) : Prop := (f 32 < f 50)
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_if (r51 E) (n47 E) (n32 E) Iff.rfl
def P52 (f : ℕ → ℝ) : Prop := ¬P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_not (r52 E) (n47 E) (b51 E)
def P54 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 53) ∧ P52 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_and_not (r54 E) Iff.rfl (n32 E) (b52 E)
def P58 (f : ℕ → ℝ) : Prop := (f 32 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n47 E) (n32 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n47 E) (b58 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 60) ∧ P59 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n32 E) (b59 E)
def P62 (f : ℕ → ℝ) : Prop := P54 f ∧ P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and (r62 E) ((gt_zero (n32 E) rfl).trans (says_pos (b54 E))) (b61 E) (n32 E)
def P64 (f : ℕ → ℝ) : Prop := (f 32 < f 63)
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_if (r64 E) (n47 E) (n32 E) Iff.rfl
def P65 (f : ℕ → ℝ) : Prop := ¬P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_not (r65 E) (n47 E) (b64 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 66) ∧ P65 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n32 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := P62 f ∧ P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and (r68 E) ((gt_zero (n32 E) rfl).trans (says_pos (b62 E))) (b67 E) (n32 E)
def P70 (f : ℕ → ℝ) : Prop := (f 32 < f 69)
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_if (r70 E) (n47 E) (n32 E) Iff.rfl
def P71 (f : ℕ → ℝ) : Prop := ¬P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_not (r71 E) (n47 E) (b70 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n32 E) (b71 E)
def P74 (f : ℕ → ℝ) : Prop := P68 f ∧ P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and (r74 E) ((gt_zero (n32 E) rfl).trans (says_pos (b68 E))) (b73 E) (n32 E)
def P77 (f : ℕ → ℝ) : Prop := (f 32 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n47 E) (n32 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n47 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 80) ∧ P78 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n32 E) (b78 E)
def P82 (f : ℕ → ℝ) : Prop := P74 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n32 E) rfl).trans (says_pos (b74 E))) (b81 E) (n32 E)
def P85 (f : ℕ → ℝ) : Prop := (f 32 < f 84)
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_if (r85 E) (n47 E) (n32 E) Iff.rfl
def P86 (f : ℕ → ℝ) : Prop := ¬P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_not (r86 E) (n47 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 88) ∧ P86 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n32 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := P82 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n32 E) rfl).trans (says_pos (b82 E))) (b89 E) (n32 E)
def P92 (f : ℕ → ℝ) : Prop := (f 32 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n47 E) (n32 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n47 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 95) ∧ P93 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and_not (r96 E) Iff.rfl (n32 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := P90 f ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and (r97 E) ((gt_zero (n32 E) rfl).trans (says_pos (b90 E))) (b96 E) (n32 E)
def P100 (f : ℕ → ℝ) : Prop := (f 32 < f 99)
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_if (r100 E) (n47 E) (n32 E) Iff.rfl
def P101 (f : ℕ → ℝ) : Prop := ¬P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_not (r101 E) (n47 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 103) ∧ P101 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n32 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := P97 f ∧ P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and (r105 E) ((gt_zero (n32 E) rfl).trans (says_pos (b97 E))) (b104 E) (n32 E)
def P108 (f : ℕ → ℝ) : Prop := (f 32 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n47 E) (n32 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n47 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 111) ∧ P109 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n32 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := P105 f ∧ P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and (r113 E) ((gt_zero (n32 E) rfl).trans (says_pos (b105 E))) (b112 E) (n32 E)
def P116 (f : ℕ → ℝ) : Prop := (f 32 < f 115)
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_if (r116 E) (n47 E) (n32 E) Iff.rfl
def P117 (f : ℕ → ℝ) : Prop := ¬P116 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_not (r117 E) (n47 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 119) ∧ P117 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and_not (r120 E) Iff.rfl (n32 E) (b117 E)
def P121 (f : ℕ → ℝ) : Prop := P113 f ∧ P120 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and (r121 E) ((gt_zero (n32 E) rfl).trans (says_pos (b113 E))) (b120 E) (n32 E)
def P124 (f : ℕ → ℝ) : Prop := (f 32 < f 123)
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_if (r124 E) (n47 E) (n32 E) Iff.rfl
def P125 (f : ℕ → ℝ) : Prop := ¬P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_not (r125 E) (n47 E) (b124 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 126) ∧ P125 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n32 E) (b125 E)
def P128 (f : ℕ → ℝ) : Prop := P121 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n32 E) rfl).trans (says_pos (b121 E))) (b127 E) (n32 E)
def P131 (f : ℕ → ℝ) : Prop := (f 32 < f 130)
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_if (r131 E) (n47 E) (n32 E) Iff.rfl
def P132 (f : ℕ → ℝ) : Prop := ¬P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_not (r132 E) (n47 E) (b131 E)
def P135 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 134) ∧ P132 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n32 E) (b132 E)
def P136 (f : ℕ → ℝ) : Prop := P128 f ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and (r136 E) ((gt_zero (n32 E) rfl).trans (says_pos (b128 E))) (b135 E) (n32 E)
def P139 (f : ℕ → ℝ) : Prop := (f 32 < f 138)
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_if (r139 E) (n47 E) (n32 E) Iff.rfl
def P140 (f : ℕ → ℝ) : Prop := ¬P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_not (r140 E) (n47 E) (b139 E)
def P142 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 141) ∧ P140 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and_not (r142 E) Iff.rfl (n32 E) (b140 E)
def P143 (f : ℕ → ℝ) : Prop := P136 f ∧ P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and (r143 E) ((gt_zero (n32 E) rfl).trans (says_pos (b136 E))) (b142 E) (n32 E)
def P145 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 144) ∧ P143 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and_not (r145 E) Iff.rfl (n32 E) (b143 E)
def P151 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 150) ∧ P145 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_and_not (r151 E) Iff.rfl (n32 E) (b145 E)
def P153 (f : ℕ → ℝ) : Prop := (f 32 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n47 E) (n32 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n47 E) (b153 E)
def P155 (f : ℕ → ℝ) : Prop := P151 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n32 E) rfl).trans (says_pos (b151 E))) (b154 E) (n32 E)
def P158 (f : ℕ → ℝ) : Prop := (f 32 < f 157)
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_if (r158 E) (n47 E) (n32 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_not (r159 E) (n47 E) (b158 E)
def P160 (f : ℕ → ℝ) : Prop := P155 f ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and (r160 E) ((gt_zero (n32 E) rfl).trans (says_pos (b155 E))) (b159 E) (n32 E)
def P162 (f : ℕ → ℝ) : Prop := (f 32 < f 161)
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_if (r162 E) (n47 E) (n32 E) Iff.rfl
def P163 (f : ℕ → ℝ) : Prop := ¬P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_not (r163 E) (n47 E) (b162 E)
def P164 (f : ℕ → ℝ) : Prop := P160 f ∧ P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and (r164 E) ((gt_zero (n32 E) rfl).trans (says_pos (b160 E))) (b163 E) (n32 E)
def P167 (f : ℕ → ℝ) : Prop := (f 32 < f 166)
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_if (r167 E) (n47 E) (n32 E) Iff.rfl
def P168 (f : ℕ → ℝ) : Prop := ¬P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_not (r168 E) (n47 E) (b167 E)
def P169 (f : ℕ → ℝ) : Prop := P164 f ∧ P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and (r169 E) ((gt_zero (n32 E) rfl).trans (says_pos (b164 E))) (b168 E) (n32 E)
def P199 (f : ℕ → ℝ) : Prop := (f 32 < f 198)
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_if (r199 E) (n47 E) (n32 E) Iff.rfl
def P201 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 200) ∧ P199 f
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_and_not (r201 E) Iff.rfl (n32 E) (b199 E)
def P202 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 7) ∧ P201 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_and_not (r202 E) Iff.rfl (n32 E) (b201 E)
def P203 (f : ℕ → ℝ) : Prop := P202 f ∧ P169 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_and (r203 E) ((gt_zero (n32 E) rfl).trans (says_pos (b202 E))) (b169 E) (n32 E)
def P230 (f : ℕ → ℝ) : Prop := ¬P203 f
theorem b230 (E : Eqs s u f) : Says (f 230) (P230 f) := says_unless (r230 E) (n32 E) (n47 E) ((gt_zero (n32 E) rfl).trans (says_pos (b203 E)))
noncomputable def p50 (s u : ℕ → ℝ) : ℝ := ((-3/20:ℝ) - (s 0))
theorem t50 (E : Eqs s u f) : f 50 = (p50 s u) := (sub_of (r50 E) (n49 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 32 < f 50) ↔ ((-3/20:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (t50 E)))
theorem g1 (E : Eqs s u f) : ¬(f 32 < f 53) ↔ ((s 0) ≤ (3/20:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r53 E) (l0 E) (n48 E))))
noncomputable def p57 (s u : ℕ → ℝ) : ℝ := ((-3/2:ℝ) - (s 1))
theorem t57 (E : Eqs s u f) : f 57 = (p57 s u) := (sub_of (r57 E) (n56 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 32 < f 57) ↔ ((-3/2:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (t57 E)))
theorem g3 (E : Eqs s u f) : ¬(f 32 < f 60) ↔ ((s 1) ≤ (3/2:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r60 E) (l1 E) (n55 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 32 < f 63) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r63 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 32 < f 66) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r66 E) (l2 E) (n47 E))))
theorem g6 (E : Eqs s u f) : ¬(f 32 < f 69) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r69 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 32 < f 72) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r72 E) (l3 E) (n47 E))))
theorem g8 (E : Eqs s u f) : ¬(f 32 < f 76) ↔ ((1/20:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r76 E) (n75 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 32 < f 80) ↔ ((u 0) ≤ (50:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r80 E) (l8 E) (n79 E))))
theorem g10 (E : Eqs s u f) : ¬(f 32 < f 84) ↔ ((3/10:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r84 E) (n83 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 32 < f 88) ↔ ((u 1) ≤ (11/10:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r88 E) (l9 E) (n87 E))))
theorem g12 (E : Eqs s u f) : ¬(f 32 < f 91) ↔ ((3/20:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r91 E) (n48 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 32 < f 95) ↔ ((u 2) ≤ (9/10:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r95 E) (l10 E) (n94 E))))
theorem g14 (E : Eqs s u f) : ¬(f 32 < f 99) ↔ ((1/10:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r99 E) (n98 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 32 < f 103) ↔ ((u 3) ≤ (40:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r103 E) (l11 E) (n102 E))))
theorem g16 (E : Eqs s u f) : ¬(f 32 < f 107) ↔ ((1/2:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r107 E) (n106 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 32 < f 111) ↔ ((u 4) ≤ (250:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r111 E) (l12 E) (n110 E))))
theorem g18 (E : Eqs s u f) : ¬(f 32 < f 115) ↔ ((500:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r115 E) (n114 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 32 < f 119) ↔ ((u 5) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r119 E) (l13 E) (n118 E))))
theorem g20 (E : Eqs s u f) : ¬(f 32 < f 123) ↔ ((1/100000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r123 E) (n122 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 32 < f 126) ↔ ((u 6) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r126 E) (l14 E) (n75 E))))
theorem g22 (E : Eqs s u f) : ¬(f 32 < f 130) ↔ ((5:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r130 E) (n129 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 32 < f 134) ↔ ((u 7) ≤ (650:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r134 E) (l15 E) (n133 E))))
theorem g24 (E : Eqs s u f) : ¬(f 32 < f 138) ↔ ((-650:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r138 E) (n137 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 32 < f 141) ↔ ((u 8) ≤ (650:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r141 E) (l16 E) (n133 E))))
theorem g26 (E : Eqs s u f) : ¬(f 32 < f 200) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r200 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 32 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
theorem g28 (E : Eqs s u f) : ¬(f 32 < f 144) ↔ ((u 2) ≤ (u 1)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r144 E) (l10 E) (l9 E))))
noncomputable def p17 (s u : ℕ → ℝ) : ℝ := ((u 1) - (u 2))
theorem t17 (E : Eqs s u f) : f 17 = (p17 s u) := (sub_of (r17 E) (l9 E) (l10 E))
noncomputable def p40 (s u : ℕ → ℝ) : ℝ := ((u 0) + ((u 4) * (u 6)))
theorem t40 (E : Eqs s u f) : f 40 = (p40 s u) := (add_of (r40 E) (l8 E) (mul_of (r39 E) (l12 E) (l14 E)))
theorem e2 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((x0 * ((x1 - x2) * (x3 * (x4 * x4)))) - (x5 + (x6 * x4))) = (((((x4 ^ 2) * x3) * (x1 - x2)) * x0) - (x5 + (x4 * x6))) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 32 < f 150) ↔ ((((((u 6) ^ 2) * (u 3)) * ((u 1) - (u 2))) * (u 7)) ≤ ((u 0) + ((u 6) * (u 4)))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((sub_of (r150 E) (mul_of (r149 E) (l15 E) (mul_of (r148 E) (t17 E) (mul_of (r147 E) (l11 E) (mul_of (r146 E) (l14 E) (l14 E))))) (t40 E)).trans (e2 (u 7) (u 1) (u 2) (u 3) (u 6) (u 0) (u 4)))))
theorem e3 (x0 x1 x2 : ℝ) : (x0 - (x1 * (x0 - x2))) = (x0 - ((x0 - x2) * x1)) := by field_identity
theorem t19 (E : Eqs s u f) : f 19 = (c0 s u) := ((sub_of (r19 E) (l9 E) (mul_of (r18 E) (l2 E) (t17 E))).trans (e3 (u 1) (s 2) (u 2)))
theorem e4 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t20 (E : Eqs s u f) : f 20 = (c1 s u) := ((mul_of (r20 E) (l15 E) (t19 E)).trans (e4 (u 7) (c0 s u)))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := (-(c1 s u))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (neg_of (r21 E) (t20 E))
theorem e5 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x2 * x3)) := by field_identity
theorem t24 (E : Eqs s u f) : f 24 = (c2 s u) := ((add_of (r24 E) (mul_of (r22 E) (l1 E) (l8 E)) (mul_of (r23 E) (l14 E) (l16 E))).trans (e5 (s 1) (u 0) (u 6) (u 8)))
theorem e6 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) * ((x2 + (x3 * (x4 + x0)))⁻¹)) = ((x0 * x1) / (x2 + (x3 * (x4 + x0)))) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c3 s u) := ((mul_of (r30 E) (mul_of (r25 E) (l13 E) (t24 E)) (rcp_of (r29 E) (add_of (r28 E) (l8 E) (mul_of (r27 E) (l14 E) (add_of (r26 E) (l12 E) (l13 E)))))).trans (e6 (u 5) (c2 s u) (u 0) (u 6) (u 4)))
theorem t33 (E : Eqs s u f) : f 33 = (max (-(c1 s u)) (c3 s u)) := ((max_sel (r33 E) (n32 E) (sub_of (r31 E) (t21 E) (t30 E)) (t21 E) (t30 E)))
theorem t35 (E : Eqs s u f) : f 35 = (c4 s u) := ((min_sel (r35 E) (n32 E) (sub_of (r34 E) (t20 E) (t33 E)) (t33 E) (t20 E)))
theorem e7 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 - x1) - (x2 * x3)) * ((x4 + (x3 * x5))⁻¹)) = (((x0 - x1) - (x3 * x2)) / (x4 + (x5 * x3))) := by field_identity
theorem t42 (E : Eqs s u f) : f 42 = (c5 s u) := ((mul_of (r42 E) (sub_of (r38 E) (sub_of (r36 E) (l16 E) (t35 E)) (mul_of (r37 E) (l1 E) (l12 E))) (rcp_of (r41 E) (t40 E))).trans (e7 (u 8) (c4 s u) (s 1) (u 4) (u 0) (u 6)))
noncomputable def p43 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c5 s u))
theorem t43 (E : Eqs s u f) : f 43 = (p43 s u) := (mul_of (r43 E) (l14 E) (t42 E))
theorem g30 (E : Eqs s u f) : ¬(f 32 < f 152) ↔ (((-3/2:ℝ) - (s 1)) ≤ ((u 6) * (c5 s u))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r152 E) (t57 E) (t43 E))))
theorem g31 (E : Eqs s u f) : ¬(f 32 < f 157) ↔ (((u 6) * (c5 s u)) ≤ ((3/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r157 E) (t43 E) (sub_of (r156 E) (n55 E) (l1 E)))))
theorem t44 (E : Eqs s u f) : f 44 = (c6 s u) := (add_of (r44 E) (l1 E) (t43 E))
noncomputable def p45 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c6 s u))
theorem t45 (E : Eqs s u f) : f 45 = (p45 s u) := (mul_of (r45 E) (l14 E) (t44 E))
theorem g32 (E : Eqs s u f) : ¬(f 32 < f 161) ↔ (((-3/20:ℝ) - (s 0)) ≤ ((u 6) * (c7 s u))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r161 E) (t50 E) (t45 E))))
theorem g33 (E : Eqs s u f) : ¬(f 32 < f 166) ↔ (((u 6) * (c7 s u)) ≤ ((3/20:ℝ) - (s 0))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r166 E) (t45 E) (sub_of (r165 E) (n48 E) (l0 E)))))
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (3/20:ℝ) := abs_le_of (r170 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (3/2:ℝ) := abs_le_of (r171 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (33/20:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (1:ℝ) := abs_le_of (r173 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (53/20:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (1:ℝ) := abs_le_of (r175 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (73/20:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (0:ℝ) := abs_le_of (r177 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (73/20:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (50:ℝ) := abs_le_of (r179 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (1073/20:ℝ) := add_bound (r180 E) (m178 E h) (m179 E h) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (11/10:ℝ) := abs_le_of (r181 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (219/4:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (9/10:ℝ) := abs_le_of (r183 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (1113/20:ℝ) := add_bound (r184 E) (m182 E h) (m183 E h) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (40:ℝ) := abs_le_of (r185 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (1913/20:ℝ) := add_bound (r186 E) (m184 E h) (m185 E h) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (250:ℝ) := abs_le_of (r187 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (6913/20:ℝ) := add_bound (r188 E) (m186 E h) (m187 E h) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (100000:ℝ) := abs_le_of (r189 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (2006913/20:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (1/20:ℝ) := abs_le_of (r191 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (1003457/10:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (650:ℝ) := abs_le_of (r193 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (1009957/10:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (650:ℝ) := abs_le_of (r195 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (1016457/10:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P203 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q45) (And.intro ((g3 E).1 q44) (And.intro ((g4 E).1 q47) (And.intro ((g5 E).1 q46) (And.intro ((g6 E).1 q49) ((g7 E).1 q48)))))))) (And.intro (And.intro ((g8 E).1 q51) (And.intro ((g9 E).1 q50) (And.intro ((g10 E).1 q53) (And.intro ((g11 E).1 q52) (And.intro ((g12 E).1 q55) (And.intro ((g13 E).1 q54) (And.intro ((g14 E).1 q57) ((g15 E).1 q56)))))))) (And.intro (And.intro ((g16 E).1 q59) (And.intro ((g17 E).1 q58) (And.intro ((g18 E).1 q61) (And.intro ((g19 E).1 q60) (And.intro ((g20 E).1 q63) (And.intro ((g21 E).1 q62) (And.intro ((g22 E).1 q65) ((g23 E).1 q64)))))))) (And.intro ((g24 E).1 q67) ((g25 E).1 q66))))) (And.intro ((g26 E).1 q4) (And.intro ((g27 E).1 q2) (And.intro ((g28 E).1 q16) (And.intro ((g29 E).1 q14) (And.intro ((g30 E).1 q13) (And.intro ((g31 E).1 q11) (And.intro ((g32 E).1 q9) ((g33 E).1 q7)))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P203 f := by
  have v54 : P54 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v61 : P61 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v62 : P62 f := And.intro v54 v61
  have v67 : P67 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v68 : P68 f := And.intro v62 v67
  have v73 : P73 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v74 : P74 f := And.intro v68 v73
  have v81 : P81 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v82 : P82 f := And.intro v74 v81
  have v89 : P89 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v90 : P90 f := And.intro v82 v89
  have v96 : P96 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v97 : P97 f := And.intro v90 v96
  have v104 : P104 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v105 : P105 f := And.intro v97 v104
  have v112 : P112 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v113 : P113 f := And.intro v105 v112
  have v120 : P120 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v121 : P121 f := And.intro v113 v120
  have v127 : P127 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v128 : P128 f := And.intro v121 v127
  have v135 : P135 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v136 : P136 f := And.intro v128 v135
  have v142 : P142 f := And.intro ((g25 E).2 h.1.2.2.2.2) ((g24 E).2 h.1.2.2.2.1)
  have v143 : P143 f := And.intro v136 v142
  have v145 : P145 f := And.intro ((g28 E).2 h.2.2.2.1) v143
  have v151 : P151 f := And.intro ((g29 E).2 h.2.2.2.2.1) v145
  have v155 : P155 f := And.intro v151 ((g30 E).2 h.2.2.2.2.2.1)
  have v160 : P160 f := And.intro v155 ((g31 E).2 h.2.2.2.2.2.2.1)
  have v164 : P164 f := And.intro v160 ((g32 E).2 h.2.2.2.2.2.2.2.1)
  have v169 : P169 f := And.intro v164 ((g33 E).2 h.2.2.2.2.2.2.2.2)
  have v201 : P201 f := And.intro ((g26 E).2 h.2.1) ((gt_zero (n32 E) rfl).2 (fits (r198 E) (n197 E) (m196 E h) (by norm_num)))
  have v202 : P202 f := And.intro ((g27 E).2 h.2.2.1) v201
  have v203 : P203 f := And.intro v202 v169
  exact v203
theorem valid (E : Eqs s u f) : f 32 < f 203 ↔ Valid s u :=
  ((gt_zero (n32 E) rfl).trans (says_pos (b203 E))).trans ⟨back E, forth E⟩
theorem t46 (E : Eqs s u f) : f 46 = (c9 s u) := (add_of (r46 E) (l0 E) (t45 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 204 = (c9 s u) := (pick_yes (r204 E) (valid E) h).trans (t46 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 204 = (s 0) := (pick_no (r204 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 205 = (c10 s u) := (pick_yes (r205 E) (valid E) h).trans (t44 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 205 = (s 1) := (pick_no (r205 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t207 (E : Eqs s u f) : f 207 = (abs (c6 s u)) := (abs_of (r207 E) (t44 E))
theorem e8 (x0 x1 x2 x3 : ℝ) : ((x0 * ((-x1) * x2)) * (((1:ℝ) + (x2 * (x1 * x3)))⁻¹)) = ((((-x1) * x2) * x0) / ((1:ℝ) + ((x3 * x1) * x2))) := by field_identity
theorem t214 (E : Eqs s u f) : f 214 = (c8 s u) := ((mul_of (r214 E) (mul_of (r209 E) (l2 E) (mul_of (r208 E) (neg_of (r206 E) (l11 E)) (t207 E))) (rcp_of (r213 E) (add_of (r212 E) (n47 E) (mul_of (r211 E) (t207 E) (mul_of (r210 E) (l11 E) (l14 E)))))).trans (e8 (s 2) (u 3) (abs (c6 s u)) (u 6)))
theorem t216 (E : Eqs s u f) : f 216 = (c11 s u) := (add_of (r216 E) (l2 E) (mul_of (r215 E) (l14 E) (t214 E)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 217 = (c11 s u) := (pick_yes (r217 E) (valid E) h).trans (t216 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 217 = (s 2) := (pick_no (r217 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t219 (E : Eqs s u f) : f 219 = (abs (c9 s u)) := (abs_of (r219 E) (t46 E))
theorem t221 (E : Eqs s u f) : f 221 = (c15 s u) := (unless_of (r221 E) ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r220 E) (n218 E) (t219 E)))) (l3 E) (n47 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 222 = (c15 s u) := (pick_yes (r222 E) (valid E) h).trans (t221 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 222 = (s 3) := (pick_no (r222 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 223 = (c12 s u) := (pick_yes (r223 E) (valid E) h).trans (t20 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 223 = (s 4) := (pick_no (r223 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 224 = (c13 s u) := (pick_yes (r224 E) (valid E) h).trans (t35 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 224 = (s 5) := (pick_no (r224 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e9 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t228 (E : Eqs s u f) : f 228 = (c14 s u) := ((add_of (r228 E) (mul_of (r225 E) (t35 E) (t44 E)) (mul_of (r227 E) (l12 E) (mul_of (r226 E) (t44 E) (t44 E)))).trans (e9 (c4 s u) (c6 s u) (u 4)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 229 = (c14 s u) := (pick_yes (r229 E) (valid E) h).trans (t228 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 229 = (s 6) := (pick_no (r229 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 230 = (0:ℝ) := (pick_yes (r230 E) (valid E) h).trans (n32 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 230 = (1:ℝ) := (pick_no (r230 E) (valid E) h).trans (n47 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 879973082226167653633081793535032781385573738505831738975639446262513664 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem e10 (x0 x1 x2 : ℝ) (h0 : x1 ≤ x0) (h1 : (0:ℝ) ≤ x2) (h2 : x2 ≤ (1:ℝ)) (h3 : (3/10:ℝ) ≤ x0) (h4 : x0 ≤ (11/10:ℝ)) (h5 : (3/20:ℝ) ≤ x1) (h6 : x1 ≤ (9/10:ℝ)) : (0:ℝ) < (x0 - ((x0 - x1) * x2)) := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h5), sq_nonneg (x0 * x0), sq_nonneg (x0 * x1), sq_nonneg (x0 * x2), sq_nonneg (x1 * x1), sq_nonneg (x1 * x2), sq_nonneg (x2 * x2), sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x1 - x2)]
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 815327659253934906839903735641402577178479267170059617513609105375232 k = true → prog.defR s u k := closed_sound (C := 815327659253934906839903735641402577178479267170059617513609105375232) (K := []) (N := [28, 40, 212]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l14 (eqs s u)) (add_of (r26 (eqs s u)) (l12 (eqs s u)) (l13 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.2.1.2.2.1)))))) (And.intro (ne_of (t40 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p40 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1)))))) (And.intro (ne_of (add_of (r212 (eqs s u)) (n47 (eqs s u)) (mul_of (r211 (eqs s u)) (t207 (eqs s u)) (mul_of (r210 (eqs s u)) (l11 (eqs s u)) (l14 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < (1:ℝ)) (mul_nonneg (abs_nonneg (c6 s u)) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1))))))) trivial))) trivial
theorem d155 (s u : ℕ → ℝ) : prog.defR s u 155 := (defR_ite (k := 138) (c := .gt) (a := 151) (b := 32) (x := 154) (y := 32) wf (by decide +kernel) (by decide +kernel) (dU s u 151 (by decide +kernel) (by decide +kernel)) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 39962935395766876669632007144802194930504957952) (K := []) (N := [28, 40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l14 (eqs s u)) (add_of (r26 (eqs s u)) (l12 (eqs s u)) (l13 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).2.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).2.2.1.1.1.2.2))))))) (And.intro (ne_of (t40 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p40 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).2.2.1.1.2.2))))))) trivial)) trivial 154 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem d160 (s u : ℕ → ℝ) : prog.defR s u 160 := (defR_ite (k := 143) (c := .gt) (a := 155) (b := 32) (x := 159) (y := 32) wf (by decide +kernel) (by decide +kernel) (d155 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1370157784997721485815954530671551518054129991680) (K := []) (N := [28, 40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l14 (eqs s u)) (add_of (r26 (eqs s u)) (l12 (eqs s u)) (l13 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.2.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.2.2.1.1.1.2.2))))))) (And.intro (ne_of (t40 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p40 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.2.2.1.1.2.2))))))) trivial)) trivial 159 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem d164 (s u : ℕ → ℝ) : prog.defR s u 164 := (defR_ite (k := 147) (c := .gt) (a := 160) (b := 32) (x := 163) (y := 32) wf (by decide +kernel) (by decide +kernel) (d160 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 20461022922632640854851587658027964175139148267520) (K := []) (N := [28, 40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l14 (eqs s u)) (add_of (r26 (eqs s u)) (l12 (eqs s u)) (l13 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.2.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.2.2.1.1.1.2.2))))))) (And.intro (ne_of (t40 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p40 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b160 (eqs s u)))).1 t0).1.1.2.2.1.1.2.2))))))) trivial)) trivial 163 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem d169 (s u : ℕ → ℝ) : prog.defR s u 169 := (defR_ite (k := 152) (c := .gt) (a := 164) (b := 32) (x := 168) (y := 32) wf (by decide +kernel) (by decide +kernel) (d164 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 701520785918833400737768719703815849927428829741056) (K := []) (N := [28, 40]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r28 (eqs s u)) (l8 (eqs s u)) (mul_of (r27 (eqs s u)) (l14 (eqs s u)) (add_of (r26 (eqs s u)) (l12 (eqs s u)) (l13 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.2.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.2.1.1.1.2.2))))))) (And.intro (ne_of (t40 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p40 s u) from (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.2.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n32 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.2.1.1.2.2))))))) trivial)) trivial 168 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem d203 (s u : ℕ → ℝ) : prog.defR s u 203 := (defR_ite (k := 186) (c := .gt) (a := 202) (b := 32) (x := 169) (y := 32) wf (by decide +kernel) (by decide +kernel) (dU s u 202 (by decide +kernel) (by decide +kernel)) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t0 => (d169 s u)) (fun t0 => (dU s u 32 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 46 := dV h 46 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 187) (c := .gt) (a := 203) (b := 32) (x := 46) (y := 0) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 188) (c := .gt) (a := 203) (b := 32) (x := 44) (y := 1) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 216 := dV h 216 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 200) (c := .gt) (a := 203) (b := 32) (x := 216) (y := 2) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 221 := dV h 221 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 205) (c := .gt) (a := 203) (b := 32) (x := 221) (y := 3) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 20 := dV h 20 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 206) (c := .gt) (a := 203) (b := 32) (x := 20) (y := 4) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 35 := dV h 35 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 207) (c := .gt) (a := 203) (b := 32) (x := 35) (y := 5) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 228 := dV h 228 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 212) (c := .gt) (a := 203) (b := 32) (x := 228) (y := 6) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 32 := dV h 32 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 213) (c := .gt) (a := 203) (b := 32) (x := 32) (y := 47) wf (by decide +kernel) (by decide +kernel) (d203 s u) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 47 (by decide +kernel) (by decide +kernel)))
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
