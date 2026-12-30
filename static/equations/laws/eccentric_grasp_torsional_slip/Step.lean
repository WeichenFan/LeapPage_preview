import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract eccentric_grasp_torsional_slip, SHA-256 a3f23a8b91941d980714ac0d7329174883d0cfc3a5a913be3f2ef19ea4aad64a. `s j` are the states, `u k` the inputs:
(s 0) phi_obj
(s 1) omega_obj
(s 2) grasp_drooped
(s 3) tau_hold
(s 4) tau_fric
(s 5) P_diss
(s 6) invalid
(u 0) I_obj
(u 1) mu_pad
(u 2) r_patch
(u 3) c_rot
(u 4) c_stick
(u 5) dt
(u 6) F_grip
(u 7) F_tang
(u 8) tau_ext
-/

/-- Ft_max -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) * (u 6))
/-- tn_max -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 2) * (c0 s u))
/-- u_ls -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (max (0:ℝ) ((1:ℝ) - (((u 7) / (c0 s u)) ^ 2)))
/-- s_ls -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (Real.sqrt (c2 s u))
/-- th_val -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((c1 s u) * (c3 s u))
/-- R_imp -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((u 0) * (s 1)) + ((u 5) * (u 8)))
/-- t_st -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((u 4) * (c5 s u)) / ((u 0) + ((u 5) * ((u 3) + (u 4)))))
/-- tf_val -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (min (c4 s u) (max (-(c4 s u)) (c6 s u)))
/-- r_om -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((((u 8) - (c7 s u)) - ((u 3) * (s 1))) / ((u 0) + ((u 5) * (u 3))))
/-- om_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c8 s u)))
/-- r_phi -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.phi_obj -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (c10 s u)))
/-- next.omega_obj -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (c8 s u)))
/-- next.tau_hold -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (c4 s u)
/-- next.tau_fric -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.P_diss -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (((c7 s u) * (c9 s u)) + ((u 3) * ((c9 s u) ^ 2)))
/-- next.grasp_drooped -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (sel ((1/4:ℝ) ≤ (abs (c11 s u))) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-4/5:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (4/5:ℝ)) ∧ ((-6:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (6:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/20:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/4:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (6/5:ℝ)) ∧ ((3/1000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (3/100:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/2:ℝ)) ∧ ((1/5:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (50:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/20:ℝ)) ∧ ((1:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (40:ℝ)) ∧ ((-30:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (30:ℝ)) ∧ ((-3/5:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (3/5:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((-4/5:ℝ) - (s 0)) ≤ ((u 5) * (c10 s u))) ∧ (((u 5) * (c10 s u)) ≤ ((4/5:ℝ) - (s 0))) ∧ (((-6:ℝ) - (s 1)) ≤ ((u 5) * (c8 s u))) ∧ (((u 5) * (c8 s u)) ≤ ((6:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c11 s u), (c12 s u), (c16 s u), (c13 s u), (c14 s u), (c15 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 9, [
    .bin .mul 8 13,
    .bin .mul 9 16,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .una .rcp 16,
    .bin .mul 14 20,
    .bin .mul 21 21,
    .bin .sub 19 22,
    .bin .max 23 18,
    .una .sqrt 24,
    .bin .mul 17 25,
    .una .neg 26,
    .bin .mul 1 7,
    .bin .mul 12 15,
    .bin .add 28 29,
    .bin .mul 11 30,
    .bin .add 10 11,
    .bin .mul 12 32,
    .bin .add 7 33,
    .una .rcp 34,
    .bin .mul 31 35,
    .bin .sub 27 36,
    .ite .gt 37 18 27 36,
    .bin .sub 26 38,
    .ite .gt 39 18 38 26,
    .bin .sub 15 40,
    .bin .mul 1 10,
    .bin .sub 41 42,
    .bin .mul 10 12,
    .bin .add 7 44,
    .una .rcp 45,
    .bin .mul 43 46,
    .bin .mul 12 47,
    .bin .add 1 48,
    .bin .mul 12 49,
    .bin .add 0 50,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fe999999999999a (4) 5,
    .lit 0xbfe999999999999a (-4) 5,
    .bin .sub 54 0,
    .ite .gt 55 18 19 18,
    .bin .sub 19 56,
    .bin .sub 0 53,
    .ite .gt 58 18 18 57,
    .lit 0x4018000000000000 (6) 1,
    .lit 0xc018000000000000 (-6) 1,
    .bin .sub 61 1,
    .ite .gt 62 18 19 18,
    .bin .sub 19 63,
    .bin .sub 1 60,
    .ite .gt 65 18 18 64,
    .ite .gt 59 18 66 18,
    .una .neg 2,
    .ite .gt 68 18 19 18,
    .bin .sub 19 69,
    .bin .sub 2 19,
    .ite .gt 71 18 18 70,
    .ite .gt 67 18 72 18,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 74 7,
    .ite .gt 75 18 19 18,
    .bin .sub 19 76,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 7 78,
    .ite .gt 79 18 18 77,
    .ite .gt 73 18 80 18,
    .bin .sub 52 8,
    .ite .gt 82 18 19 18,
    .bin .sub 19 83,
    .lit 0x3ff3333333333333 (6) 5,
    .bin .sub 8 85,
    .ite .gt 86 18 18 84,
    .ite .gt 81 18 87 18,
    .lit 0x3f689374bc6a7efa (3) 1000,
    .bin .sub 89 9,
    .ite .gt 90 18 19 18,
    .bin .sub 19 91,
    .lit 0x3f9eb851eb851eb8 (3) 100,
    .bin .sub 9 93,
    .ite .gt 94 18 18 92,
    .ite .gt 88 18 95 18,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 97 10,
    .ite .gt 98 18 19 18,
    .bin .sub 19 99,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 10 101,
    .ite .gt 102 18 18 100,
    .ite .gt 96 18 103 18,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 105 11,
    .ite .gt 106 18 19 18,
    .bin .sub 19 107,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 11 109,
    .ite .gt 110 18 18 108,
    .ite .gt 104 18 111 18,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 113 12,
    .ite .gt 114 18 19 18,
    .bin .sub 19 115,
    .bin .sub 12 78,
    .ite .gt 117 18 18 116,
    .ite .gt 112 18 118 18,
    .bin .sub 19 13,
    .ite .gt 120 18 19 18,
    .bin .sub 19 121,
    .lit 0x4044000000000000 (40) 1,
    .bin .sub 13 123,
    .ite .gt 124 18 18 122,
    .ite .gt 119 18 125 18,
    .lit 0x403e000000000000 (30) 1,
    .lit 0xc03e000000000000 (-30) 1,
    .bin .sub 128 14,
    .ite .gt 129 18 19 18,
    .bin .sub 19 130,
    .bin .sub 14 127,
    .ite .gt 132 18 18 131,
    .ite .gt 126 18 133 18,
    .lit 0x3fe3333333333333 (3) 5,
    .lit 0xbfe3333333333333 (-3) 5,
    .bin .sub 136 15,
    .ite .gt 137 18 19 18,
    .bin .sub 19 138,
    .bin .sub 15 135,
    .ite .gt 140 18 18 139,
    .ite .gt 134 18 141 18,
    .bin .sub 55 50,
    .ite .gt 143 18 19 18,
    .bin .sub 19 144,
    .ite .gt 142 18 145 18,
    .bin .sub 53 0,
    .bin .sub 50 147,
    .ite .gt 148 18 19 18,
    .bin .sub 19 149,
    .ite .gt 146 18 150 18,
    .bin .sub 62 48,
    .ite .gt 152 18 19 18,
    .bin .sub 19 153,
    .ite .gt 151 18 154 18,
    .bin .sub 60 1,
    .bin .sub 48 156,
    .ite .gt 157 18 19 18,
    .bin .sub 19 158,
    .ite .gt 155 18 159 18,
    .una .abs 0,
    .una .abs 1,
    .bin .add 161 162,
    .una .abs 2,
    .bin .add 163 164,
    .una .abs 6,
    .bin .add 165 166,
    .una .abs 7,
    .bin .add 167 168,
    .una .abs 8,
    .bin .add 169 170,
    .una .abs 9,
    .bin .add 171 172,
    .una .abs 10,
    .bin .add 173 174,
    .una .abs 11,
    .bin .add 175 176,
    .una .abs 12,
    .bin .add 177 178,
    .una .abs 13,
    .bin .add 179 180,
    .una .abs 14,
    .bin .add 181 182,
    .una .abs 15,
    .bin .add 183 184,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 186 185,
    .ite .gt 187 18 19 18,
    .una .neg 6,
    .ite .gt 189 18 18 188,
    .ite .gt 6 18 18 190,
    .ite .gt 191 18 160 18,
    .ite .gt 192 18 51 0,
    .ite .gt 192 18 49 1,
    .una .abs 51,
    .bin .sub 52 195,
    .ite .gt 196 18 2 19,
    .ite .gt 192 18 197 2,
    .ite .gt 192 18 26 3,
    .ite .gt 192 18 40 4,
    .bin .mul 40 49,
    .bin .mul 49 49,
    .bin .mul 10 202,
    .bin .add 201 203,
    .ite .gt 192 18 204 5,
    .ite .gt 192 18 18 19,
    .lit 0xbfe999999999999a (-3602879701896397) 4503599627370496,
    .lit 0x3fe999999999999a (3602879701896397) 4503599627370496,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3ff3333333333333 (5404319552844595) 4503599627370496,
    .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976,
    .lit 0x3f9eb851eb851eb8 (1080863910568919) 36028797018963968,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0xbfe3333333333333 (-5404319552844595) 9007199254740992,
    .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992],
  [193, 194, 198, 199, 200, 205, 206], [⟨.ge, 0, 207⟩, ⟨.le, 0, 208⟩, ⟨.ge, 1, 61⟩, ⟨.le, 1, 60⟩, ⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 6, 18⟩, ⟨.le, 6, 18⟩, ⟨.ge, 7, 209⟩, ⟨.le, 7, 210⟩, ⟨.ge, 8, 52⟩, ⟨.le, 8, 211⟩, ⟨.ge, 9, 212⟩, ⟨.le, 9, 213⟩, ⟨.ge, 10, 214⟩, ⟨.le, 10, 101⟩, ⟨.ge, 11, 215⟩, ⟨.le, 11, 109⟩, ⟨.ge, 12, 216⟩, ⟨.le, 12, 210⟩, ⟨.ge, 13, 19⟩, ⟨.le, 13, 123⟩, ⟨.ge, 14, 128⟩, ⟨.le, 14, 127⟩, ⟨.ge, 15, 217⟩, ⟨.le, 15, 218⟩]⟩

def B0 : List Node := [.bin .mul 8 13, .bin .mul 9 16, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .una .rcp 16, .bin .mul 14 20, .bin .mul 21 21, .bin .sub 19 22, .bin .max 23 18, .una .sqrt 24, .bin .mul 17 25, .una .neg 26, .bin .mul 1 7, .bin .mul 12 15, .bin .add 28 29, .bin .mul 11 30, .bin .add 10 11, .bin .mul 12 32, .bin .add 7 33, .una .rcp 34, .bin .mul 31 35, .bin .sub 27 36, .ite .gt 37 18 27 36, .bin .sub 26 38, .ite .gt 39 18 38 26]
def B1 : List Node := [.bin .sub 15 40, .bin .mul 1 10, .bin .sub 41 42, .bin .mul 10 12, .bin .add 7 44, .una .rcp 45, .bin .mul 43 46, .bin .mul 12 47, .bin .add 1 48, .bin .mul 12 49, .bin .add 0 50, .lit 0x3fd0000000000000 (1) 4, .lit 0x3fe999999999999a (4) 5, .lit 0xbfe999999999999a (-4) 5, .bin .sub 54 0, .ite .gt 55 18 19 18, .bin .sub 19 56, .bin .sub 0 53, .ite .gt 58 18 18 57, .lit 0x4018000000000000 (6) 1, .lit 0xc018000000000000 (-6) 1, .bin .sub 61 1, .ite .gt 62 18 19 18, .bin .sub 19 63, .bin .sub 1 60]
def B2 : List Node := [.ite .gt 65 18 18 64, .ite .gt 59 18 66 18, .una .neg 2, .ite .gt 68 18 19 18, .bin .sub 19 69, .bin .sub 2 19, .ite .gt 71 18 18 70, .ite .gt 67 18 72 18, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 74 7, .ite .gt 75 18 19 18, .bin .sub 19 76, .lit 0x3fa999999999999a (1) 20, .bin .sub 7 78, .ite .gt 79 18 18 77, .ite .gt 73 18 80 18, .bin .sub 52 8, .ite .gt 82 18 19 18, .bin .sub 19 83, .lit 0x3ff3333333333333 (6) 5, .bin .sub 8 85, .ite .gt 86 18 18 84, .ite .gt 81 18 87 18, .lit 0x3f689374bc6a7efa (3) 1000, .bin .sub 89 9]
def B3 : List Node := [.ite .gt 90 18 19 18, .bin .sub 19 91, .lit 0x3f9eb851eb851eb8 (3) 100, .bin .sub 9 93, .ite .gt 94 18 18 92, .ite .gt 88 18 95 18, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 97 10, .ite .gt 98 18 19 18, .bin .sub 19 99, .lit 0x3fe0000000000000 (1) 2, .bin .sub 10 101, .ite .gt 102 18 18 100, .ite .gt 96 18 103 18, .lit 0x3fc999999999999a (1) 5, .bin .sub 105 11, .ite .gt 106 18 19 18, .bin .sub 19 107, .lit 0x4049000000000000 (50) 1, .bin .sub 11 109, .ite .gt 110 18 18 108, .ite .gt 104 18 111 18, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 113 12, .ite .gt 114 18 19 18]
def B4 : List Node := [.bin .sub 19 115, .bin .sub 12 78, .ite .gt 117 18 18 116, .ite .gt 112 18 118 18, .bin .sub 19 13, .ite .gt 120 18 19 18, .bin .sub 19 121, .lit 0x4044000000000000 (40) 1, .bin .sub 13 123, .ite .gt 124 18 18 122, .ite .gt 119 18 125 18, .lit 0x403e000000000000 (30) 1, .lit 0xc03e000000000000 (-30) 1, .bin .sub 128 14, .ite .gt 129 18 19 18, .bin .sub 19 130, .bin .sub 14 127, .ite .gt 132 18 18 131, .ite .gt 126 18 133 18, .lit 0x3fe3333333333333 (3) 5, .lit 0xbfe3333333333333 (-3) 5, .bin .sub 136 15, .ite .gt 137 18 19 18, .bin .sub 19 138, .bin .sub 15 135]
def B5 : List Node := [.ite .gt 140 18 18 139, .ite .gt 134 18 141 18, .bin .sub 55 50, .ite .gt 143 18 19 18, .bin .sub 19 144, .ite .gt 142 18 145 18, .bin .sub 53 0, .bin .sub 50 147, .ite .gt 148 18 19 18, .bin .sub 19 149, .ite .gt 146 18 150 18, .bin .sub 62 48, .ite .gt 152 18 19 18, .bin .sub 19 153, .ite .gt 151 18 154 18, .bin .sub 60 1, .bin .sub 48 156, .ite .gt 157 18 19 18, .bin .sub 19 158, .ite .gt 155 18 159 18, .una .abs 0, .una .abs 1, .bin .add 161 162, .una .abs 2, .bin .add 163 164]
def B6 : List Node := [.una .abs 6, .bin .add 165 166, .una .abs 7, .bin .add 167 168, .una .abs 8, .bin .add 169 170, .una .abs 9, .bin .add 171 172, .una .abs 10, .bin .add 173 174, .una .abs 11, .bin .add 175 176, .una .abs 12, .bin .add 177 178, .una .abs 13, .bin .add 179 180, .una .abs 14, .bin .add 181 182, .una .abs 15, .bin .add 183 184, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 186 185, .ite .gt 187 18 19 18, .una .neg 6, .ite .gt 189 18 18 188]
def B7 : List Node := [.ite .gt 6 18 18 190, .ite .gt 191 18 160 18, .ite .gt 192 18 51 0, .ite .gt 192 18 49 1, .una .abs 51, .bin .sub 52 195, .ite .gt 196 18 2 19, .ite .gt 192 18 197 2, .ite .gt 192 18 26 3, .ite .gt 192 18 40 4, .bin .mul 40 49, .bin .mul 49 49, .bin .mul 10 202, .bin .add 201 203, .ite .gt 192 18 204 5, .ite .gt 192 18 18 19, .lit 0xbfe999999999999a (-3602879701896397) 4503599627370496, .lit 0x3fe999999999999a (3602879701896397) 4503599627370496, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3ff3333333333333 (5404319552844595) 4503599627370496, .lit 0x3f689374bc6a7efa (3458764513820541) 1152921504606846976, .lit 0x3f9eb851eb851eb8 (1080863910568919) 36028797018963968, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984]
def B8 : List Node := [.lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0xbfe3333333333333 (-5404319552844595) 9007199254740992, .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992]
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
  state : ∀ k < 7, f k = s k
  input : ∀ k < 9, f (7 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 16 = f 8 * f 13 ∧ f 17 = f 9 * f 16 ∧ f 18 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 19 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = (f 16)⁻¹ ∧ f 21 = f 14 * f 20 ∧ f 22 = f 21 * f 21 ∧ f 23 = f 19 - f 22 ∧ f 24 = max (f 23) (f 18) ∧ f 25 = √(f 24) ∧ f 26 = f 17 * f 25 ∧ f 27 = -f 26 ∧ f 28 = f 1 * f 7 ∧ f 29 = f 12 * f 15 ∧ f 30 = f 28 + f 29 ∧ f 31 = f 11 * f 30 ∧ f 32 = f 10 + f 11 ∧ f 33 = f 12 * f 32 ∧ f 34 = f 7 + f 33 ∧ f 35 = (f 34)⁻¹ ∧ f 36 = f 31 * f 35 ∧ f 37 = f 27 - f 36 ∧ f 38 = sel (f 18 < f 37) (f 27) (f 36) ∧ f 39 = f 26 - f 38 ∧ f 40 = sel (f 18 < f 39) (f 38) (f 26) ∧ True := (k0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 8 * f 13 := (S0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 9 * f 16 := (S0 E).2.1
theorem r18 (E : Eqs s u f) : f 18 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (f 16)⁻¹ := (S0 E).2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 14 * f 20 := (S0 E).2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 21 * f 21 := (S0 E).2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 19 - f 22 := (S0 E).2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = max (f 23) (f 18) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = √(f 24) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 17 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = -f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 1 * f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 12 * f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 28 + f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 11 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 10 + f 11 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 12 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 7 + f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (f 34)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 31 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 27 - f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 18 < f 37) (f 27) (f 36) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 26 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 18 < f 39) (f 38) (f 26) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 41 = f 15 - f 40 ∧ f 42 = f 1 * f 10 ∧ f 43 = f 41 - f 42 ∧ f 44 = f 10 * f 12 ∧ f 45 = f 7 + f 44 ∧ f 46 = (f 45)⁻¹ ∧ f 47 = f 43 * f 46 ∧ f 48 = f 12 * f 47 ∧ f 49 = f 1 + f 48 ∧ f 50 = f 12 * f 49 ∧ f 51 = f 0 + f 50 ∧ f 52 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 53 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 54 = (((-4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 55 = f 54 - f 0 ∧ f 56 = sel (f 18 < f 55) (f 19) (f 18) ∧ f 57 = f 19 - f 56 ∧ f 58 = f 0 - f 53 ∧ f 59 = sel (f 18 < f 58) (f 18) (f 57) ∧ f 60 = (((6) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 61 = (((-6) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 62 = f 61 - f 1 ∧ f 63 = sel (f 18 < f 62) (f 19) (f 18) ∧ f 64 = f 19 - f 63 ∧ f 65 = f 1 - f 60 ∧ True := (k1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 15 - f 40 := (S1 E).1
theorem r42 (E : Eqs s u f) : f 42 = f 1 * f 10 := (S1 E).2.1
theorem r43 (E : Eqs s u f) : f 43 = f 41 - f 42 := (S1 E).2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 10 * f 12 := (S1 E).2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 7 + f 44 := (S1 E).2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = (f 45)⁻¹ := (S1 E).2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 43 * f 46 := (S1 E).2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 12 * f 47 := (S1 E).2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 1 + f 48 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 12 * f 49 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 0 + f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((-4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 54 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 18 < f 55) (f 19) (f 18) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 19 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 0 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 18 < f 58) (f 18) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((6) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((-6) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 61 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 18 < f 62) (f 19) (f 18) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 19 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 1 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 66 = sel (f 18 < f 65) (f 18) (f 64) ∧ f 67 = sel (f 18 < f 59) (f 66) (f 18) ∧ f 68 = -f 2 ∧ f 69 = sel (f 18 < f 68) (f 19) (f 18) ∧ f 70 = f 19 - f 69 ∧ f 71 = f 2 - f 19 ∧ f 72 = sel (f 18 < f 71) (f 18) (f 70) ∧ f 73 = sel (f 18 < f 67) (f 72) (f 18) ∧ f 74 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 75 = f 74 - f 7 ∧ f 76 = sel (f 18 < f 75) (f 19) (f 18) ∧ f 77 = f 19 - f 76 ∧ f 78 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 79 = f 7 - f 78 ∧ f 80 = sel (f 18 < f 79) (f 18) (f 77) ∧ f 81 = sel (f 18 < f 73) (f 80) (f 18) ∧ f 82 = f 52 - f 8 ∧ f 83 = sel (f 18 < f 82) (f 19) (f 18) ∧ f 84 = f 19 - f 83 ∧ f 85 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 86 = f 8 - f 85 ∧ f 87 = sel (f 18 < f 86) (f 18) (f 84) ∧ f 88 = sel (f 18 < f 81) (f 87) (f 18) ∧ f 89 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 90 = f 89 - f 9 ∧ True := (k2 E).1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 18 < f 65) (f 18) (f 64) := (S2 E).1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 18 < f 59) (f 66) (f 18) := (S2 E).2.1
theorem r68 (E : Eqs s u f) : f 68 = -f 2 := (S2 E).2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 18 < f 68) (f 19) (f 18) := (S2 E).2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 19 - f 69 := (S2 E).2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 2 - f 19 := (S2 E).2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 18 < f 71) (f 18) (f 70) := (S2 E).2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 18 < f 67) (f 72) (f 18) := (S2 E).2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 74 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 18 < f 75) (f 19) (f 18) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 19 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 7 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 18 < f 79) (f 18) (f 77) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 18 < f 73) (f 80) (f 18) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 52 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 18 < f 82) (f 19) (f 18) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 19 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = (((6) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 8 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 18 < f 86) (f 18) (f 84) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 18 < f 81) (f 87) (f 18) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((3) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 89 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 91 = sel (f 18 < f 90) (f 19) (f 18) ∧ f 92 = f 19 - f 91 ∧ f 93 = (((3) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 94 = f 9 - f 93 ∧ f 95 = sel (f 18 < f 94) (f 18) (f 92) ∧ f 96 = sel (f 18 < f 88) (f 95) (f 18) ∧ f 97 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 98 = f 97 - f 10 ∧ f 99 = sel (f 18 < f 98) (f 19) (f 18) ∧ f 100 = f 19 - f 99 ∧ f 101 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 102 = f 10 - f 101 ∧ f 103 = sel (f 18 < f 102) (f 18) (f 100) ∧ f 104 = sel (f 18 < f 96) (f 103) (f 18) ∧ f 105 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 106 = f 105 - f 11 ∧ f 107 = sel (f 18 < f 106) (f 19) (f 18) ∧ f 108 = f 19 - f 107 ∧ f 109 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 110 = f 11 - f 109 ∧ f 111 = sel (f 18 < f 110) (f 18) (f 108) ∧ f 112 = sel (f 18 < f 104) (f 111) (f 18) ∧ f 113 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 114 = f 113 - f 12 ∧ f 115 = sel (f 18 < f 114) (f 19) (f 18) ∧ True := (k3 E).1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 18 < f 90) (f 19) (f 18) := (S3 E).1
theorem r92 (E : Eqs s u f) : f 92 = f 19 - f 91 := (S3 E).2.1
theorem r93 (E : Eqs s u f) : f 93 = (((3) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 9 - f 93 := (S3 E).2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 18 < f 94) (f 18) (f 92) := (S3 E).2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 18 < f 88) (f 95) (f 18) := (S3 E).2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 97 - f 10 := (S3 E).2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 18 < f 98) (f 19) (f 18) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 19 - f 99 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 10 - f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 18 < f 102) (f 18) (f 100) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 18 < f 96) (f 103) (f 18) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 105 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 18 < f 106) (f 19) (f 18) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 19 - f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 11 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 18 < f 110) (f 18) (f 108) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 18 < f 104) (f 111) (f 18) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 113 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 18 < f 114) (f 19) (f 18) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 116 = f 19 - f 115 ∧ f 117 = f 12 - f 78 ∧ f 118 = sel (f 18 < f 117) (f 18) (f 116) ∧ f 119 = sel (f 18 < f 112) (f 118) (f 18) ∧ f 120 = f 19 - f 13 ∧ f 121 = sel (f 18 < f 120) (f 19) (f 18) ∧ f 122 = f 19 - f 121 ∧ f 123 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 124 = f 13 - f 123 ∧ f 125 = sel (f 18 < f 124) (f 18) (f 122) ∧ f 126 = sel (f 18 < f 119) (f 125) (f 18) ∧ f 127 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 128 = (((-30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 129 = f 128 - f 14 ∧ f 130 = sel (f 18 < f 129) (f 19) (f 18) ∧ f 131 = f 19 - f 130 ∧ f 132 = f 14 - f 127 ∧ f 133 = sel (f 18 < f 132) (f 18) (f 131) ∧ f 134 = sel (f 18 < f 126) (f 133) (f 18) ∧ f 135 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 136 = (((-3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 137 = f 136 - f 15 ∧ f 138 = sel (f 18 < f 137) (f 19) (f 18) ∧ f 139 = f 19 - f 138 ∧ f 140 = f 15 - f 135 ∧ True := (k4 E).1
theorem r116 (E : Eqs s u f) : f 116 = f 19 - f 115 := (S4 E).1
theorem r117 (E : Eqs s u f) : f 117 = f 12 - f 78 := (S4 E).2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 18 < f 117) (f 18) (f 116) := (S4 E).2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 18 < f 112) (f 118) (f 18) := (S4 E).2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 19 - f 13 := (S4 E).2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 18 < f 120) (f 19) (f 18) := (S4 E).2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 19 - f 121 := (S4 E).2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = (((40) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 13 - f 123 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 18 < f 124) (f 18) (f 122) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 18 < f 119) (f 125) (f 18) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((-30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 128 - f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 18 < f 129) (f 19) (f 18) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 19 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 14 - f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 18 < f 132) (f 18) (f 131) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 18 < f 126) (f 133) (f 18) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((-3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 136 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 18 < f 137) (f 19) (f 18) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 19 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 15 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 141 = sel (f 18 < f 140) (f 18) (f 139) ∧ f 142 = sel (f 18 < f 134) (f 141) (f 18) ∧ f 143 = f 55 - f 50 ∧ f 144 = sel (f 18 < f 143) (f 19) (f 18) ∧ f 145 = f 19 - f 144 ∧ f 146 = sel (f 18 < f 142) (f 145) (f 18) ∧ f 147 = f 53 - f 0 ∧ f 148 = f 50 - f 147 ∧ f 149 = sel (f 18 < f 148) (f 19) (f 18) ∧ f 150 = f 19 - f 149 ∧ f 151 = sel (f 18 < f 146) (f 150) (f 18) ∧ f 152 = f 62 - f 48 ∧ f 153 = sel (f 18 < f 152) (f 19) (f 18) ∧ f 154 = f 19 - f 153 ∧ f 155 = sel (f 18 < f 151) (f 154) (f 18) ∧ f 156 = f 60 - f 1 ∧ f 157 = f 48 - f 156 ∧ f 158 = sel (f 18 < f 157) (f 19) (f 18) ∧ f 159 = f 19 - f 158 ∧ f 160 = sel (f 18 < f 155) (f 159) (f 18) ∧ f 161 = |f 0| ∧ f 162 = |f 1| ∧ f 163 = f 161 + f 162 ∧ f 164 = |f 2| ∧ f 165 = f 163 + f 164 ∧ True := (k5 E).1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 18 < f 140) (f 18) (f 139) := (S5 E).1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 18 < f 134) (f 141) (f 18) := (S5 E).2.1
theorem r143 (E : Eqs s u f) : f 143 = f 55 - f 50 := (S5 E).2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 18 < f 143) (f 19) (f 18) := (S5 E).2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 19 - f 144 := (S5 E).2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 18 < f 142) (f 145) (f 18) := (S5 E).2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 53 - f 0 := (S5 E).2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 50 - f 147 := (S5 E).2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 18 < f 148) (f 19) (f 18) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 19 - f 149 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 18 < f 146) (f 150) (f 18) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 62 - f 48 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 18 < f 152) (f 19) (f 18) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 19 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 18 < f 151) (f 154) (f 18) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 60 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 48 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 18 < f 157) (f 19) (f 18) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 19 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 18 < f 155) (f 159) (f 18) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = |f 0| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = |f 1| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 161 + f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = |f 2| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 163 + f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 166 = |f 6| ∧ f 167 = f 165 + f 166 ∧ f 168 = |f 7| ∧ f 169 = f 167 + f 168 ∧ f 170 = |f 8| ∧ f 171 = f 169 + f 170 ∧ f 172 = |f 9| ∧ f 173 = f 171 + f 172 ∧ f 174 = |f 10| ∧ f 175 = f 173 + f 174 ∧ f 176 = |f 11| ∧ f 177 = f 175 + f 176 ∧ f 178 = |f 12| ∧ f 179 = f 177 + f 178 ∧ f 180 = |f 13| ∧ f 181 = f 179 + f 180 ∧ f 182 = |f 14| ∧ f 183 = f 181 + f 182 ∧ f 184 = |f 15| ∧ f 185 = f 183 + f 184 ∧ f 186 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 187 = f 186 - f 185 ∧ f 188 = sel (f 18 < f 187) (f 19) (f 18) ∧ f 189 = -f 6 ∧ f 190 = sel (f 18 < f 189) (f 18) (f 188) ∧ True := (k6 E).1
theorem r166 (E : Eqs s u f) : f 166 = |f 6| := (S6 E).1
theorem r167 (E : Eqs s u f) : f 167 = f 165 + f 166 := (S6 E).2.1
theorem r168 (E : Eqs s u f) : f 168 = |f 7| := (S6 E).2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 167 + f 168 := (S6 E).2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 8| := (S6 E).2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 169 + f 170 := (S6 E).2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = |f 9| := (S6 E).2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 171 + f 172 := (S6 E).2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 173 + f 174 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 175 + f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 177 + f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 179 + f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 181 + f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = |f 15| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 183 + f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 186 - f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 18 < f 187) (f 19) (f 18) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = -f 6 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 18 < f 189) (f 18) (f 188) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 191 = sel (f 18 < f 6) (f 18) (f 190) ∧ f 192 = sel (f 18 < f 191) (f 160) (f 18) ∧ f 193 = sel (f 18 < f 192) (f 51) (f 0) ∧ f 194 = sel (f 18 < f 192) (f 49) (f 1) ∧ f 195 = |f 51| ∧ f 196 = f 52 - f 195 ∧ f 197 = sel (f 18 < f 196) (f 2) (f 19) ∧ f 198 = sel (f 18 < f 192) (f 197) (f 2) ∧ f 199 = sel (f 18 < f 192) (f 26) (f 3) ∧ f 200 = sel (f 18 < f 192) (f 40) (f 4) ∧ f 201 = f 40 * f 49 ∧ f 202 = f 49 * f 49 ∧ f 203 = f 10 * f 202 ∧ f 204 = f 201 + f 203 ∧ f 205 = sel (f 18 < f 192) (f 204) (f 5) ∧ f 206 = sel (f 18 < f 192) (f 18) (f 19) ∧ f 207 = (((-3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 208 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 209 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 210 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 211 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 212 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 213 = (((1080863910568919) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 214 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 215 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ True := (k7 E).1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 18 < f 6) (f 18) (f 190) := (S7 E).1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 18 < f 191) (f 160) (f 18) := (S7 E).2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 18 < f 192) (f 51) (f 0) := (S7 E).2.2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 18 < f 192) (f 49) (f 1) := (S7 E).2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 51| := (S7 E).2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 52 - f 195 := (S7 E).2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 18 < f 196) (f 2) (f 19) := (S7 E).2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 18 < f 192) (f 197) (f 2) := (S7 E).2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 18 < f 192) (f 26) (f 3) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 18 < f 192) (f 40) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 40 * f 49 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 49 * f 49 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = f 10 * f 202 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 201 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 18 < f 192) (f 204) (f 5) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 18 < f 192) (f 18) (f 19) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = (((-3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = (((5404319552844595) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = (((3458764513820541) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = (((1080863910568919) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 216 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 217 = (((-5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 218 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ True := a8 E
theorem r216 (E : Eqs s u f) : f 216 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).1
theorem r217 (E : Eqs s u f) : f 217 = (((-5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.1
theorem r218 (E : Eqs s u f) : f 218 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.1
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
theorem n18 (E : Eqs s u f) : f 18 = (0:ℝ) := lit_of (r18 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (1:ℝ) := lit_of (r19 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (1/4:ℝ) := lit_of (r52 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (4/5:ℝ) := lit_of (r53 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (-4/5:ℝ) := lit_of (r54 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (6:ℝ) := lit_of (r60 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (-6:ℝ) := lit_of (r61 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (1/10000:ℝ) := lit_of (r74 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (1/20:ℝ) := lit_of (r78 E) (by norm_num)
theorem n85 (E : Eqs s u f) : f 85 = (6/5:ℝ) := lit_of (r85 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (3/1000:ℝ) := lit_of (r89 E) (by norm_num)
theorem n93 (E : Eqs s u f) : f 93 = (3/100:ℝ) := lit_of (r93 E) (by norm_num)
theorem n97 (E : Eqs s u f) : f 97 = (1/1000:ℝ) := lit_of (r97 E) (by norm_num)
theorem n101 (E : Eqs s u f) : f 101 = (1/2:ℝ) := lit_of (r101 E) (by norm_num)
theorem n105 (E : Eqs s u f) : f 105 = (1/5:ℝ) := lit_of (r105 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (50:ℝ) := lit_of (r109 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (1/100000:ℝ) := lit_of (r113 E) (by norm_num)
theorem n123 (E : Eqs s u f) : f 123 = (40:ℝ) := lit_of (r123 E) (by norm_num)
theorem n127 (E : Eqs s u f) : f 127 = (30:ℝ) := lit_of (r127 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (-30:ℝ) := lit_of (r128 E) (by norm_num)
theorem n135 (E : Eqs s u f) : f 135 = (3/5:ℝ) := lit_of (r135 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (-3/5:ℝ) := lit_of (r136 E) (by norm_num)
theorem n186 (E : Eqs s u f) : f 186 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r186 E) (by norm_num)
theorem n207 (E : Eqs s u f) : f 207 = (-3602879701896397/4503599627370496:ℝ) := lit_of (r207 E) (by norm_num)
theorem n208 (E : Eqs s u f) : f 208 = (3602879701896397/4503599627370496:ℝ) := lit_of (r208 E) (by norm_num)
theorem n209 (E : Eqs s u f) : f 209 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r209 E) (by norm_num)
theorem n210 (E : Eqs s u f) : f 210 = (3602879701896397/72057594037927936:ℝ) := lit_of (r210 E) (by norm_num)
theorem n211 (E : Eqs s u f) : f 211 = (5404319552844595/4503599627370496:ℝ) := lit_of (r211 E) (by norm_num)
theorem n212 (E : Eqs s u f) : f 212 = (3458764513820541/1152921504606846976:ℝ) := lit_of (r212 E) (by norm_num)
theorem n213 (E : Eqs s u f) : f 213 = (1080863910568919/36028797018963968:ℝ) := lit_of (r213 E) (by norm_num)
theorem n214 (E : Eqs s u f) : f 214 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r214 E) (by norm_num)
theorem n215 (E : Eqs s u f) : f 215 = (3602879701896397/18014398509481984:ℝ) := lit_of (r215 E) (by norm_num)
theorem n216 (E : Eqs s u f) : f 216 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r216 E) (by norm_num)
theorem n217 (E : Eqs s u f) : f 217 = (-5404319552844595/9007199254740992:ℝ) := lit_of (r217 E) (by norm_num)
theorem n218 (E : Eqs s u f) : f 218 = (5404319552844595/9007199254740992:ℝ) := lit_of (r218 E) (by norm_num)
def P56 (f : ℕ → ℝ) : Prop := (f 18 < f 55)
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_if (r56 E) (n19 E) (n18 E) Iff.rfl
def P57 (f : ℕ → ℝ) : Prop := ¬P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_not (r57 E) (n19 E) (b56 E)
def P59 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 58) ∧ P57 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and_not (r59 E) Iff.rfl (n18 E) (b57 E)
def P63 (f : ℕ → ℝ) : Prop := (f 18 < f 62)
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_if (r63 E) (n19 E) (n18 E) Iff.rfl
def P64 (f : ℕ → ℝ) : Prop := ¬P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_not (r64 E) (n19 E) (b63 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 65) ∧ P64 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n18 E) (b64 E)
def P67 (f : ℕ → ℝ) : Prop := P59 f ∧ P66 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and (r67 E) ((gt_zero (n18 E) rfl).trans (says_pos (b59 E))) (b66 E) (n18 E)
def P69 (f : ℕ → ℝ) : Prop := (f 18 < f 68)
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_if (r69 E) (n19 E) (n18 E) Iff.rfl
def P70 (f : ℕ → ℝ) : Prop := ¬P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_not (r70 E) (n19 E) (b69 E)
def P72 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 71) ∧ P70 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and_not (r72 E) Iff.rfl (n18 E) (b70 E)
def P73 (f : ℕ → ℝ) : Prop := P67 f ∧ P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and (r73 E) ((gt_zero (n18 E) rfl).trans (says_pos (b67 E))) (b72 E) (n18 E)
def P76 (f : ℕ → ℝ) : Prop := (f 18 < f 75)
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_if (r76 E) (n19 E) (n18 E) Iff.rfl
def P77 (f : ℕ → ℝ) : Prop := ¬P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_not (r77 E) (n19 E) (b76 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 79) ∧ P77 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n18 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := P73 f ∧ P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and (r81 E) ((gt_zero (n18 E) rfl).trans (says_pos (b73 E))) (b80 E) (n18 E)
def P83 (f : ℕ → ℝ) : Prop := (f 18 < f 82)
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_if (r83 E) (n19 E) (n18 E) Iff.rfl
def P84 (f : ℕ → ℝ) : Prop := ¬P83 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_not (r84 E) (n19 E) (b83 E)
def P87 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 86) ∧ P84 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and_not (r87 E) Iff.rfl (n18 E) (b84 E)
def P88 (f : ℕ → ℝ) : Prop := P81 f ∧ P87 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and (r88 E) ((gt_zero (n18 E) rfl).trans (says_pos (b81 E))) (b87 E) (n18 E)
def P91 (f : ℕ → ℝ) : Prop := (f 18 < f 90)
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_if (r91 E) (n19 E) (n18 E) Iff.rfl
def P92 (f : ℕ → ℝ) : Prop := ¬P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_not (r92 E) (n19 E) (b91 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 94) ∧ P92 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n18 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := P88 f ∧ P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and (r96 E) ((gt_zero (n18 E) rfl).trans (says_pos (b88 E))) (b95 E) (n18 E)
def P99 (f : ℕ → ℝ) : Prop := (f 18 < f 98)
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_if (r99 E) (n19 E) (n18 E) Iff.rfl
def P100 (f : ℕ → ℝ) : Prop := ¬P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_not (r100 E) (n19 E) (b99 E)
def P103 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 102) ∧ P100 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and_not (r103 E) Iff.rfl (n18 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := P96 f ∧ P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and (r104 E) ((gt_zero (n18 E) rfl).trans (says_pos (b96 E))) (b103 E) (n18 E)
def P107 (f : ℕ → ℝ) : Prop := (f 18 < f 106)
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_if (r107 E) (n19 E) (n18 E) Iff.rfl
def P108 (f : ℕ → ℝ) : Prop := ¬P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_not (r108 E) (n19 E) (b107 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 110) ∧ P108 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n18 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := P104 f ∧ P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and (r112 E) ((gt_zero (n18 E) rfl).trans (says_pos (b104 E))) (b111 E) (n18 E)
def P115 (f : ℕ → ℝ) : Prop := (f 18 < f 114)
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_if (r115 E) (n19 E) (n18 E) Iff.rfl
def P116 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_not (r116 E) (n19 E) (b115 E)
def P118 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 117) ∧ P116 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and_not (r118 E) Iff.rfl (n18 E) (b116 E)
def P119 (f : ℕ → ℝ) : Prop := P112 f ∧ P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and (r119 E) ((gt_zero (n18 E) rfl).trans (says_pos (b112 E))) (b118 E) (n18 E)
def P121 (f : ℕ → ℝ) : Prop := (f 18 < f 120)
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_if (r121 E) (n19 E) (n18 E) Iff.rfl
def P122 (f : ℕ → ℝ) : Prop := ¬P121 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_not (r122 E) (n19 E) (b121 E)
def P125 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 124) ∧ P122 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and_not (r125 E) Iff.rfl (n18 E) (b122 E)
def P126 (f : ℕ → ℝ) : Prop := P119 f ∧ P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and (r126 E) ((gt_zero (n18 E) rfl).trans (says_pos (b119 E))) (b125 E) (n18 E)
def P130 (f : ℕ → ℝ) : Prop := (f 18 < f 129)
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_if (r130 E) (n19 E) (n18 E) Iff.rfl
def P131 (f : ℕ → ℝ) : Prop := ¬P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_not (r131 E) (n19 E) (b130 E)
def P133 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 132) ∧ P131 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and_not (r133 E) Iff.rfl (n18 E) (b131 E)
def P134 (f : ℕ → ℝ) : Prop := P126 f ∧ P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and (r134 E) ((gt_zero (n18 E) rfl).trans (says_pos (b126 E))) (b133 E) (n18 E)
def P138 (f : ℕ → ℝ) : Prop := (f 18 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n19 E) (n18 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n19 E) (b138 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 140) ∧ P139 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n18 E) (b139 E)
def P142 (f : ℕ → ℝ) : Prop := P134 f ∧ P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and (r142 E) ((gt_zero (n18 E) rfl).trans (says_pos (b134 E))) (b141 E) (n18 E)
def P144 (f : ℕ → ℝ) : Prop := (f 18 < f 143)
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_if (r144 E) (n19 E) (n18 E) Iff.rfl
def P145 (f : ℕ → ℝ) : Prop := ¬P144 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_not (r145 E) (n19 E) (b144 E)
def P146 (f : ℕ → ℝ) : Prop := P142 f ∧ P145 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and (r146 E) ((gt_zero (n18 E) rfl).trans (says_pos (b142 E))) (b145 E) (n18 E)
def P149 (f : ℕ → ℝ) : Prop := (f 18 < f 148)
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_if (r149 E) (n19 E) (n18 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_not (r150 E) (n19 E) (b149 E)
def P151 (f : ℕ → ℝ) : Prop := P146 f ∧ P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_and (r151 E) ((gt_zero (n18 E) rfl).trans (says_pos (b146 E))) (b150 E) (n18 E)
def P153 (f : ℕ → ℝ) : Prop := (f 18 < f 152)
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_if (r153 E) (n19 E) (n18 E) Iff.rfl
def P154 (f : ℕ → ℝ) : Prop := ¬P153 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_not (r154 E) (n19 E) (b153 E)
def P155 (f : ℕ → ℝ) : Prop := P151 f ∧ P154 f
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_and (r155 E) ((gt_zero (n18 E) rfl).trans (says_pos (b151 E))) (b154 E) (n18 E)
def P158 (f : ℕ → ℝ) : Prop := (f 18 < f 157)
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_if (r158 E) (n19 E) (n18 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_not (r159 E) (n19 E) (b158 E)
def P160 (f : ℕ → ℝ) : Prop := P155 f ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and (r160 E) ((gt_zero (n18 E) rfl).trans (says_pos (b155 E))) (b159 E) (n18 E)
def P188 (f : ℕ → ℝ) : Prop := (f 18 < f 187)
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_if (r188 E) (n19 E) (n18 E) Iff.rfl
def P190 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 189) ∧ P188 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_and_not (r190 E) Iff.rfl (n18 E) (b188 E)
def P191 (f : ℕ → ℝ) : Prop := ¬(f 18 < f 6) ∧ P190 f
theorem b191 (E : Eqs s u f) : Says (f 191) (P191 f) := says_and_not (r191 E) Iff.rfl (n18 E) (b190 E)
def P192 (f : ℕ → ℝ) : Prop := P191 f ∧ P160 f
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_and (r192 E) ((gt_zero (n18 E) rfl).trans (says_pos (b191 E))) (b160 E) (n18 E)
def P206 (f : ℕ → ℝ) : Prop := ¬P192 f
theorem b206 (E : Eqs s u f) : Says (f 206) (P206 f) := says_unless (r206 E) (n18 E) (n19 E) ((gt_zero (n18 E) rfl).trans (says_pos (b192 E)))
noncomputable def p55 (s u : ℕ → ℝ) : ℝ := ((-4/5:ℝ) - (s 0))
theorem t55 (E : Eqs s u f) : f 55 = (p55 s u) := (sub_of (r55 E) (n54 E) (l0 E))
theorem g0 (E : Eqs s u f) : ¬(f 18 < f 55) ↔ ((-4/5:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (t55 E)))
theorem g1 (E : Eqs s u f) : ¬(f 18 < f 58) ↔ ((s 0) ≤ (4/5:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r58 E) (l0 E) (n53 E))))
noncomputable def p62 (s u : ℕ → ℝ) : ℝ := ((-6:ℝ) - (s 1))
theorem t62 (E : Eqs s u f) : f 62 = (p62 s u) := (sub_of (r62 E) (n61 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 18 < f 62) ↔ ((-6:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (t62 E)))
theorem g3 (E : Eqs s u f) : ¬(f 18 < f 65) ↔ ((s 1) ≤ (6:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r65 E) (l1 E) (n60 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 18 < f 68) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff ((neg_of (r68 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 18 < f 71) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r71 E) (l2 E) (n19 E))))
theorem g6 (E : Eqs s u f) : ¬(f 18 < f 75) ↔ ((1/10000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r75 E) (n74 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 18 < f 79) ↔ ((u 0) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r79 E) (l7 E) (n78 E))))
theorem g8 (E : Eqs s u f) : ¬(f 18 < f 82) ↔ ((1/4:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r82 E) (n52 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 18 < f 86) ↔ ((u 1) ≤ (6/5:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r86 E) (l8 E) (n85 E))))
theorem g10 (E : Eqs s u f) : ¬(f 18 < f 90) ↔ ((3/1000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r90 E) (n89 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 18 < f 94) ↔ ((u 2) ≤ (3/100:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r94 E) (l9 E) (n93 E))))
theorem g12 (E : Eqs s u f) : ¬(f 18 < f 98) ↔ ((1/1000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r98 E) (n97 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 18 < f 102) ↔ ((u 3) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r102 E) (l10 E) (n101 E))))
theorem g14 (E : Eqs s u f) : ¬(f 18 < f 106) ↔ ((1/5:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r106 E) (n105 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 18 < f 110) ↔ ((u 4) ≤ (50:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r110 E) (l11 E) (n109 E))))
theorem g16 (E : Eqs s u f) : ¬(f 18 < f 114) ↔ ((1/100000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r114 E) (n113 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 18 < f 117) ↔ ((u 5) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r117 E) (l12 E) (n78 E))))
theorem g18 (E : Eqs s u f) : ¬(f 18 < f 120) ↔ ((1:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r120 E) (n19 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 18 < f 124) ↔ ((u 6) ≤ (40:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r124 E) (l13 E) (n123 E))))
theorem g20 (E : Eqs s u f) : ¬(f 18 < f 129) ↔ ((-30:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r129 E) (n128 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 18 < f 132) ↔ ((u 7) ≤ (30:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r132 E) (l14 E) (n127 E))))
theorem g22 (E : Eqs s u f) : ¬(f 18 < f 137) ↔ ((-3/5:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r137 E) (n136 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 18 < f 140) ↔ ((u 8) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r140 E) (l15 E) (n135 E))))
theorem g24 (E : Eqs s u f) : ¬(f 18 < f 189) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff ((neg_of (r189 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 18 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem t16 (E : Eqs s u f) : f 16 = (c0 s u) := (mul_of (r16 E) (l8 E) (l13 E))
theorem t17 (E : Eqs s u f) : f 17 = (c1 s u) := (mul_of (r17 E) (l9 E) (t16 E))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((u 7) * ((c0 s u)⁻¹))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (l14 E) (rcp_of (r20 E) (t16 E)))
theorem e2 (x0 x1 : ℝ) : ((1:ℝ) - ((x0 * (x1⁻¹)) * (x0 * (x1⁻¹)))) = ((1:ℝ) - ((x0 / x1) ^ 2)) := by field_identity
theorem t24 (E : Eqs s u f) : f 24 = (c2 s u) := ((max_of (r24 E) ((sub_of (r23 E) (n19 E) (mul_of (r22 E) (t21 E) (t21 E))).trans (e2 (u 7) (c0 s u))) (n18 E)).trans (max_comm _ _))
theorem t25 (E : Eqs s u f) : f 25 = (c3 s u) := (sqrt_of (r25 E) (t24 E))
theorem t26 (E : Eqs s u f) : f 26 = (c4 s u) := (mul_of (r26 E) (t17 E) (t25 E))
noncomputable def p27 (s u : ℕ → ℝ) : ℝ := (-(c4 s u))
theorem t27 (E : Eqs s u f) : f 27 = (p27 s u) := (neg_of (r27 E) (t26 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x1 * x0) + (x2 * x3)) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c5 s u) := ((add_of (r30 E) (mul_of (r28 E) (l1 E) (l7 E)) (mul_of (r29 E) (l12 E) (l15 E))).trans (e3 (s 1) (u 0) (u 5) (u 8)))
theorem e4 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) * ((x2 + (x3 * (x4 + x0)))⁻¹)) = ((x0 * x1) / (x2 + (x3 * (x4 + x0)))) := by field_identity
theorem t36 (E : Eqs s u f) : f 36 = (c6 s u) := ((mul_of (r36 E) (mul_of (r31 E) (l11 E) (t30 E)) (rcp_of (r35 E) (add_of (r34 E) (l7 E) (mul_of (r33 E) (l12 E) (add_of (r32 E) (l10 E) (l11 E)))))).trans (e4 (u 4) (c5 s u) (u 0) (u 5) (u 3)))
theorem t38 (E : Eqs s u f) : f 38 = (max (-(c4 s u)) (c6 s u)) := ((max_sel (r38 E) (n18 E) (sub_of (r37 E) (t27 E) (t36 E)) (t27 E) (t36 E)))
theorem t40 (E : Eqs s u f) : f 40 = (c7 s u) := ((min_sel (r40 E) (n18 E) (sub_of (r39 E) (t26 E) (t38 E)) (t38 E) (t26 E)))
theorem e5 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 - x1) - (x2 * x3)) * ((x4 + (x3 * x5))⁻¹)) = (((x0 - x1) - (x3 * x2)) / (x4 + (x5 * x3))) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c8 s u) := ((mul_of (r47 E) (sub_of (r43 E) (sub_of (r41 E) (l15 E) (t40 E)) (mul_of (r42 E) (l1 E) (l10 E))) (rcp_of (r46 E) (add_of (r45 E) (l7 E) (mul_of (r44 E) (l10 E) (l12 E))))).trans (e5 (u 8) (c7 s u) (s 1) (u 3) (u 0) (u 5)))
noncomputable def p48 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c8 s u))
theorem t48 (E : Eqs s u f) : f 48 = (p48 s u) := (mul_of (r48 E) (l12 E) (t47 E))
theorem t49 (E : Eqs s u f) : f 49 = (c9 s u) := (add_of (r49 E) (l1 E) (t48 E))
noncomputable def p50 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c9 s u))
theorem t50 (E : Eqs s u f) : f 50 = (p50 s u) := (mul_of (r50 E) (l12 E) (t49 E))
theorem g26 (E : Eqs s u f) : ¬(f 18 < f 143) ↔ (((-4/5:ℝ) - (s 0)) ≤ ((u 5) * (c10 s u))) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r143 E) (t55 E) (t50 E))))
theorem g27 (E : Eqs s u f) : ¬(f 18 < f 148) ↔ (((u 5) * (c10 s u)) ≤ ((4/5:ℝ) - (s 0))) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r148 E) (t50 E) (sub_of (r147 E) (n53 E) (l0 E)))))
theorem g28 (E : Eqs s u f) : ¬(f 18 < f 152) ↔ (((-6:ℝ) - (s 1)) ≤ ((u 5) * (c8 s u))) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r152 E) (t62 E) (t48 E))))
theorem g29 (E : Eqs s u f) : ¬(f 18 < f 157) ↔ (((u 5) * (c8 s u)) ≤ ((6:ℝ) - (s 1))) := ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r157 E) (t48 E) (sub_of (r156 E) (n60 E) (l1 E)))))
theorem m161 (E : Eqs s u f) (h : Valid s u) : f 161 ≤ (4/5:ℝ) := abs_le_of (r161 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m162 (E : Eqs s u f) (h : Valid s u) : f 162 ≤ (6:ℝ) := abs_le_of (r162 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m163 (E : Eqs s u f) (h : Valid s u) : f 163 ≤ (34/5:ℝ) := add_bound (r163 E) (m161 E h) (m162 E h) (by norm_num)
theorem m164 (E : Eqs s u f) (h : Valid s u) : f 164 ≤ (1:ℝ) := abs_le_of (r164 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (39/5:ℝ) := add_bound (r165 E) (m163 E h) (m164 E h) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (0:ℝ) := abs_le_of (r166 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (39/5:ℝ) := add_bound (r167 E) (m165 E h) (m166 E h) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (1/20:ℝ) := abs_le_of (r168 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (157/20:ℝ) := add_bound (r169 E) (m167 E h) (m168 E h) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (6/5:ℝ) := abs_le_of (r170 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (181/20:ℝ) := add_bound (r171 E) (m169 E h) (m170 E h) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (3/100:ℝ) := abs_le_of (r172 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (227/25:ℝ) := add_bound (r173 E) (m171 E h) (m172 E h) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (1/2:ℝ) := abs_le_of (r174 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (479/50:ℝ) := add_bound (r175 E) (m173 E h) (m174 E h) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (50:ℝ) := abs_le_of (r176 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (2979/50:ℝ) := add_bound (r177 E) (m175 E h) (m176 E h) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (1/20:ℝ) := abs_le_of (r178 E) (l12 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (5963/100:ℝ) := add_bound (r179 E) (m177 E h) (m178 E h) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (40:ℝ) := abs_le_of (r180 E) (l13 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (9963/100:ℝ) := add_bound (r181 E) (m179 E h) (m180 E h) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (30:ℝ) := abs_le_of (r182 E) (l14 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (12963/100:ℝ) := add_bound (r183 E) (m181 E h) (m182 E h) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (3/5:ℝ) := abs_le_of (r184 E) (l15 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (13023/100:ℝ) := add_bound (r185 E) (m183 E h) (m184 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P192 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q37) (And.intro ((g1 E).1 q36) (And.intro ((g2 E).1 q39) (And.intro ((g3 E).1 q38) (And.intro ((g4 E).1 q41) (And.intro ((g5 E).1 q40) (And.intro ((g6 E).1 q43) ((g7 E).1 q42)))))))) (And.intro (And.intro ((g8 E).1 q45) (And.intro ((g9 E).1 q44) (And.intro ((g10 E).1 q47) (And.intro ((g11 E).1 q46) (And.intro ((g12 E).1 q49) (And.intro ((g13 E).1 q48) (And.intro ((g14 E).1 q51) ((g15 E).1 q50)))))))) (And.intro ((g16 E).1 q53) (And.intro ((g17 E).1 q52) (And.intro ((g18 E).1 q55) (And.intro ((g19 E).1 q54) (And.intro ((g20 E).1 q57) (And.intro ((g21 E).1 q56) (And.intro ((g22 E).1 q59) ((g23 E).1 q58)))))))))) (And.intro ((g24 E).1 q4) (And.intro ((g25 E).1 q2) (And.intro ((g26 E).1 q13) (And.intro ((g27 E).1 q11) (And.intro ((g28 E).1 q9) ((g29 E).1 q7)))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P192 f := by
  have v59 : P59 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v66 : P66 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v67 : P67 f := And.intro v59 v66
  have v72 : P72 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v73 : P73 f := And.intro v67 v72
  have v80 : P80 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v81 : P81 f := And.intro v73 v80
  have v87 : P87 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v88 : P88 f := And.intro v81 v87
  have v95 : P95 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v96 : P96 f := And.intro v88 v95
  have v103 : P103 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v104 : P104 f := And.intro v96 v103
  have v111 : P111 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v112 : P112 f := And.intro v104 v111
  have v118 : P118 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v119 : P119 f := And.intro v112 v118
  have v125 : P125 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v126 : P126 f := And.intro v119 v125
  have v133 : P133 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v134 : P134 f := And.intro v126 v133
  have v141 : P141 f := And.intro ((g23 E).2 h.1.2.2.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.2.2.2.2.2.2.1)
  have v142 : P142 f := And.intro v134 v141
  have v146 : P146 f := And.intro v142 ((g26 E).2 h.2.2.2.1)
  have v151 : P151 f := And.intro v146 ((g27 E).2 h.2.2.2.2.1)
  have v155 : P155 f := And.intro v151 ((g28 E).2 h.2.2.2.2.2.1)
  have v160 : P160 f := And.intro v155 ((g29 E).2 h.2.2.2.2.2.2)
  have v190 : P190 f := And.intro ((g24 E).2 h.2.1) ((gt_zero (n18 E) rfl).2 (fits (r187 E) (n186 E) (m185 E h) (by norm_num)))
  have v191 : P191 f := And.intro ((g25 E).2 h.2.2.1) v190
  have v192 : P192 f := And.intro v191 v160
  exact v192
theorem valid (E : Eqs s u f) : f 18 < f 192 ↔ Valid s u :=
  ((gt_zero (n18 E) rfl).trans (says_pos (b192 E))).trans ⟨back E, forth E⟩
theorem t51 (E : Eqs s u f) : f 51 = (c11 s u) := (add_of (r51 E) (l0 E) (t50 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 193 = (c11 s u) := (pick_yes (r193 E) (valid E) h).trans (t51 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 193 = (s 0) := (pick_no (r193 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 194 = (c12 s u) := (pick_yes (r194 E) (valid E) h).trans (t49 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 194 = (s 1) := (pick_no (r194 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t195 (E : Eqs s u f) : f 195 = (abs (c11 s u)) := (abs_of (r195 E) (t51 E))
theorem t197 (E : Eqs s u f) : f 197 = (c16 s u) := (unless_of (r197 E) ((not_congr (gt_zero (n18 E) rfl)).trans (le_iff (sub_of (r196 E) (n52 E) (t195 E)))) (l2 E) (n19 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 198 = (c16 s u) := (pick_yes (r198 E) (valid E) h).trans (t197 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 198 = (s 2) := (pick_no (r198 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 199 = (c13 s u) := (pick_yes (r199 E) (valid E) h).trans (t26 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 199 = (s 3) := (pick_no (r199 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 200 = (c14 s u) := (pick_yes (r200 E) (valid E) h).trans (t40 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 200 = (s 4) := (pick_no (r200 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e6 (x0 x1 x2 : ℝ) : ((x0 * x1) + (x2 * (x1 * x1))) = ((x0 * x1) + (x2 * (x1 ^ 2))) := by field_identity
theorem t204 (E : Eqs s u f) : f 204 = (c15 s u) := ((add_of (r204 E) (mul_of (r201 E) (t40 E) (t49 E)) (mul_of (r203 E) (l10 E) (mul_of (r202 E) (t49 E) (t49 E)))).trans (e6 (c7 s u) (c9 s u) (u 3)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 205 = (c15 s u) := (pick_yes (r205 E) (valid E) h).trans (t204 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 205 = (s 5) := (pick_no (r205 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 206 = (0:ℝ) := (pick_yes (r206 E) (valid E) h).trans (n18 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 206 = (1:ℝ) := (pick_no (r206 E) (valid E) h).trans (n19 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 842292651555894075383285748162896319222768027541058851114104848384 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 48559659024951362389033666977934507394967821727380970246438912 k = true → prog.defR s u k := closed_sound (C := 48559659024951362389033666977934507394967821727380970246438912) (K := []) (N := [16, 34, 45]) (R := [24]) wf (by decide +kernel) trivial (And.intro (ne_of (t16 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) h.1.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1))))) (And.intro (ne_of (add_of (r34 (eqs s u)) (l7 (eqs s u)) (mul_of (r33 (eqs s u)) (l12 (eqs s u)) (add_of (r32 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.2.2.2.2.2.2.1)))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l10 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1))))) trivial))) (And.intro (nn_of (t24 (eqs s u)) (show (0:ℝ) ≤ (c2 s u) from (le_max_of_le_left (le_refl (0:ℝ))))) trivial)
theorem d146 (s u : ℕ → ℝ) : prog.defR s u 146 := (defR_ite (k := 130) (c := .gt) (a := 142) (b := 18) (x := 145) (y := 18) wf (by decide +kernel) (by decide +kernel) (dU s u 142 (by decide +kernel) (by decide +kernel)) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 78052608194857180995375014010564260612997120) (K := []) (N := [16, 34, 45]) (R := [24]) wf (by decide +kernel) trivial (And.intro (ne_of (t16 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.2.2)))))) (And.intro (ne_of (add_of (r34 (eqs s u)) (l7 (eqs s u)) (mul_of (r33 (eqs s u)) (l12 (eqs s u)) (add_of (r32 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l10 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b142 (eqs s u)))).1 t0).1.1.1.2.2)))))) trivial))) (And.intro (nn_of (t24 (eqs s u)) (show (0:ℝ) ≤ (c2 s u) from (le_max_of_le_left (le_refl (0:ℝ))))) trivial) 145 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 18 (by decide +kernel) (by decide +kernel))))
theorem d151 (s u : ℕ → ℝ) : prog.defR s u 151 := (defR_ite (k := 135) (c := .gt) (a := 146) (b := 18) (x := 150) (y := 18) wf (by decide +kernel) (by decide +kernel) (d146 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 2676089423823674776984286192729062379786010624) (K := []) (N := [16, 34, 45]) (R := [24]) wf (by decide +kernel) trivial (And.intro (ne_of (t16 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.2.2)))))) (And.intro (ne_of (add_of (r34 (eqs s u)) (l7 (eqs s u)) (mul_of (r33 (eqs s u)) (l12 (eqs s u)) (add_of (r32 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l10 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b146 (eqs s u)))).1 t0).1.1.1.1.2.2)))))) trivial))) (And.intro (nn_of (t24 (eqs s u)) (show (0:ℝ) ≤ (c2 s u) from (le_max_of_le_left (le_refl (0:ℝ))))) trivial) 150 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 18 (by decide +kernel) (by decide +kernel))))
theorem d155 (s u : ℕ → ℝ) : prog.defR s u 155 := (defR_ite (k := 139) (c := .gt) (a := 151) (b := 18) (x := 154) (y := 18) wf (by decide +kernel) (by decide +kernel) (d151 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 39962935395766876669632007151503955796311343104) (K := []) (N := [16, 34, 45]) (R := [24]) wf (by decide +kernel) trivial (And.intro (ne_of (t16 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.2.2)))))) (And.intro (ne_of (add_of (r34 (eqs s u)) (l7 (eqs s u)) (mul_of (r33 (eqs s u)) (l12 (eqs s u)) (add_of (r32 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l10 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b151 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))) trivial))) (And.intro (nn_of (t24 (eqs s u)) (show (0:ℝ) ≤ (c2 s u) from (le_max_of_le_left (le_refl (0:ℝ))))) trivial) 154 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 18 (by decide +kernel) (by decide +kernel))))
theorem d160 (s u : ℕ → ℝ) : prog.defR s u 160 := (defR_ite (k := 144) (c := .gt) (a := 155) (b := 18) (x := 159) (y := 18) wf (by decide +kernel) (by decide +kernel) (d155 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1370157784997721485815954530672668815381996961792) (K := []) (N := [16, 34, 45]) (R := [24]) wf (by decide +kernel) trivial (And.intro (ne_of (t16 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))))) (And.intro (ne_of (add_of (r34 (eqs s u)) (l7 (eqs s u)) (mul_of (r33 (eqs s u)) (l12 (eqs s u)) (add_of (r32 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))))))) (And.intro (ne_of (add_of (r45 (eqs s u)) (l7 (eqs s u)) (mul_of (r44 (eqs s u)) (l10 (eqs s u)) (l12 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n18 (eqs s u)) rfl).trans (says_pos (b155 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))))) trivial))) (And.intro (nn_of (t24 (eqs s u)) (show (0:ℝ) ≤ (c2 s u) from (le_max_of_le_left (le_refl (0:ℝ))))) trivial) 159 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 18 (by decide +kernel) (by decide +kernel))))
theorem d192 (s u : ℕ → ℝ) : prog.defR s u 192 := (defR_ite (k := 176) (c := .gt) (a := 191) (b := 18) (x := 160) (y := 18) wf (by decide +kernel) (by decide +kernel) (dU s u 191 (by decide +kernel) (by decide +kernel)) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t0 => (d160 s u)) (fun t0 => (dU s u 18 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 51 := dV h 51 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 177) (c := .gt) (a := 192) (b := 18) (x := 51) (y := 0) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 49 := dV h 49 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 178) (c := .gt) (a := 192) (b := 18) (x := 49) (y := 1) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 197 := dV h 197 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 182) (c := .gt) (a := 192) (b := 18) (x := 197) (y := 2) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 26 := dV h 26 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 183) (c := .gt) (a := 192) (b := 18) (x := 26) (y := 3) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 40 := dV h 40 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 184) (c := .gt) (a := 192) (b := 18) (x := 40) (y := 4) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 204 := dV h 204 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 189) (c := .gt) (a := 192) (b := 18) (x := 204) (y := 5) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 18 := dV h 18 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 190) (c := .gt) (a := 192) (b := 18) (x := 18) (y := 19) wf (by decide +kernel) (by decide +kernel) (d192 s u) (dU s u 18 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 19 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 9 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 9 6 Valid next := judged

#print axioms verdict
