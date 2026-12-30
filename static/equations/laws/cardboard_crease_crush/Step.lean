import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract cardboard_crease_crush, SHA-256 c55cd7257f941b57f7ec689c98488d93c70f961f39ccd9bde803cd93c0805118. `s j` are the states, `u k` the inputs:
(s 0) u_box
(s 1) u_spring
(s 2) E_crush
(s 3) stage2_engaged
(s 4) F_bct1
(s 5) F_press
(s 6) invalid
(u 0) L_act
(u 1) L_tot
(u 2) u_offset
(u 3) ECT
(u 4) D_ortho
(u 5) c_mckee
(u 6) k_press
(u 7) c_crush
(u 8) dt
(u 9) v_head
(u 10) g_stage2
-/

/-- p_panel -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (Real.sqrt ((u 3) * (u 4)))
/-- F_cap1 -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 5) * (c0 s u)) * ((u 0) / (u 1)))
/-- F_wall2 -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 5) * (c0 s u)) * (u 10))
/-- F_wall -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (sel ((u 2) ≤ (s 0)) (c2 s u) (c1 s u))
/-- dt_vh -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 8) * (u 9))
/-- us_trial -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c4 s u))
/-- F_over -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (max (((u 6) * (c5 s u)) - (c3 s u)) (0:ℝ))
/-- dub -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((u 8) * (c6 s u)) / ((u 7) + ((u 8) * (u 6))))
/-- dus -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((c4 s u) - (c7 s u))
/-- ub_next -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c7 s u))
/-- us_next -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c8 s u))
/-- F_end -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c10 s u))
/-- dE -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((c11 s u) * (c7 s u))
/-- E_next -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c12 s u))
/-- next.u_box -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.u_spring -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (c10 s u)
/-- next.E_crush -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c13 s u)
/-- next.F_bct1 -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- next.F_press -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c11 s u)
/-- next.stage2_engaged -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (sel ((u 2) ≤ (c14 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/20:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1/20:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (5000:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/5:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (4:ℝ)) ∧ ((2/5:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (6:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/20:ℝ)) ∧ ((1000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (25000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (50:ℝ)) ∧ ((3/2:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (6:ℝ)) ∧ ((20000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (2000000:ℝ)) ∧ ((500:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (200000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/10000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1/20:ℝ)) ∧ ((0:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/2:ℝ)) ∧ ((1/2:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ ((u 0) ≤ (u 1)) ∧ ((c7 s u) ≤ ((3/20:ℝ) - (s 0))) ∧ (((0:ℝ) - (s 1)) ≤ (c8 s u)) ∧ ((c8 s u) ≤ ((1/20:ℝ) - (s 1))) ∧ ((c12 s u) ≤ ((5000:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c14 s u), (c15 s u), (c16 s u), (c19 s u), (c17 s u), (c18 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 11, [
    .bin .mul 15 16,
    .bin .add 1 18,
    .bin .mul 13 19,
    .bin .sub 9 0,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .mul 10 11,
    .una .sqrt 23,
    .bin .mul 12 24,
    .bin .mul 17 25,
    .una .rcp 8,
    .bin .mul 7 27,
    .bin .mul 25 28,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 21 30 29 26,
    .bin .sub 20 31,
    .bin .max 32 30,
    .bin .mul 15 33,
    .bin .mul 13 15,
    .bin .add 14 35,
    .una .rcp 36,
    .bin .mul 34 37,
    .bin .add 0 38,
    .bin .sub 18 38,
    .bin .add 1 40,
    .bin .mul 13 41,
    .bin .mul 38 42,
    .una .neg 0,
    .ite .gt 44 30 22 30,
    .bin .sub 22 45,
    .lit 0x3fc3333333333333 (3) 20,
    .bin .sub 0 47,
    .ite .gt 48 30 30 46,
    .una .neg 1,
    .ite .gt 50 30 22 30,
    .bin .sub 22 51,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 1 53,
    .ite .gt 54 30 30 52,
    .ite .gt 49 30 55 30,
    .una .neg 2,
    .ite .gt 57 30 22 30,
    .bin .sub 22 58,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 2 60,
    .ite .gt 61 30 30 59,
    .ite .gt 56 30 62 30,
    .una .neg 3,
    .ite .gt 64 30 22 30,
    .bin .sub 22 65,
    .bin .sub 3 22,
    .ite .gt 67 30 30 66,
    .ite .gt 63 30 68 30,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 70 7,
    .ite .gt 71 30 22 30,
    .bin .sub 22 72,
    .lit 0x4010000000000000 (4) 1,
    .bin .sub 7 74,
    .ite .gt 75 30 30 73,
    .ite .gt 69 30 76 30,
    .lit 0x3fd999999999999a (2) 5,
    .bin .sub 78 8,
    .ite .gt 79 30 22 30,
    .bin .sub 22 80,
    .lit 0x4018000000000000 (6) 1,
    .bin .sub 8 82,
    .ite .gt 83 30 30 81,
    .ite .gt 77 30 84 30,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 86 9,
    .ite .gt 87 30 22 30,
    .bin .sub 22 88,
    .bin .sub 9 53,
    .ite .gt 90 30 30 89,
    .ite .gt 85 30 91 30,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 93 10,
    .ite .gt 94 30 22 30,
    .bin .sub 22 95,
    .lit 0x40d86a0000000000 (25000) 1,
    .bin .sub 10 97,
    .ite .gt 98 30 30 96,
    .ite .gt 92 30 99 30,
    .bin .sub 53 11,
    .ite .gt 101 30 22 30,
    .bin .sub 22 102,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 11 104,
    .ite .gt 105 30 30 103,
    .ite .gt 100 30 106 30,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .sub 108 12,
    .ite .gt 109 30 22 30,
    .bin .sub 22 110,
    .bin .sub 12 82,
    .ite .gt 112 30 30 111,
    .ite .gt 107 30 113 30,
    .lit 0x40d3880000000000 (20000) 1,
    .bin .sub 115 13,
    .ite .gt 116 30 22 30,
    .bin .sub 22 117,
    .lit 0x413e848000000000 (2000000) 1,
    .bin .sub 13 119,
    .ite .gt 120 30 30 118,
    .ite .gt 114 30 121 30,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 123 14,
    .ite .gt 124 30 22 30,
    .bin .sub 22 125,
    .lit 0x41086a0000000000 (200000) 1,
    .bin .sub 14 127,
    .ite .gt 128 30 30 126,
    .ite .gt 122 30 129 30,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 131 15,
    .ite .gt 132 30 22 30,
    .bin .sub 22 133,
    .bin .sub 15 53,
    .ite .gt 135 30 30 134,
    .ite .gt 130 30 136 30,
    .una .neg 16,
    .ite .gt 138 30 22 30,
    .bin .sub 22 139,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 16 141,
    .ite .gt 142 30 30 140,
    .ite .gt 137 30 143 30,
    .bin .sub 141 17,
    .ite .gt 145 30 22 30,
    .bin .sub 22 146,
    .bin .sub 17 22,
    .ite .gt 148 30 30 147,
    .ite .gt 144 30 149 30,
    .bin .sub 7 8,
    .ite .gt 151 30 30 150,
    .bin .sub 47 0,
    .bin .sub 38 153,
    .ite .gt 154 30 22 30,
    .bin .sub 22 155,
    .ite .gt 152 30 156 30,
    .bin .sub 50 40,
    .bin .sub 53 1,
    .bin .sub 40 159,
    .ite .gt 160 30 22 30,
    .bin .sub 22 161,
    .ite .gt 158 30 30 162,
    .ite .gt 157 30 163 30,
    .bin .sub 60 2,
    .bin .sub 43 165,
    .ite .gt 166 30 22 30,
    .bin .sub 22 167,
    .ite .gt 164 30 168 30,
    .una .abs 0,
    .una .abs 1,
    .bin .add 170 171,
    .una .abs 2,
    .bin .add 172 173,
    .una .abs 3,
    .bin .add 174 175,
    .una .abs 6,
    .bin .add 176 177,
    .una .abs 7,
    .bin .add 178 179,
    .una .abs 8,
    .bin .add 180 181,
    .una .abs 9,
    .bin .add 182 183,
    .una .abs 10,
    .bin .add 184 185,
    .una .abs 11,
    .bin .add 186 187,
    .una .abs 12,
    .bin .add 188 189,
    .una .abs 13,
    .bin .add 190 191,
    .una .abs 14,
    .bin .add 192 193,
    .una .abs 15,
    .bin .add 194 195,
    .una .abs 16,
    .bin .add 196 197,
    .una .abs 17,
    .bin .add 198 199,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 201 200,
    .ite .gt 202 30 22 30,
    .una .neg 6,
    .ite .gt 204 30 30 203,
    .ite .gt 6 30 30 205,
    .ite .gt 206 30 169 30,
    .ite .gt 207 30 39 0,
    .ite .gt 207 30 41 1,
    .bin .add 2 43,
    .ite .gt 207 30 210 2,
    .bin .sub 9 39,
    .ite .gt 212 30 3 22,
    .ite .gt 207 30 213 3,
    .ite .gt 207 30 29 4,
    .ite .gt 207 30 42 5,
    .ite .gt 207 30 30 22,
    .lit 0x3fc3333333333333 (5404319552844595) 36028797018963968,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3fd999999999999a (3602879701896397) 9007199254740992,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464],
  [208, 209, 211, 214, 215, 216, 217], [⟨.ge, 0, 30⟩, ⟨.le, 0, 218⟩, ⟨.ge, 1, 30⟩, ⟨.le, 1, 219⟩, ⟨.ge, 2, 30⟩, ⟨.le, 2, 60⟩, ⟨.ge, 3, 30⟩, ⟨.le, 3, 22⟩, ⟨.ge, 6, 30⟩, ⟨.le, 6, 30⟩, ⟨.ge, 7, 220⟩, ⟨.le, 7, 74⟩, ⟨.ge, 8, 221⟩, ⟨.le, 8, 82⟩, ⟨.ge, 9, 222⟩, ⟨.le, 9, 219⟩, ⟨.ge, 10, 93⟩, ⟨.le, 10, 97⟩, ⟨.ge, 11, 219⟩, ⟨.le, 11, 104⟩, ⟨.ge, 12, 108⟩, ⟨.le, 12, 82⟩, ⟨.ge, 13, 115⟩, ⟨.le, 13, 119⟩, ⟨.ge, 14, 123⟩, ⟨.le, 14, 127⟩, ⟨.ge, 15, 223⟩, ⟨.le, 15, 219⟩, ⟨.ge, 16, 30⟩, ⟨.le, 16, 141⟩, ⟨.ge, 17, 141⟩, ⟨.le, 17, 22⟩]⟩

def B0 : List Node := [.bin .mul 15 16, .bin .add 1 18, .bin .mul 13 19, .bin .sub 9 0, .lit 0x3ff0000000000000 (1) 1, .bin .mul 10 11, .una .sqrt 23, .bin .mul 12 24, .bin .mul 17 25, .una .rcp 8, .bin .mul 7 27, .bin .mul 25 28, .lit 0x0000000000000000 (0) 1, .ite .gt 21 30 29 26, .bin .sub 20 31, .bin .max 32 30, .bin .mul 15 33, .bin .mul 13 15, .bin .add 14 35, .una .rcp 36, .bin .mul 34 37, .bin .add 0 38, .bin .sub 18 38, .bin .add 1 40, .bin .mul 13 41]
def B1 : List Node := [.bin .mul 38 42, .una .neg 0, .ite .gt 44 30 22 30, .bin .sub 22 45, .lit 0x3fc3333333333333 (3) 20, .bin .sub 0 47, .ite .gt 48 30 30 46, .una .neg 1, .ite .gt 50 30 22 30, .bin .sub 22 51, .lit 0x3fa999999999999a (1) 20, .bin .sub 1 53, .ite .gt 54 30 30 52, .ite .gt 49 30 55 30, .una .neg 2, .ite .gt 57 30 22 30, .bin .sub 22 58, .lit 0x40b3880000000000 (5000) 1, .bin .sub 2 60, .ite .gt 61 30 30 59, .ite .gt 56 30 62 30, .una .neg 3, .ite .gt 64 30 22 30, .bin .sub 22 65, .bin .sub 3 22]
def B2 : List Node := [.ite .gt 67 30 30 66, .ite .gt 63 30 68 30, .lit 0x3fc999999999999a (1) 5, .bin .sub 70 7, .ite .gt 71 30 22 30, .bin .sub 22 72, .lit 0x4010000000000000 (4) 1, .bin .sub 7 74, .ite .gt 75 30 30 73, .ite .gt 69 30 76 30, .lit 0x3fd999999999999a (2) 5, .bin .sub 78 8, .ite .gt 79 30 22 30, .bin .sub 22 80, .lit 0x4018000000000000 (6) 1, .bin .sub 8 82, .ite .gt 83 30 30 81, .ite .gt 77 30 84 30, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 86 9, .ite .gt 87 30 22 30, .bin .sub 22 88, .bin .sub 9 53, .ite .gt 90 30 30 89, .ite .gt 85 30 91 30]
def B3 : List Node := [.lit 0x408f400000000000 (1000) 1, .bin .sub 93 10, .ite .gt 94 30 22 30, .bin .sub 22 95, .lit 0x40d86a0000000000 (25000) 1, .bin .sub 10 97, .ite .gt 98 30 30 96, .ite .gt 92 30 99 30, .bin .sub 53 11, .ite .gt 101 30 22 30, .bin .sub 22 102, .lit 0x4049000000000000 (50) 1, .bin .sub 11 104, .ite .gt 105 30 30 103, .ite .gt 100 30 106 30, .lit 0x3ff8000000000000 (3) 2, .bin .sub 108 12, .ite .gt 109 30 22 30, .bin .sub 22 110, .bin .sub 12 82, .ite .gt 112 30 30 111, .ite .gt 107 30 113 30, .lit 0x40d3880000000000 (20000) 1, .bin .sub 115 13, .ite .gt 116 30 22 30]
def B4 : List Node := [.bin .sub 22 117, .lit 0x413e848000000000 (2000000) 1, .bin .sub 13 119, .ite .gt 120 30 30 118, .ite .gt 114 30 121 30, .lit 0x407f400000000000 (500) 1, .bin .sub 123 14, .ite .gt 124 30 22 30, .bin .sub 22 125, .lit 0x41086a0000000000 (200000) 1, .bin .sub 14 127, .ite .gt 128 30 30 126, .ite .gt 122 30 129 30, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 131 15, .ite .gt 132 30 22 30, .bin .sub 22 133, .bin .sub 15 53, .ite .gt 135 30 30 134, .ite .gt 130 30 136 30, .una .neg 16, .ite .gt 138 30 22 30, .bin .sub 22 139, .lit 0x3fe0000000000000 (1) 2, .bin .sub 16 141]
def B5 : List Node := [.ite .gt 142 30 30 140, .ite .gt 137 30 143 30, .bin .sub 141 17, .ite .gt 145 30 22 30, .bin .sub 22 146, .bin .sub 17 22, .ite .gt 148 30 30 147, .ite .gt 144 30 149 30, .bin .sub 7 8, .ite .gt 151 30 30 150, .bin .sub 47 0, .bin .sub 38 153, .ite .gt 154 30 22 30, .bin .sub 22 155, .ite .gt 152 30 156 30, .bin .sub 50 40, .bin .sub 53 1, .bin .sub 40 159, .ite .gt 160 30 22 30, .bin .sub 22 161, .ite .gt 158 30 30 162, .ite .gt 157 30 163 30, .bin .sub 60 2, .bin .sub 43 165, .ite .gt 166 30 22 30]
def B6 : List Node := [.bin .sub 22 167, .ite .gt 164 30 168 30, .una .abs 0, .una .abs 1, .bin .add 170 171, .una .abs 2, .bin .add 172 173, .una .abs 3, .bin .add 174 175, .una .abs 6, .bin .add 176 177, .una .abs 7, .bin .add 178 179, .una .abs 8, .bin .add 180 181, .una .abs 9, .bin .add 182 183, .una .abs 10, .bin .add 184 185, .una .abs 11, .bin .add 186 187, .una .abs 12, .bin .add 188 189, .una .abs 13, .bin .add 190 191]
def B7 : List Node := [.una .abs 14, .bin .add 192 193, .una .abs 15, .bin .add 194 195, .una .abs 16, .bin .add 196 197, .una .abs 17, .bin .add 198 199, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 201 200, .ite .gt 202 30 22 30, .una .neg 6, .ite .gt 204 30 30 203, .ite .gt 6 30 30 205, .ite .gt 206 30 169 30, .ite .gt 207 30 39 0, .ite .gt 207 30 41 1, .bin .add 2 43, .ite .gt 207 30 210 2, .bin .sub 9 39, .ite .gt 212 30 3 22, .ite .gt 207 30 213 3, .ite .gt 207 30 29 4, .ite .gt 207 30 42 5, .ite .gt 207 30 30 22]
def B8 : List Node := [.lit 0x3fc3333333333333 (5404319552844595) 36028797018963968, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3fd999999999999a (3602879701896397) 9007199254740992, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464]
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
  input : ∀ k < 11, f (7 + k) = u k
  rows : Rows f T0 18
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 18 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 18 ∧ Rows f T1 43 := rows_append B0 T1 18 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 43 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 43 ∧ Rows f T2 68 := rows_append B1 T2 43 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 68 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 68 ∧ Rows f T3 93 := rows_append B2 T3 68 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 93 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 93 ∧ Rows f T4 118 := rows_append B3 T4 93 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 118 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 118 ∧ Rows f T5 143 := rows_append B4 T5 118 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 143 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 143 ∧ Rows f T6 168 := rows_append B5 T6 143 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 168 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 168 ∧ Rows f T7 193 := rows_append B6 T7 168 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 193 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 193 ∧ Rows f T8 218 := rows_append B7 T8 193 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 218 := (k7 E).2
theorem S0 (E : Eqs s u f) : f 18 = f 15 * f 16 ∧ f 19 = f 1 + f 18 ∧ f 20 = f 13 * f 19 ∧ f 21 = f 9 - f 0 ∧ f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = f 10 * f 11 ∧ f 24 = √(f 23) ∧ f 25 = f 12 * f 24 ∧ f 26 = f 17 * f 25 ∧ f 27 = (f 8)⁻¹ ∧ f 28 = f 7 * f 27 ∧ f 29 = f 25 * f 28 ∧ f 30 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 31 = sel (f 30 < f 21) (f 29) (f 26) ∧ f 32 = f 20 - f 31 ∧ f 33 = max (f 32) (f 30) ∧ f 34 = f 15 * f 33 ∧ f 35 = f 13 * f 15 ∧ f 36 = f 14 + f 35 ∧ f 37 = (f 36)⁻¹ ∧ f 38 = f 34 * f 37 ∧ f 39 = f 0 + f 38 ∧ f 40 = f 18 - f 38 ∧ f 41 = f 1 + f 40 ∧ f 42 = f 13 * f 41 ∧ True := (k0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 15 * f 16 := (S0 E).1
theorem r19 (E : Eqs s u f) : f 19 = f 1 + f 18 := (S0 E).2.1
theorem r20 (E : Eqs s u f) : f 20 = f 13 * f 19 := (S0 E).2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 9 - f 0 := (S0 E).2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 10 * f 11 := (S0 E).2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = √(f 23) := (S0 E).2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 12 * f 24 := (S0 E).2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 17 * f 25 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (f 8)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 7 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 25 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 30 < f 21) (f 29) (f 26) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 20 - f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = max (f 32) (f 30) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 15 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 13 * f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 14 + f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (f 36)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 34 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 0 + f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 18 - f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 1 + f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 13 * f 41 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 43 = f 38 * f 42 ∧ f 44 = -f 0 ∧ f 45 = sel (f 30 < f 44) (f 22) (f 30) ∧ f 46 = f 22 - f 45 ∧ f 47 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 48 = f 0 - f 47 ∧ f 49 = sel (f 30 < f 48) (f 30) (f 46) ∧ f 50 = -f 1 ∧ f 51 = sel (f 30 < f 50) (f 22) (f 30) ∧ f 52 = f 22 - f 51 ∧ f 53 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 54 = f 1 - f 53 ∧ f 55 = sel (f 30 < f 54) (f 30) (f 52) ∧ f 56 = sel (f 30 < f 49) (f 55) (f 30) ∧ f 57 = -f 2 ∧ f 58 = sel (f 30 < f 57) (f 22) (f 30) ∧ f 59 = f 22 - f 58 ∧ f 60 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 61 = f 2 - f 60 ∧ f 62 = sel (f 30 < f 61) (f 30) (f 59) ∧ f 63 = sel (f 30 < f 56) (f 62) (f 30) ∧ f 64 = -f 3 ∧ f 65 = sel (f 30 < f 64) (f 22) (f 30) ∧ f 66 = f 22 - f 65 ∧ f 67 = f 3 - f 22 ∧ True := (k1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 38 * f 42 := (S1 E).1
theorem r44 (E : Eqs s u f) : f 44 = -f 0 := (S1 E).2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 30 < f 44) (f 22) (f 30) := (S1 E).2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 22 - f 45 := (S1 E).2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((3) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 0 - f 47 := (S1 E).2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 30 < f 48) (f 30) (f 46) := (S1 E).2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = -f 1 := (S1 E).2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 30 < f 50) (f 22) (f 30) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 22 - f 51 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 30 < f 54) (f 30) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 30 < f 49) (f 55) (f 30) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 30 < f 57) (f 22) (f 30) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 22 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 2 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 30 < f 61) (f 30) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 30 < f 56) (f 62) (f 30) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = -f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 30 < f 64) (f 22) (f 30) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 22 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 3 - f 22 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 68 = sel (f 30 < f 67) (f 30) (f 66) ∧ f 69 = sel (f 30 < f 63) (f 68) (f 30) ∧ f 70 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 71 = f 70 - f 7 ∧ f 72 = sel (f 30 < f 71) (f 22) (f 30) ∧ f 73 = f 22 - f 72 ∧ f 74 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 75 = f 7 - f 74 ∧ f 76 = sel (f 30 < f 75) (f 30) (f 73) ∧ f 77 = sel (f 30 < f 69) (f 76) (f 30) ∧ f 78 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 79 = f 78 - f 8 ∧ f 80 = sel (f 30 < f 79) (f 22) (f 30) ∧ f 81 = f 22 - f 80 ∧ f 82 = (((6) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 83 = f 8 - f 82 ∧ f 84 = sel (f 30 < f 83) (f 30) (f 81) ∧ f 85 = sel (f 30 < f 77) (f 84) (f 30) ∧ f 86 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 87 = f 86 - f 9 ∧ f 88 = sel (f 30 < f 87) (f 22) (f 30) ∧ f 89 = f 22 - f 88 ∧ f 90 = f 9 - f 53 ∧ f 91 = sel (f 30 < f 90) (f 30) (f 89) ∧ f 92 = sel (f 30 < f 85) (f 91) (f 30) ∧ True := (k2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 30 < f 67) (f 30) (f 66) := (S2 E).1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 30 < f 63) (f 68) (f 30) := (S2 E).2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 70 - f 7 := (S2 E).2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 30 < f 71) (f 22) (f 30) := (S2 E).2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 22 - f 72 := (S2 E).2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 7 - f 74 := (S2 E).2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 30 < f 75) (f 30) (f 73) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 30 < f 69) (f 76) (f 30) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((2) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 78 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 30 < f 79) (f 22) (f 30) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 22 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((6) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 8 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 30 < f 83) (f 30) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 30 < f 77) (f 84) (f 30) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 86 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 30 < f 87) (f 22) (f 30) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 22 - f 88 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 9 - f 53 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 30 < f 90) (f 30) (f 89) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 30 < f 85) (f 91) (f 30) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 93 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 94 = f 93 - f 10 ∧ f 95 = sel (f 30 < f 94) (f 22) (f 30) ∧ f 96 = f 22 - f 95 ∧ f 97 = (((25000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 98 = f 10 - f 97 ∧ f 99 = sel (f 30 < f 98) (f 30) (f 96) ∧ f 100 = sel (f 30 < f 92) (f 99) (f 30) ∧ f 101 = f 53 - f 11 ∧ f 102 = sel (f 30 < f 101) (f 22) (f 30) ∧ f 103 = f 22 - f 102 ∧ f 104 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 105 = f 11 - f 104 ∧ f 106 = sel (f 30 < f 105) (f 30) (f 103) ∧ f 107 = sel (f 30 < f 100) (f 106) (f 30) ∧ f 108 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 109 = f 108 - f 12 ∧ f 110 = sel (f 30 < f 109) (f 22) (f 30) ∧ f 111 = f 22 - f 110 ∧ f 112 = f 12 - f 82 ∧ f 113 = sel (f 30 < f 112) (f 30) (f 111) ∧ f 114 = sel (f 30 < f 107) (f 113) (f 30) ∧ f 115 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 116 = f 115 - f 13 ∧ f 117 = sel (f 30 < f 116) (f 22) (f 30) ∧ True := (k3 E).1
theorem r93 (E : Eqs s u f) : f 93 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).1
theorem r94 (E : Eqs s u f) : f 94 = f 93 - f 10 := (S3 E).2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 30 < f 94) (f 22) (f 30) := (S3 E).2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 22 - f 95 := (S3 E).2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = (((25000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 10 - f 97 := (S3 E).2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 30 < f 98) (f 30) (f 96) := (S3 E).2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 30 < f 92) (f 99) (f 30) := (S3 E).2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 53 - f 11 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 30 < f 101) (f 22) (f 30) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 22 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 11 - f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 30 < f 105) (f 30) (f 103) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 30 < f 100) (f 106) (f 30) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 108 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 30 < f 109) (f 22) (f 30) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 22 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 12 - f 82 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 30 < f 112) (f 30) (f 111) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 30 < f 107) (f 113) (f 30) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 115 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 30 < f 116) (f 22) (f 30) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 118 = f 22 - f 117 ∧ f 119 = (((2000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 120 = f 13 - f 119 ∧ f 121 = sel (f 30 < f 120) (f 30) (f 118) ∧ f 122 = sel (f 30 < f 114) (f 121) (f 30) ∧ f 123 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 124 = f 123 - f 14 ∧ f 125 = sel (f 30 < f 124) (f 22) (f 30) ∧ f 126 = f 22 - f 125 ∧ f 127 = (((200000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 128 = f 14 - f 127 ∧ f 129 = sel (f 30 < f 128) (f 30) (f 126) ∧ f 130 = sel (f 30 < f 122) (f 129) (f 30) ∧ f 131 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 132 = f 131 - f 15 ∧ f 133 = sel (f 30 < f 132) (f 22) (f 30) ∧ f 134 = f 22 - f 133 ∧ f 135 = f 15 - f 53 ∧ f 136 = sel (f 30 < f 135) (f 30) (f 134) ∧ f 137 = sel (f 30 < f 130) (f 136) (f 30) ∧ f 138 = -f 16 ∧ f 139 = sel (f 30 < f 138) (f 22) (f 30) ∧ f 140 = f 22 - f 139 ∧ f 141 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 142 = f 16 - f 141 ∧ True := (k4 E).1
theorem r118 (E : Eqs s u f) : f 118 = f 22 - f 117 := (S4 E).1
theorem r119 (E : Eqs s u f) : f 119 = (((2000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.1
theorem r120 (E : Eqs s u f) : f 120 = f 13 - f 119 := (S4 E).2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 30 < f 120) (f 30) (f 118) := (S4 E).2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 30 < f 114) (f 121) (f 30) := (S4 E).2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 123 - f 14 := (S4 E).2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 30 < f 124) (f 22) (f 30) := (S4 E).2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 22 - f 125 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = (((200000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 14 - f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 30 < f 128) (f 30) (f 126) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 30 < f 122) (f 129) (f 30) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 131 - f 15 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 30 < f 132) (f 22) (f 30) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 22 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 15 - f 53 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 30 < f 135) (f 30) (f 134) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 30 < f 130) (f 136) (f 30) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = -f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 30 < f 138) (f 22) (f 30) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 22 - f 139 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 16 - f 141 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 143 = sel (f 30 < f 142) (f 30) (f 140) ∧ f 144 = sel (f 30 < f 137) (f 143) (f 30) ∧ f 145 = f 141 - f 17 ∧ f 146 = sel (f 30 < f 145) (f 22) (f 30) ∧ f 147 = f 22 - f 146 ∧ f 148 = f 17 - f 22 ∧ f 149 = sel (f 30 < f 148) (f 30) (f 147) ∧ f 150 = sel (f 30 < f 144) (f 149) (f 30) ∧ f 151 = f 7 - f 8 ∧ f 152 = sel (f 30 < f 151) (f 30) (f 150) ∧ f 153 = f 47 - f 0 ∧ f 154 = f 38 - f 153 ∧ f 155 = sel (f 30 < f 154) (f 22) (f 30) ∧ f 156 = f 22 - f 155 ∧ f 157 = sel (f 30 < f 152) (f 156) (f 30) ∧ f 158 = f 50 - f 40 ∧ f 159 = f 53 - f 1 ∧ f 160 = f 40 - f 159 ∧ f 161 = sel (f 30 < f 160) (f 22) (f 30) ∧ f 162 = f 22 - f 161 ∧ f 163 = sel (f 30 < f 158) (f 30) (f 162) ∧ f 164 = sel (f 30 < f 157) (f 163) (f 30) ∧ f 165 = f 60 - f 2 ∧ f 166 = f 43 - f 165 ∧ f 167 = sel (f 30 < f 166) (f 22) (f 30) ∧ True := (k5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 30 < f 142) (f 30) (f 140) := (S5 E).1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 30 < f 137) (f 143) (f 30) := (S5 E).2.1
theorem r145 (E : Eqs s u f) : f 145 = f 141 - f 17 := (S5 E).2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 30 < f 145) (f 22) (f 30) := (S5 E).2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 22 - f 146 := (S5 E).2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 17 - f 22 := (S5 E).2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 30 < f 148) (f 30) (f 147) := (S5 E).2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 30 < f 144) (f 149) (f 30) := (S5 E).2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 7 - f 8 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 30 < f 151) (f 30) (f 150) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 47 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 38 - f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 30 < f 154) (f 22) (f 30) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 22 - f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 30 < f 152) (f 156) (f 30) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 50 - f 40 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 53 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 40 - f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 30 < f 160) (f 22) (f 30) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 22 - f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = sel (f 30 < f 158) (f 30) (f 162) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 30 < f 157) (f 163) (f 30) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 60 - f 2 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 43 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 30 < f 166) (f 22) (f 30) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 168 = f 22 - f 167 ∧ f 169 = sel (f 30 < f 164) (f 168) (f 30) ∧ f 170 = |f 0| ∧ f 171 = |f 1| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 2| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 3| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 6| ∧ f 178 = f 176 + f 177 ∧ f 179 = |f 7| ∧ f 180 = f 178 + f 179 ∧ f 181 = |f 8| ∧ f 182 = f 180 + f 181 ∧ f 183 = |f 9| ∧ f 184 = f 182 + f 183 ∧ f 185 = |f 10| ∧ f 186 = f 184 + f 185 ∧ f 187 = |f 11| ∧ f 188 = f 186 + f 187 ∧ f 189 = |f 12| ∧ f 190 = f 188 + f 189 ∧ f 191 = |f 13| ∧ f 192 = f 190 + f 191 ∧ True := (k6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 22 - f 167 := (S6 E).1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 30 < f 164) (f 168) (f 30) := (S6 E).2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 0| := (S6 E).2.2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 1| := (S6 E).2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 2| := (S6 E).2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 3| := (S6 E).2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 6| := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 + f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 182 + f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 184 + f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 186 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 193 = |f 14| ∧ f 194 = f 192 + f 193 ∧ f 195 = |f 15| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 16| ∧ f 198 = f 196 + f 197 ∧ f 199 = |f 17| ∧ f 200 = f 198 + f 199 ∧ f 201 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 202 = f 201 - f 200 ∧ f 203 = sel (f 30 < f 202) (f 22) (f 30) ∧ f 204 = -f 6 ∧ f 205 = sel (f 30 < f 204) (f 30) (f 203) ∧ f 206 = sel (f 30 < f 6) (f 30) (f 205) ∧ f 207 = sel (f 30 < f 206) (f 169) (f 30) ∧ f 208 = sel (f 30 < f 207) (f 39) (f 0) ∧ f 209 = sel (f 30 < f 207) (f 41) (f 1) ∧ f 210 = f 2 + f 43 ∧ f 211 = sel (f 30 < f 207) (f 210) (f 2) ∧ f 212 = f 9 - f 39 ∧ f 213 = sel (f 30 < f 212) (f 3) (f 22) ∧ f 214 = sel (f 30 < f 207) (f 213) (f 3) ∧ f 215 = sel (f 30 < f 207) (f 29) (f 4) ∧ f 216 = sel (f 30 < f 207) (f 42) (f 5) ∧ f 217 = sel (f 30 < f 207) (f 30) (f 22) ∧ True := (k7 E).1
theorem r193 (E : Eqs s u f) : f 193 = |f 14| := (S7 E).1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 15| := (S7 E).2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 16| := (S7 E).2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 17| := (S7 E).2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 201 - f 200 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 30 < f 202) (f 22) (f 30) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = -f 6 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 30 < f 204) (f 30) (f 203) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 30 < f 6) (f 30) (f 205) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 30 < f 206) (f 169) (f 30) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 30 < f 207) (f 39) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = sel (f 30 < f 207) (f 41) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 2 + f 43 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = sel (f 30 < f 207) (f 210) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 9 - f 39 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = sel (f 30 < f 212) (f 3) (f 22) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = sel (f 30 < f 207) (f 213) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 30 < f 207) (f 29) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = sel (f 30 < f 207) (f 42) (f 5) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 30 < f 207) (f 30) (f 22) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 218 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 219 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 220 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 221 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 222 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 223 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ True := a8 E
theorem r218 (E : Eqs s u f) : f 218 = (((5404319552844595) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).1
theorem r219 (E : Eqs s u f) : f 219 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.1
theorem r220 (E : Eqs s u f) : f 220 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.1
theorem r221 (E : Eqs s u f) : f 221 = (((3602879701896397) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.1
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
theorem n22 (E : Eqs s u f) : f 22 = (1:ℝ) := lit_of (r22 E) (by norm_num)
theorem n30 (E : Eqs s u f) : f 30 = (0:ℝ) := lit_of (r30 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (3/20:ℝ) := lit_of (r47 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (1/20:ℝ) := lit_of (r53 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (5000:ℝ) := lit_of (r60 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1/5:ℝ) := lit_of (r70 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (4:ℝ) := lit_of (r74 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (2/5:ℝ) := lit_of (r78 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (6:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (1/1000:ℝ) := lit_of (r86 E) (by norm_num)
theorem n93 (E : Eqs s u f) : f 93 = (1000:ℝ) := lit_of (r93 E) (by norm_num)
theorem n97 (E : Eqs s u f) : f 97 = (25000:ℝ) := lit_of (r97 E) (by norm_num)
theorem n104 (E : Eqs s u f) : f 104 = (50:ℝ) := lit_of (r104 E) (by norm_num)
theorem n108 (E : Eqs s u f) : f 108 = (3/2:ℝ) := lit_of (r108 E) (by norm_num)
theorem n115 (E : Eqs s u f) : f 115 = (20000:ℝ) := lit_of (r115 E) (by norm_num)
theorem n119 (E : Eqs s u f) : f 119 = (2000000:ℝ) := lit_of (r119 E) (by norm_num)
theorem n123 (E : Eqs s u f) : f 123 = (500:ℝ) := lit_of (r123 E) (by norm_num)
theorem n127 (E : Eqs s u f) : f 127 = (200000:ℝ) := lit_of (r127 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (1/10000:ℝ) := lit_of (r131 E) (by norm_num)
theorem n141 (E : Eqs s u f) : f 141 = (1/2:ℝ) := lit_of (r141 E) (by norm_num)
theorem n201 (E : Eqs s u f) : f 201 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r201 E) (by norm_num)
theorem n218 (E : Eqs s u f) : f 218 = (5404319552844595/36028797018963968:ℝ) := lit_of (r218 E) (by norm_num)
theorem n219 (E : Eqs s u f) : f 219 = (3602879701896397/72057594037927936:ℝ) := lit_of (r219 E) (by norm_num)
theorem n220 (E : Eqs s u f) : f 220 = (3602879701896397/18014398509481984:ℝ) := lit_of (r220 E) (by norm_num)
theorem n221 (E : Eqs s u f) : f 221 = (3602879701896397/9007199254740992:ℝ) := lit_of (r221 E) (by norm_num)
theorem n222 (E : Eqs s u f) : f 222 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r222 E) (by norm_num)
theorem n223 (E : Eqs s u f) : f 223 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r223 E) (by norm_num)
def P45 (f : ℕ → ℝ) : Prop := (f 30 < f 44)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n22 E) (n30 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n22 E) (b45 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 48) ∧ P46 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n30 E) (b46 E)
def P51 (f : ℕ → ℝ) : Prop := (f 30 < f 50)
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_if (r51 E) (n22 E) (n30 E) Iff.rfl
def P52 (f : ℕ → ℝ) : Prop := ¬P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_not (r52 E) (n22 E) (b51 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 54) ∧ P52 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n30 E) (b52 E)
def P56 (f : ℕ → ℝ) : Prop := P49 f ∧ P55 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and (r56 E) ((gt_zero (n30 E) rfl).trans (says_pos (b49 E))) (b55 E) (n30 E)
def P58 (f : ℕ → ℝ) : Prop := (f 30 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n22 E) (n30 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n22 E) (b58 E)
def P62 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 61) ∧ P59 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and_not (r62 E) Iff.rfl (n30 E) (b59 E)
def P63 (f : ℕ → ℝ) : Prop := P56 f ∧ P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and (r63 E) ((gt_zero (n30 E) rfl).trans (says_pos (b56 E))) (b62 E) (n30 E)
def P65 (f : ℕ → ℝ) : Prop := (f 30 < f 64)
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_if (r65 E) (n22 E) (n30 E) Iff.rfl
def P66 (f : ℕ → ℝ) : Prop := ¬P65 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_not (r66 E) (n22 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 67) ∧ P66 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and_not (r68 E) Iff.rfl (n30 E) (b66 E)
def P69 (f : ℕ → ℝ) : Prop := P63 f ∧ P68 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and (r69 E) ((gt_zero (n30 E) rfl).trans (says_pos (b63 E))) (b68 E) (n30 E)
def P72 (f : ℕ → ℝ) : Prop := (f 30 < f 71)
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_if (r72 E) (n22 E) (n30 E) Iff.rfl
def P73 (f : ℕ → ℝ) : Prop := ¬P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_not (r73 E) (n22 E) (b72 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n30 E) (b73 E)
def P77 (f : ℕ → ℝ) : Prop := P69 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n30 E) rfl).trans (says_pos (b69 E))) (b76 E) (n30 E)
def P80 (f : ℕ → ℝ) : Prop := (f 30 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n22 E) (n30 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n22 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n30 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := P77 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n30 E) rfl).trans (says_pos (b77 E))) (b84 E) (n30 E)
def P88 (f : ℕ → ℝ) : Prop := (f 30 < f 87)
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_if (r88 E) (n22 E) (n30 E) Iff.rfl
def P89 (f : ℕ → ℝ) : Prop := ¬P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_not (r89 E) (n22 E) (b88 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 90) ∧ P89 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n30 E) (b89 E)
def P92 (f : ℕ → ℝ) : Prop := P85 f ∧ P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and (r92 E) ((gt_zero (n30 E) rfl).trans (says_pos (b85 E))) (b91 E) (n30 E)
def P95 (f : ℕ → ℝ) : Prop := (f 30 < f 94)
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_if (r95 E) (n22 E) (n30 E) Iff.rfl
def P96 (f : ℕ → ℝ) : Prop := ¬P95 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_not (r96 E) (n22 E) (b95 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 98) ∧ P96 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n30 E) (b96 E)
def P100 (f : ℕ → ℝ) : Prop := P92 f ∧ P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and (r100 E) ((gt_zero (n30 E) rfl).trans (says_pos (b92 E))) (b99 E) (n30 E)
def P102 (f : ℕ → ℝ) : Prop := (f 30 < f 101)
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_if (r102 E) (n22 E) (n30 E) Iff.rfl
def P103 (f : ℕ → ℝ) : Prop := ¬P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_not (r103 E) (n22 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 105) ∧ P103 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n30 E) (b103 E)
def P107 (f : ℕ → ℝ) : Prop := P100 f ∧ P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and (r107 E) ((gt_zero (n30 E) rfl).trans (says_pos (b100 E))) (b106 E) (n30 E)
def P110 (f : ℕ → ℝ) : Prop := (f 30 < f 109)
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_if (r110 E) (n22 E) (n30 E) Iff.rfl
def P111 (f : ℕ → ℝ) : Prop := ¬P110 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_not (r111 E) (n22 E) (b110 E)
def P113 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 112) ∧ P111 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and_not (r113 E) Iff.rfl (n30 E) (b111 E)
def P114 (f : ℕ → ℝ) : Prop := P107 f ∧ P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and (r114 E) ((gt_zero (n30 E) rfl).trans (says_pos (b107 E))) (b113 E) (n30 E)
def P117 (f : ℕ → ℝ) : Prop := (f 30 < f 116)
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_if (r117 E) (n22 E) (n30 E) Iff.rfl
def P118 (f : ℕ → ℝ) : Prop := ¬P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_not (r118 E) (n22 E) (b117 E)
def P121 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 120) ∧ P118 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and_not (r121 E) Iff.rfl (n30 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := P114 f ∧ P121 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and (r122 E) ((gt_zero (n30 E) rfl).trans (says_pos (b114 E))) (b121 E) (n30 E)
def P125 (f : ℕ → ℝ) : Prop := (f 30 < f 124)
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_if (r125 E) (n22 E) (n30 E) Iff.rfl
def P126 (f : ℕ → ℝ) : Prop := ¬P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_not (r126 E) (n22 E) (b125 E)
def P129 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 128) ∧ P126 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_and_not (r129 E) Iff.rfl (n30 E) (b126 E)
def P130 (f : ℕ → ℝ) : Prop := P122 f ∧ P129 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and (r130 E) ((gt_zero (n30 E) rfl).trans (says_pos (b122 E))) (b129 E) (n30 E)
def P133 (f : ℕ → ℝ) : Prop := (f 30 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n22 E) (n30 E) Iff.rfl
def P134 (f : ℕ → ℝ) : Prop := ¬P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_not (r134 E) (n22 E) (b133 E)
def P136 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 135) ∧ P134 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and_not (r136 E) Iff.rfl (n30 E) (b134 E)
def P137 (f : ℕ → ℝ) : Prop := P130 f ∧ P136 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and (r137 E) ((gt_zero (n30 E) rfl).trans (says_pos (b130 E))) (b136 E) (n30 E)
def P139 (f : ℕ → ℝ) : Prop := (f 30 < f 138)
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_if (r139 E) (n22 E) (n30 E) Iff.rfl
def P140 (f : ℕ → ℝ) : Prop := ¬P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_not (r140 E) (n22 E) (b139 E)
def P143 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 142) ∧ P140 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_and_not (r143 E) Iff.rfl (n30 E) (b140 E)
def P144 (f : ℕ → ℝ) : Prop := P137 f ∧ P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and (r144 E) ((gt_zero (n30 E) rfl).trans (says_pos (b137 E))) (b143 E) (n30 E)
def P146 (f : ℕ → ℝ) : Prop := (f 30 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n22 E) (n30 E) Iff.rfl
def P147 (f : ℕ → ℝ) : Prop := ¬P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_not (r147 E) (n22 E) (b146 E)
def P149 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 148) ∧ P147 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_and_not (r149 E) Iff.rfl (n30 E) (b147 E)
def P150 (f : ℕ → ℝ) : Prop := P144 f ∧ P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n30 E) rfl).trans (says_pos (b144 E))) (b149 E) (n30 E)
def P152 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 151) ∧ P150 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_and_not (r152 E) Iff.rfl (n30 E) (b150 E)
def P155 (f : ℕ → ℝ) : Prop := (f 30 < f 154)
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_if (r155 E) (n22 E) (n30 E) Iff.rfl
def P156 (f : ℕ → ℝ) : Prop := ¬P155 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_not (r156 E) (n22 E) (b155 E)
def P157 (f : ℕ → ℝ) : Prop := P152 f ∧ P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and (r157 E) ((gt_zero (n30 E) rfl).trans (says_pos (b152 E))) (b156 E) (n30 E)
def P161 (f : ℕ → ℝ) : Prop := (f 30 < f 160)
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_if (r161 E) (n22 E) (n30 E) Iff.rfl
def P162 (f : ℕ → ℝ) : Prop := ¬P161 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_not (r162 E) (n22 E) (b161 E)
def P163 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 158) ∧ P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_and_not (r163 E) Iff.rfl (n30 E) (b162 E)
def P164 (f : ℕ → ℝ) : Prop := P157 f ∧ P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and (r164 E) ((gt_zero (n30 E) rfl).trans (says_pos (b157 E))) (b163 E) (n30 E)
def P167 (f : ℕ → ℝ) : Prop := (f 30 < f 166)
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_if (r167 E) (n22 E) (n30 E) Iff.rfl
def P168 (f : ℕ → ℝ) : Prop := ¬P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_not (r168 E) (n22 E) (b167 E)
def P169 (f : ℕ → ℝ) : Prop := P164 f ∧ P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and (r169 E) ((gt_zero (n30 E) rfl).trans (says_pos (b164 E))) (b168 E) (n30 E)
def P203 (f : ℕ → ℝ) : Prop := (f 30 < f 202)
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_if (r203 E) (n22 E) (n30 E) Iff.rfl
def P205 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 204) ∧ P203 f
theorem b205 (E : Eqs s u f) : Says (f 205) (P205 f) := says_and_not (r205 E) Iff.rfl (n30 E) (b203 E)
def P206 (f : ℕ → ℝ) : Prop := ¬(f 30 < f 6) ∧ P205 f
theorem b206 (E : Eqs s u f) : Says (f 206) (P206 f) := says_and_not (r206 E) Iff.rfl (n30 E) (b205 E)
def P207 (f : ℕ → ℝ) : Prop := P206 f ∧ P169 f
theorem b207 (E : Eqs s u f) : Says (f 207) (P207 f) := says_and (r207 E) ((gt_zero (n30 E) rfl).trans (says_pos (b206 E))) (b169 E) (n30 E)
def P217 (f : ℕ → ℝ) : Prop := ¬P207 f
theorem b217 (E : Eqs s u f) : Says (f 217) (P217 f) := says_unless (r217 E) (n30 E) (n22 E) ((gt_zero (n30 E) rfl).trans (says_pos (b207 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 30 < f 44) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((neg_of (r44 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 30 < f 48) ↔ ((s 0) ≤ (3/20:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r48 E) (l0 E) (n47 E))))
noncomputable def p50 (s u : ℕ → ℝ) : ℝ := (-(s 1))
theorem t50 (E : Eqs s u f) : f 50 = (p50 s u) := (neg_of (r50 E) (l1 E))
theorem g2 (E : Eqs s u f) : ¬(f 30 < f 50) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((t50 E).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 30 < f 54) ↔ ((s 1) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r54 E) (l1 E) (n53 E))))
theorem g4 (E : Eqs s u f) : ¬(f 30 < f 57) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((neg_of (r57 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 30 < f 61) ↔ ((s 2) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r61 E) (l2 E) (n60 E))))
theorem g6 (E : Eqs s u f) : ¬(f 30 < f 64) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((neg_of (r64 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 30 < f 67) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r67 E) (l3 E) (n22 E))))
theorem g8 (E : Eqs s u f) : ¬(f 30 < f 71) ↔ ((1/5:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r71 E) (n70 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 30 < f 75) ↔ ((u 0) ≤ (4:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r75 E) (l7 E) (n74 E))))
theorem g10 (E : Eqs s u f) : ¬(f 30 < f 79) ↔ ((2/5:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r79 E) (n78 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 30 < f 83) ↔ ((u 1) ≤ (6:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r83 E) (l8 E) (n82 E))))
theorem g12 (E : Eqs s u f) : ¬(f 30 < f 87) ↔ ((1/1000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r87 E) (n86 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 30 < f 90) ↔ ((u 2) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r90 E) (l9 E) (n53 E))))
theorem g14 (E : Eqs s u f) : ¬(f 30 < f 94) ↔ ((1000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r94 E) (n93 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 30 < f 98) ↔ ((u 3) ≤ (25000:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r98 E) (l10 E) (n97 E))))
theorem g16 (E : Eqs s u f) : ¬(f 30 < f 101) ↔ ((1/20:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r101 E) (n53 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 30 < f 105) ↔ ((u 4) ≤ (50:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r105 E) (l11 E) (n104 E))))
theorem g18 (E : Eqs s u f) : ¬(f 30 < f 109) ↔ ((3/2:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r109 E) (n108 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 30 < f 112) ↔ ((u 5) ≤ (6:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r112 E) (l12 E) (n82 E))))
theorem g20 (E : Eqs s u f) : ¬(f 30 < f 116) ↔ ((20000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r116 E) (n115 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 30 < f 120) ↔ ((u 6) ≤ (2000000:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r120 E) (l13 E) (n119 E))))
theorem g22 (E : Eqs s u f) : ¬(f 30 < f 124) ↔ ((500:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r124 E) (n123 E) (l14 E))))
theorem g23 (E : Eqs s u f) : ¬(f 30 < f 128) ↔ ((u 7) ≤ (200000:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r128 E) (l14 E) (n127 E))))
theorem g24 (E : Eqs s u f) : ¬(f 30 < f 132) ↔ ((1/10000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r132 E) (n131 E) (l15 E))))
theorem g25 (E : Eqs s u f) : ¬(f 30 < f 135) ↔ ((u 8) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r135 E) (l15 E) (n53 E))))
theorem g26 (E : Eqs s u f) : ¬(f 30 < f 138) ↔ ((0:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((neg_of (r138 E) (l16 E)).trans (e0 (u 9)))))
theorem g27 (E : Eqs s u f) : ¬(f 30 < f 142) ↔ ((u 9) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r142 E) (l16 E) (n141 E))))
theorem g28 (E : Eqs s u f) : ¬(f 30 < f 145) ↔ ((1/2:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r145 E) (n141 E) (l17 E))))
theorem g29 (E : Eqs s u f) : ¬(f 30 < f 148) ↔ ((u 10) ≤ (1:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r148 E) (l17 E) (n22 E))))
theorem g30 (E : Eqs s u f) : ¬(f 30 < f 204) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((neg_of (r204 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 30 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem g32 (E : Eqs s u f) : ¬(f 30 < f 151) ↔ ((u 0) ≤ (u 1)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r151 E) (l7 E) (l8 E))))
theorem t18 (E : Eqs s u f) : f 18 = (c4 s u) := (mul_of (r18 E) (l15 E) (l16 E))
theorem t19 (E : Eqs s u f) : f 19 = (c5 s u) := (add_of (r19 E) (l1 E) (t18 E))
theorem t24 (E : Eqs s u f) : f 24 = (c0 s u) := (sqrt_of (r24 E) (mul_of (r23 E) (l10 E) (l11 E)))
noncomputable def p25 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c0 s u))
theorem t25 (E : Eqs s u f) : f 25 = (p25 s u) := (mul_of (r25 E) (l12 E) (t24 E))
theorem e2 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) * (x2 * (x3⁻¹))) = ((x0 * x1) * (x2 / x3)) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c1 s u) := ((mul_of (r29 E) (t25 E) (mul_of (r28 E) (l7 E) (rcp_of (r27 E) (l8 E)))).trans (e2 (u 5) (c0 s u) (u 0) (u 1)))
theorem e3 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x1 * x2) * x0) := by field_identity
theorem t26 (E : Eqs s u f) : f 26 = (c2 s u) := ((mul_of (r26 E) (l17 E) (t25 E)).trans (e3 (u 10) (u 5) (c0 s u)))
theorem t31 (E : Eqs s u f) : f 31 = (c3 s u) := (unless_of (r31 E) ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r21 E) (l9 E) (l0 E)))) (t29 E) (t26 E))
theorem t33 (E : Eqs s u f) : f 33 = (c6 s u) := (max_of (r33 E) (sub_of (r32 E) (mul_of (r20 E) (l13 E) (t19 E)) (t31 E)) (n30 E))
theorem e4 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) * ((x2 + (x3 * x0))⁻¹)) = ((x0 * x1) / (x2 + (x0 * x3))) := by field_identity
theorem t38 (E : Eqs s u f) : f 38 = (c7 s u) := ((mul_of (r38 E) (mul_of (r34 E) (l15 E) (t33 E)) (rcp_of (r37 E) (add_of (r36 E) (l14 E) (mul_of (r35 E) (l13 E) (l15 E))))).trans (e4 (u 8) (c6 s u) (u 7) (u 6)))
theorem g33 (E : Eqs s u f) : ¬(f 30 < f 154) ↔ ((c7 s u) ≤ ((3/20:ℝ) - (s 0))) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r154 E) (t38 E) (sub_of (r153 E) (n47 E) (l0 E)))))
theorem t40 (E : Eqs s u f) : f 40 = (c8 s u) := (sub_of (r40 E) (t18 E) (t38 E))
theorem e5 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g34 (E : Eqs s u f) : ¬(f 30 < f 158) ↔ (((0:ℝ) - (s 1)) ≤ (c8 s u)) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff ((sub_of (r158 E) (t50 E) (t40 E)).trans (e5 (s 1) (c8 s u)))))
theorem g35 (E : Eqs s u f) : ¬(f 30 < f 160) ↔ ((c8 s u) ≤ ((1/20:ℝ) - (s 1))) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r160 E) (t40 E) (sub_of (r159 E) (n53 E) (l1 E)))))
theorem t41 (E : Eqs s u f) : f 41 = (c10 s u) := (add_of (r41 E) (l1 E) (t40 E))
theorem t42 (E : Eqs s u f) : f 42 = (c11 s u) := (mul_of (r42 E) (l13 E) (t41 E))
theorem e6 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t43 (E : Eqs s u f) : f 43 = (c12 s u) := ((mul_of (r43 E) (t38 E) (t42 E)).trans (e6 (c7 s u) (c11 s u)))
theorem g36 (E : Eqs s u f) : ¬(f 30 < f 166) ↔ ((c12 s u) ≤ ((5000:ℝ) - (s 2))) := ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r166 E) (t43 E) (sub_of (r165 E) (n60 E) (l2 E)))))
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (3/20:ℝ) := abs_le_of (r170 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (1/20:ℝ) := abs_le_of (r171 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (1/5:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (5000:ℝ) := abs_le_of (r173 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (25001/5:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (1:ℝ) := abs_le_of (r175 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (25006/5:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (0:ℝ) := abs_le_of (r177 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (25006/5:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (4:ℝ) := abs_le_of (r179 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (25026/5:ℝ) := add_bound (r180 E) (m178 E h) (m179 E h) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (6:ℝ) := abs_le_of (r181 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (25056/5:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (1/20:ℝ) := abs_le_of (r183 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (20045/4:ℝ) := add_bound (r184 E) (m182 E h) (m183 E h) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (25000:ℝ) := abs_le_of (r185 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (120045/4:ℝ) := add_bound (r186 E) (m184 E h) (m185 E h) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (50:ℝ) := abs_le_of (r187 E) (l11 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (120245/4:ℝ) := add_bound (r188 E) (m186 E h) (m187 E h) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (6:ℝ) := abs_le_of (r189 E) (l12 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (120269/4:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (2000000:ℝ) := abs_le_of (r191 E) (l13 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (8120269/4:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (200000:ℝ) := abs_le_of (r193 E) (l14 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (8920269/4:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (1/20:ℝ) := abs_le_of (r195 E) (l15 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (22300673/10:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (1/2:ℝ) := abs_le_of (r197 E) (l16 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (11150339/5:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (1:ℝ) := abs_le_of (r199 E) (l17 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (11150344/5:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P207 f) : Valid s u := by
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
  have q72 := q9.1
  have q73 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q45) (And.intro ((g3 E).1 q44) (And.intro ((g4 E).1 q47) (And.intro ((g5 E).1 q46) (And.intro ((g6 E).1 q49) ((g7 E).1 q48)))))))) (And.intro (And.intro ((g8 E).1 q51) (And.intro ((g9 E).1 q50) (And.intro ((g10 E).1 q53) (And.intro ((g11 E).1 q52) (And.intro ((g12 E).1 q55) (And.intro ((g13 E).1 q54) (And.intro ((g14 E).1 q57) ((g15 E).1 q56)))))))) (And.intro (And.intro ((g16 E).1 q59) (And.intro ((g17 E).1 q58) (And.intro ((g18 E).1 q61) (And.intro ((g19 E).1 q60) (And.intro ((g20 E).1 q63) (And.intro ((g21 E).1 q62) (And.intro ((g22 E).1 q65) ((g23 E).1 q64)))))))) (And.intro ((g24 E).1 q67) (And.intro ((g25 E).1 q66) (And.intro ((g26 E).1 q69) (And.intro ((g27 E).1 q68) (And.intro ((g28 E).1 q71) ((g29 E).1 q70))))))))) (And.intro ((g30 E).1 q4) (And.intro ((g31 E).1 q2) (And.intro ((g32 E).1 q12) (And.intro ((g33 E).1 q11) (And.intro ((g34 E).1 q72) (And.intro ((g35 E).1 q73) ((g36 E).1 q7))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P207 f := by
  have v49 : P49 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v55 : P55 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v56 : P56 f := And.intro v49 v55
  have v62 : P62 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v63 : P63 f := And.intro v56 v62
  have v68 : P68 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v69 : P69 f := And.intro v63 v68
  have v76 : P76 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v77 : P77 f := And.intro v69 v76
  have v84 : P84 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v85 : P85 f := And.intro v77 v84
  have v91 : P91 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v92 : P92 f := And.intro v85 v91
  have v99 : P99 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v100 : P100 f := And.intro v92 v99
  have v106 : P106 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v107 : P107 f := And.intro v100 v106
  have v113 : P113 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v114 : P114 f := And.intro v107 v113
  have v121 : P121 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v122 : P122 f := And.intro v114 v121
  have v129 : P129 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v130 : P130 f := And.intro v122 v129
  have v136 : P136 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v137 : P137 f := And.intro v130 v136
  have v143 : P143 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v144 : P144 f := And.intro v137 v143
  have v149 : P149 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v150 : P150 f := And.intro v144 v149
  have v152 : P152 f := And.intro ((g32 E).2 h.2.2.2.1) v150
  have v157 : P157 f := And.intro v152 ((g33 E).2 h.2.2.2.2.1)
  have v163 : P163 f := And.intro ((g34 E).2 h.2.2.2.2.2.1) ((g35 E).2 h.2.2.2.2.2.2.1)
  have v164 : P164 f := And.intro v157 v163
  have v169 : P169 f := And.intro v164 ((g36 E).2 h.2.2.2.2.2.2.2)
  have v205 : P205 f := And.intro ((g30 E).2 h.2.1) ((gt_zero (n30 E) rfl).2 (fits (r202 E) (n201 E) (m200 E h) (by norm_num)))
  have v206 : P206 f := And.intro ((g31 E).2 h.2.2.1) v205
  have v207 : P207 f := And.intro v206 v169
  exact v207
theorem valid (E : Eqs s u f) : f 30 < f 207 ↔ Valid s u :=
  ((gt_zero (n30 E) rfl).trans (says_pos (b207 E))).trans ⟨back E, forth E⟩
theorem t39 (E : Eqs s u f) : f 39 = (c9 s u) := (add_of (r39 E) (l0 E) (t38 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 208 = (c14 s u) := (pick_yes (r208 E) (valid E) h).trans (t39 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 208 = (s 0) := (pick_no (r208 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 209 = (c15 s u) := (pick_yes (r209 E) (valid E) h).trans (t41 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 209 = (s 1) := (pick_no (r209 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t210 (E : Eqs s u f) : f 210 = (c13 s u) := (add_of (r210 E) (l2 E) (t43 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 211 = (c16 s u) := (pick_yes (r211 E) (valid E) h).trans (t210 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 211 = (s 2) := (pick_no (r211 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t213 (E : Eqs s u f) : f 213 = (c19 s u) := (unless_of (r213 E) ((not_congr (gt_zero (n30 E) rfl)).trans (le_iff (sub_of (r212 E) (l9 E) (t39 E)))) (l3 E) (n22 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 214 = (c19 s u) := (pick_yes (r214 E) (valid E) h).trans (t213 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 214 = (s 3) := (pick_no (r214 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 215 = (c17 s u) := (pick_yes (r215 E) (valid E) h).trans (t29 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 215 = (s 4) := (pick_no (r215 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 216 = (c18 s u) := (pick_yes (r216 E) (valid E) h).trans (t42 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 216 = (s 5) := (pick_no (r216 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 217 = (0:ℝ) := (pick_yes (r217 E) (valid E) h).trans (n30 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 217 = (1:ℝ) := (pick_no (r217 E) (valid E) h).trans (n22 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 26538903188546074749574574896925820572318107820238158149406275928064 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 21391559245175678548014599373245556564775566253236555815717699584 k = true → prog.defR s u k := closed_sound (C := 21391559245175678548014599373245556564775566253236555815717699584) (K := []) (N := [8, 36]) (R := [23]) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2/5:ℝ)) h.1.2.1.2.2.1))) (And.intro (ne_of (add_of (r36 (eqs s u)) (l14 (eqs s u)) (mul_of (r35 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (20000:ℝ)) h.1.2.2.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) h.1.2.2.2.1))))) trivial)) (And.intro (nn_of (mul_of (r23 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.2.1.1)))) trivial)
theorem d157 (s u : ℕ → ℝ) : prog.defR s u 157 := (defR_ite (k := 139) (c := .gt) (a := 152) (b := 30) (x := 156) (y := 30) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 171269723124715185726994316333939557653173501952) (K := []) (N := [8, 36]) (R := [23]) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.2.2)) ((g32 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).1)))) (And.intro (ne_of (add_of (r36 (eqs s u)) (l14 (eqs s u)) (mul_of (r35 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (20000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.1.1.2.2)))))) trivial)) (And.intro (nn_of (mul_of (r23 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b152 (eqs s u)))).1 t0).2.1.1.1.1.1.1.2.2))))) trivial) 156 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 30 (by decide +kernel) (by decide +kernel))))
theorem d164 (s u : ℕ → ℝ) : prog.defR s u 164 := (defR_ite (k := 146) (c := .gt) (a := 157) (b := 30) (x := 163) (y := 30) wf (by decide +kernel) (by decide +kernel) (d157 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 23018650787961720961708036115281467694329366315008) (K := []) (N := [8, 36]) (R := [23]) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.2.2)) ((g32 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1)))) (And.intro (ne_of (add_of (r36 (eqs s u)) (l14 (eqs s u)) (mul_of (r35 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.2.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (20000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.2.1.1.2.2)))))) trivial)) (And.intro (nn_of (mul_of (r23 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.2.2))))) trivial) 163 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 30 (by decide +kernel) (by decide +kernel))))
theorem d169 (s u : ℕ → ℝ) : prog.defR s u 169 := (defR_ite (k := 151) (c := .gt) (a := 164) (b := 30) (x := 168) (y := 30) wf (by decide +kernel) (by decide +kernel) (d164 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 701520785918833400737768719703817002373394657443840) (K := []) (N := [8, 36]) (R := [23]) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.2.2)) ((g32 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1)))) (And.intro (ne_of (add_of (r36 (eqs s u)) (l14 (eqs s u)) (mul_of (r35 (eqs s u)) (l13 (eqs s u)) (l15 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (20000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000:ℝ)) ((g24 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.2.1.1.2.2)))))) trivial)) (And.intro (nn_of (mul_of (r23 (eqs s u)) (l10 (eqs s u)) (l11 (eqs s u))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n30 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.2.2))))) trivial) 168 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 30 (by decide +kernel) (by decide +kernel))))
theorem d207 (s u : ℕ → ℝ) : prog.defR s u 207 := (defR_ite (k := 189) (c := .gt) (a := 206) (b := 30) (x := 169) (y := 30) wf (by decide +kernel) (by decide +kernel) (dU s u 206 (by decide +kernel) (by decide +kernel)) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t0 => (d169 s u)) (fun t0 => (dU s u 30 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 39 := dV h 39 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 190) (c := .gt) (a := 207) (b := 30) (x := 39) (y := 0) wf (by decide +kernel) (by decide +kernel) (d207 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 41 := dV h 41 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 191) (c := .gt) (a := 207) (b := 30) (x := 41) (y := 1) wf (by decide +kernel) (by decide +kernel) (d207 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 210 := dV h 210 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 193) (c := .gt) (a := 207) (b := 30) (x := 210) (y := 2) wf (by decide +kernel) (by decide +kernel) (d207 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 213 := dV h 213 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 196) (c := .gt) (a := 207) (b := 30) (x := 213) (y := 3) wf (by decide +kernel) (by decide +kernel) (d207 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 29 := dV h 29 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 197) (c := .gt) (a := 207) (b := 30) (x := 29) (y := 4) wf (by decide +kernel) (by decide +kernel) (d207 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 42 := dV h 42 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 198) (c := .gt) (a := 207) (b := 30) (x := 42) (y := 5) wf (by decide +kernel) (by decide +kernel) (d207 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 30 := dV h 30 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 199) (c := .gt) (a := 207) (b := 30) (x := 30) (y := 22) wf (by decide +kernel) (by decide +kernel) (d207 s u) (dU s u 30 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 22 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 11 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 11 6 Valid next := judged

#print axioms verdict
