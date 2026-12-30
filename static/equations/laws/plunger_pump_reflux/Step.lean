import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract plunger_pump_reflux, SHA-256 741fb5b8c445a2688ef9509da491cdede63d981b05ea762e11cd63cd30d89fdb. `s j` are the states, `u k` the inputs:
(s 0) p_cham
(s 1) V_deliv
(s 2) V_bypass
(s 3) dose_complete
(s 4) Q_deliv
(s 5) Q_reflux
(s 6) P_shaft
(s 7) invalid
(u 0) A_plunger
(u 1) V_cham
(u 2) beta_f
(u 3) G_deliv
(u 4) G_reflux
(u 5) G_leak
(u 6) V_target
(u 7) dt
(u 8) v_plunger
(u 9) p_load
(u 10) u_reflux
-/

/-- C_comp -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) / (u 2))
/-- Gd_act -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (sel ((u 9) < (s 0)) (u 3) (0:ℝ))
/-- Gr_eff -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 10) * (u 4))
/-- G_tot -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((c1 s u) + (c2 s u)) + (u 5))
/-- Q_sw -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 0) * (u 8))
/-- dp -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((u 7) * (((c4 s u) + ((c1 s u) * (u 9))) - ((c3 s u) * (s 0)))) / ((c0 s u) + (((1/2:ℝ) * (u 7)) * (c3 s u))))
/-- p_next -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 0) + (c5 s u))
/-- p_mid -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((1/2:ℝ) * (c5 s u)))
/-- Qd_m -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((c1 s u) * ((c7 s u) - (u 9)))
/-- Qr_m -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((c2 s u) * (c7 s u))
/-- Ql_m -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c7 s u))
/-- dVd -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c8 s u))
/-- dVb -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((u 7) * ((c9 s u) + (c10 s u)))
/-- Vd_next -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 1) + (c11 s u))
/-- Vb_next -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 2) + (c12 s u))
/-- P_sh -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := ((c7 s u) * (c4 s u))
/-- next.p_cham -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.V_deliv -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c13 s u)
/-- next.V_bypass -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := (c14 s u)
/-- next.Q_deliv -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.Q_reflux -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := (c9 s u)
/-- next.P_shaft -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := (c15 s u)
/-- next.dose_complete -/
noncomputable def c22 (s u : ℕ → ℝ) : ℝ := (sel ((u 6) ≤ (c17 s u)) (1:ℝ) (s 3))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (50000000:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (5:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (5:ℝ)) ∧ ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/50:ℝ)) ∧ ((1/20000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/100:ℝ)) ∧ ((500000000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (3000000000:ℝ)) ∧ ((1/100000000000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/1000000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/100000000000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/100000:ℝ)) ∧ ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/100000000:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/20:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (5:ℝ)) ∧ ((100000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (45000000:ℝ)) ∧ ((0:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ ((0:ℝ) ≤ (((s 0) - (u 9)) * ((c6 s u) - (u 9)))) ∧ ((0:ℝ) ≤ (c8 s u)) ∧ (((u 7) * (c3 s u)) ≤ ((4:ℝ) * (c0 s u))) ∧ (((0:ℝ) - (s 0)) ≤ (c5 s u)) ∧ ((c5 s u) ≤ ((50000000:ℝ) - (s 0))) ∧ ((c11 s u) ≤ ((5:ℝ) - (s 1)))
def Requires1 (s u : ℕ → ℝ) : Prop := ((c12 s u) ≤ ((5:ℝ) - (s 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c16 s u), (c17 s u), (c18 s u), (c22 s u), (c19 s u), (c20 s u), (c21 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 11, [
    .bin .mul 8 16,
    .bin .sub 0 17,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 20 21 11 21,
    .bin .mul 17 22,
    .bin .add 19 23,
    .bin .mul 12 18,
    .bin .add 22 25,
    .bin .add 13 26,
    .bin .mul 0 27,
    .bin .sub 24 28,
    .bin .mul 15 29,
    .una .rcp 10,
    .bin .mul 9 31,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 15 33,
    .bin .mul 27 34,
    .bin .add 32 35,
    .una .rcp 36,
    .bin .mul 30 37,
    .bin .add 0 38,
    .bin .mul 33 38,
    .bin .add 0 40,
    .bin .sub 41 17,
    .bin .mul 22 42,
    .bin .mul 15 43,
    .bin .mul 25 41,
    .bin .mul 13 41,
    .bin .add 45 46,
    .bin .mul 15 47,
    .lit 0x3ff0000000000000 (1) 1,
    .una .neg 0,
    .ite .gt 50 21 49 21,
    .bin .sub 49 51,
    .lit 0x4187d78400000000 (50000000) 1,
    .bin .sub 0 53,
    .ite .gt 54 21 21 52,
    .una .neg 1,
    .ite .gt 56 21 49 21,
    .bin .sub 49 57,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 1 59,
    .ite .gt 60 21 21 58,
    .ite .gt 55 21 61 21,
    .una .neg 2,
    .ite .gt 63 21 49 21,
    .bin .sub 49 64,
    .bin .sub 2 59,
    .ite .gt 66 21 21 65,
    .ite .gt 62 21 67 21,
    .una .neg 3,
    .ite .gt 69 21 49 21,
    .bin .sub 49 70,
    .bin .sub 3 49,
    .ite .gt 72 21 21 71,
    .ite .gt 68 21 73 21,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 75 8,
    .ite .gt 76 21 49 21,
    .bin .sub 49 77,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 8 79,
    .ite .gt 80 21 21 78,
    .ite .gt 74 21 81 21,
    .lit 0x3f0a36e2eb1c432d (1) 20000,
    .bin .sub 83 9,
    .ite .gt 84 21 49 21,
    .bin .sub 49 85,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 9 87,
    .ite .gt 88 21 21 86,
    .ite .gt 82 21 89 21,
    .lit 0x41bdcd6500000000 (500000000) 1,
    .bin .sub 91 10,
    .ite .gt 92 21 49 21,
    .bin .sub 49 93,
    .lit 0x41e65a0bc0000000 (3000000000) 1,
    .bin .sub 10 95,
    .ite .gt 96 21 21 94,
    .ite .gt 90 21 97 21,
    .lit 0x3da5fd7fe1796495 (1) 100000000000,
    .bin .sub 99 11,
    .ite .gt 100 21 49 21,
    .bin .sub 49 101,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 11 103,
    .ite .gt 104 21 21 102,
    .ite .gt 98 21 105 21,
    .bin .sub 99 12,
    .ite .gt 107 21 49 21,
    .bin .sub 49 108,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 12 110,
    .ite .gt 111 21 21 109,
    .ite .gt 106 21 112 21,
    .una .neg 13,
    .ite .gt 114 21 49 21,
    .bin .sub 49 115,
    .lit 0x3e45798ee2308c3a (1) 100000000,
    .bin .sub 13 117,
    .ite .gt 118 21 21 116,
    .ite .gt 113 21 119 21,
    .bin .sub 110 14,
    .ite .gt 121 21 49 21,
    .bin .sub 49 122,
    .bin .sub 14 49,
    .ite .gt 124 21 21 123,
    .ite .gt 120 21 125 21,
    .bin .sub 110 15,
    .ite .gt 127 21 49 21,
    .bin .sub 49 128,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 15 130,
    .ite .gt 131 21 21 129,
    .ite .gt 126 21 132 21,
    .una .neg 16,
    .ite .gt 134 21 49 21,
    .bin .sub 49 135,
    .bin .sub 16 59,
    .ite .gt 137 21 21 136,
    .ite .gt 133 21 138 21,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 140 17,
    .ite .gt 141 21 49 21,
    .bin .sub 49 142,
    .lit 0x4185752a00000000 (45000000) 1,
    .bin .sub 17 144,
    .ite .gt 145 21 21 143,
    .ite .gt 139 21 146 21,
    .una .neg 18,
    .ite .gt 148 21 49 21,
    .bin .sub 49 149,
    .bin .sub 18 49,
    .ite .gt 151 21 21 150,
    .ite .gt 147 21 152 21,
    .bin .sub 39 17,
    .bin .mul 20 154,
    .una .neg 155,
    .una .neg 43,
    .ite .gt 157 21 49 21,
    .bin .sub 49 158,
    .ite .gt 156 21 21 159,
    .ite .gt 153 21 160 21,
    .bin .mul 15 27,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 32 163,
    .bin .sub 162 164,
    .ite .gt 165 21 49 21,
    .bin .sub 49 166,
    .ite .gt 161 21 167 21,
    .bin .sub 50 38,
    .bin .sub 53 0,
    .bin .sub 38 170,
    .ite .gt 171 21 49 21,
    .bin .sub 49 172,
    .ite .gt 169 21 21 173,
    .ite .gt 168 21 174 21,
    .bin .sub 59 1,
    .bin .sub 44 176,
    .ite .gt 177 21 49 21,
    .bin .sub 49 178,
    .ite .gt 175 21 179 21,
    .bin .sub 59 2,
    .bin .sub 48 181,
    .ite .gt 182 21 49 21,
    .bin .sub 49 183,
    .ite .gt 180 21 184 21,
    .una .abs 0,
    .una .abs 1,
    .bin .add 186 187,
    .una .abs 2,
    .bin .add 188 189,
    .una .abs 3,
    .bin .add 190 191,
    .una .abs 7,
    .bin .add 192 193,
    .una .abs 8,
    .bin .add 194 195,
    .una .abs 9,
    .bin .add 196 197,
    .una .abs 10,
    .bin .add 198 199,
    .una .abs 11,
    .bin .add 200 201,
    .una .abs 12,
    .bin .add 202 203,
    .una .abs 13,
    .bin .add 204 205,
    .una .abs 14,
    .bin .add 206 207,
    .una .abs 15,
    .bin .add 208 209,
    .una .abs 16,
    .bin .add 210 211,
    .una .abs 17,
    .bin .add 212 213,
    .una .abs 18,
    .bin .add 214 215,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 217 216,
    .ite .gt 218 21 49 21,
    .una .neg 7,
    .ite .gt 220 21 21 219,
    .ite .gt 7 21 21 221,
    .ite .gt 222 21 185 21,
    .ite .gt 223 21 39 0,
    .bin .add 1 44,
    .ite .gt 223 21 225 1,
    .bin .add 2 48,
    .ite .gt 223 21 227 2,
    .bin .sub 14 225,
    .ite .gt 229 21 3 49,
    .ite .gt 223 21 230 3,
    .ite .gt 223 21 43 4,
    .ite .gt 223 21 45 5,
    .bin .mul 19 41,
    .ite .gt 223 21 234 6,
    .ite .gt 223 21 21 49,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f0a36e2eb1c432d (7378697629483821) 147573952589676412928,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3da5fd7fe1796495 (6189700196426901) 618970019642690137449562112,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936],
  [224, 226, 228, 231, 232, 233, 235, 236], [⟨.ge, 0, 21⟩, ⟨.le, 0, 53⟩, ⟨.ge, 1, 21⟩, ⟨.le, 1, 59⟩, ⟨.ge, 2, 21⟩, ⟨.le, 2, 59⟩, ⟨.ge, 3, 21⟩, ⟨.le, 3, 49⟩, ⟨.ge, 7, 21⟩, ⟨.le, 7, 21⟩, ⟨.ge, 8, 237⟩, ⟨.le, 8, 238⟩, ⟨.ge, 9, 239⟩, ⟨.le, 9, 240⟩, ⟨.ge, 10, 91⟩, ⟨.le, 10, 95⟩, ⟨.ge, 11, 241⟩, ⟨.le, 11, 242⟩, ⟨.ge, 12, 241⟩, ⟨.le, 12, 243⟩, ⟨.ge, 13, 21⟩, ⟨.le, 13, 244⟩, ⟨.ge, 14, 243⟩, ⟨.le, 14, 49⟩, ⟨.ge, 15, 243⟩, ⟨.le, 15, 245⟩, ⟨.ge, 16, 21⟩, ⟨.le, 16, 59⟩, ⟨.ge, 17, 140⟩, ⟨.le, 17, 144⟩, ⟨.ge, 18, 21⟩, ⟨.le, 18, 49⟩]⟩

def B0 : List Node := [.bin .mul 8 16, .bin .sub 0 17, .lit 0x0000000000000000 (0) 1, .ite .gt 20 21 11 21, .bin .mul 17 22, .bin .add 19 23, .bin .mul 12 18, .bin .add 22 25, .bin .add 13 26, .bin .mul 0 27, .bin .sub 24 28, .bin .mul 15 29, .una .rcp 10, .bin .mul 9 31, .lit 0x3fe0000000000000 (1) 2, .bin .mul 15 33, .bin .mul 27 34, .bin .add 32 35, .una .rcp 36, .bin .mul 30 37, .bin .add 0 38, .bin .mul 33 38, .bin .add 0 40, .bin .sub 41 17, .bin .mul 22 42]
def B1 : List Node := [.bin .mul 15 43, .bin .mul 25 41, .bin .mul 13 41, .bin .add 45 46, .bin .mul 15 47, .lit 0x3ff0000000000000 (1) 1, .una .neg 0, .ite .gt 50 21 49 21, .bin .sub 49 51, .lit 0x4187d78400000000 (50000000) 1, .bin .sub 0 53, .ite .gt 54 21 21 52, .una .neg 1, .ite .gt 56 21 49 21, .bin .sub 49 57, .lit 0x4014000000000000 (5) 1, .bin .sub 1 59, .ite .gt 60 21 21 58, .ite .gt 55 21 61 21, .una .neg 2, .ite .gt 63 21 49 21, .bin .sub 49 64, .bin .sub 2 59, .ite .gt 66 21 21 65, .ite .gt 62 21 67 21]
def B2 : List Node := [.una .neg 3, .ite .gt 69 21 49 21, .bin .sub 49 70, .bin .sub 3 49, .ite .gt 72 21 21 71, .ite .gt 68 21 73 21, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 75 8, .ite .gt 76 21 49 21, .bin .sub 49 77, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 8 79, .ite .gt 80 21 21 78, .ite .gt 74 21 81 21, .lit 0x3f0a36e2eb1c432d (1) 20000, .bin .sub 83 9, .ite .gt 84 21 49 21, .bin .sub 49 85, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 9 87, .ite .gt 88 21 21 86, .ite .gt 82 21 89 21, .lit 0x41bdcd6500000000 (500000000) 1, .bin .sub 91 10, .ite .gt 92 21 49 21]
def B3 : List Node := [.bin .sub 49 93, .lit 0x41e65a0bc0000000 (3000000000) 1, .bin .sub 10 95, .ite .gt 96 21 21 94, .ite .gt 90 21 97 21, .lit 0x3da5fd7fe1796495 (1) 100000000000, .bin .sub 99 11, .ite .gt 100 21 49 21, .bin .sub 49 101, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 11 103, .ite .gt 104 21 21 102, .ite .gt 98 21 105 21, .bin .sub 99 12, .ite .gt 107 21 49 21, .bin .sub 49 108, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 12 110, .ite .gt 111 21 21 109, .ite .gt 106 21 112 21, .una .neg 13, .ite .gt 114 21 49 21, .bin .sub 49 115, .lit 0x3e45798ee2308c3a (1) 100000000, .bin .sub 13 117]
def B4 : List Node := [.ite .gt 118 21 21 116, .ite .gt 113 21 119 21, .bin .sub 110 14, .ite .gt 121 21 49 21, .bin .sub 49 122, .bin .sub 14 49, .ite .gt 124 21 21 123, .ite .gt 120 21 125 21, .bin .sub 110 15, .ite .gt 127 21 49 21, .bin .sub 49 128, .lit 0x3fa999999999999a (1) 20, .bin .sub 15 130, .ite .gt 131 21 21 129, .ite .gt 126 21 132 21, .una .neg 16, .ite .gt 134 21 49 21, .bin .sub 49 135, .bin .sub 16 59, .ite .gt 137 21 21 136, .ite .gt 133 21 138 21, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 140 17, .ite .gt 141 21 49 21, .bin .sub 49 142]
def B5 : List Node := [.lit 0x4185752a00000000 (45000000) 1, .bin .sub 17 144, .ite .gt 145 21 21 143, .ite .gt 139 21 146 21, .una .neg 18, .ite .gt 148 21 49 21, .bin .sub 49 149, .bin .sub 18 49, .ite .gt 151 21 21 150, .ite .gt 147 21 152 21, .bin .sub 39 17, .bin .mul 20 154, .una .neg 155, .una .neg 43, .ite .gt 157 21 49 21, .bin .sub 49 158, .ite .gt 156 21 21 159, .ite .gt 153 21 160 21, .bin .mul 15 27, .lit 0x4010000000000000 (4) 1, .bin .mul 32 163, .bin .sub 162 164, .ite .gt 165 21 49 21, .bin .sub 49 166, .ite .gt 161 21 167 21]
def B6 : List Node := [.bin .sub 50 38, .bin .sub 53 0, .bin .sub 38 170, .ite .gt 171 21 49 21, .bin .sub 49 172, .ite .gt 169 21 21 173, .ite .gt 168 21 174 21, .bin .sub 59 1, .bin .sub 44 176, .ite .gt 177 21 49 21, .bin .sub 49 178, .ite .gt 175 21 179 21, .bin .sub 59 2, .bin .sub 48 181, .ite .gt 182 21 49 21, .bin .sub 49 183, .ite .gt 180 21 184 21, .una .abs 0, .una .abs 1, .bin .add 186 187, .una .abs 2, .bin .add 188 189, .una .abs 3, .bin .add 190 191, .una .abs 7]
def B7 : List Node := [.bin .add 192 193, .una .abs 8, .bin .add 194 195, .una .abs 9, .bin .add 196 197, .una .abs 10, .bin .add 198 199, .una .abs 11, .bin .add 200 201, .una .abs 12, .bin .add 202 203, .una .abs 13, .bin .add 204 205, .una .abs 14, .bin .add 206 207, .una .abs 15, .bin .add 208 209, .una .abs 16, .bin .add 210 211, .una .abs 17, .bin .add 212 213, .una .abs 18, .bin .add 214 215, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 217 216]
def B8 : List Node := [.ite .gt 218 21 49 21, .una .neg 7, .ite .gt 220 21 21 219, .ite .gt 7 21 21 221, .ite .gt 222 21 185 21, .ite .gt 223 21 39 0, .bin .add 1 44, .ite .gt 223 21 225 1, .bin .add 2 48, .ite .gt 223 21 227 2, .bin .sub 14 225, .ite .gt 229 21 3 49, .ite .gt 223 21 230 3, .ite .gt 223 21 43 4, .ite .gt 223 21 45 5, .bin .mul 19 41, .ite .gt 223 21 234 6, .ite .gt 223 21 21 49, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f0a36e2eb1c432d (7378697629483821) 147573952589676412928, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3da5fd7fe1796495 (6189700196426901) 618970019642690137449562112, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
def B9 : List Node := [.lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936]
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
theorem S0 (E : Eqs s u f) : f 19 = f 8 * f 16 ∧ f 20 = f 0 - f 17 ∧ f 21 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 22 = sel (f 21 < f 20) (f 11) (f 21) ∧ f 23 = f 17 * f 22 ∧ f 24 = f 19 + f 23 ∧ f 25 = f 12 * f 18 ∧ f 26 = f 22 + f 25 ∧ f 27 = f 13 + f 26 ∧ f 28 = f 0 * f 27 ∧ f 29 = f 24 - f 28 ∧ f 30 = f 15 * f 29 ∧ f 31 = (f 10)⁻¹ ∧ f 32 = f 9 * f 31 ∧ f 33 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 34 = f 15 * f 33 ∧ f 35 = f 27 * f 34 ∧ f 36 = f 32 + f 35 ∧ f 37 = (f 36)⁻¹ ∧ f 38 = f 30 * f 37 ∧ f 39 = f 0 + f 38 ∧ f 40 = f 33 * f 38 ∧ f 41 = f 0 + f 40 ∧ f 42 = f 41 - f 17 ∧ f 43 = f 22 * f 42 ∧ True := (k0 E).1
theorem r19 (E : Eqs s u f) : f 19 = f 8 * f 16 := (S0 E).1
theorem r20 (E : Eqs s u f) : f 20 = f 0 - f 17 := (S0 E).2.1
theorem r21 (E : Eqs s u f) : f 21 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 21 < f 20) (f 11) (f 21) := (S0 E).2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 17 * f 22 := (S0 E).2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 19 + f 23 := (S0 E).2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 12 * f 18 := (S0 E).2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 22 + f 25 := (S0 E).2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 13 + f 26 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 0 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 24 - f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 15 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (f 10)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 9 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 15 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 27 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 32 + f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (f 36)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 30 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 0 + f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 33 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 0 + f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 41 - f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 22 * f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 44 = f 15 * f 43 ∧ f 45 = f 25 * f 41 ∧ f 46 = f 13 * f 41 ∧ f 47 = f 45 + f 46 ∧ f 48 = f 15 * f 47 ∧ f 49 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = -f 0 ∧ f 51 = sel (f 21 < f 50) (f 49) (f 21) ∧ f 52 = f 49 - f 51 ∧ f 53 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 54 = f 0 - f 53 ∧ f 55 = sel (f 21 < f 54) (f 21) (f 52) ∧ f 56 = -f 1 ∧ f 57 = sel (f 21 < f 56) (f 49) (f 21) ∧ f 58 = f 49 - f 57 ∧ f 59 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 60 = f 1 - f 59 ∧ f 61 = sel (f 21 < f 60) (f 21) (f 58) ∧ f 62 = sel (f 21 < f 55) (f 61) (f 21) ∧ f 63 = -f 2 ∧ f 64 = sel (f 21 < f 63) (f 49) (f 21) ∧ f 65 = f 49 - f 64 ∧ f 66 = f 2 - f 59 ∧ f 67 = sel (f 21 < f 66) (f 21) (f 65) ∧ f 68 = sel (f 21 < f 62) (f 67) (f 21) ∧ True := (k1 E).1
theorem r44 (E : Eqs s u f) : f 44 = f 15 * f 43 := (S1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 25 * f 41 := (S1 E).2.1
theorem r46 (E : Eqs s u f) : f 46 = f 13 * f 41 := (S1 E).2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 45 + f 46 := (S1 E).2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 15 * f 47 := (S1 E).2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = -f 0 := (S1 E).2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 21 < f 50) (f 49) (f 21) := (S1 E).2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 49 - f 51 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((50000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 0 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 21 < f 54) (f 21) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 21 < f 56) (f 49) (f 21) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 49 - f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 1 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 21 < f 60) (f 21) (f 58) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 21 < f 55) (f 61) (f 21) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 21 < f 63) (f 49) (f 21) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 49 - f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 2 - f 59 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 21 < f 66) (f 21) (f 65) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 21 < f 62) (f 67) (f 21) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 69 = -f 3 ∧ f 70 = sel (f 21 < f 69) (f 49) (f 21) ∧ f 71 = f 49 - f 70 ∧ f 72 = f 3 - f 49 ∧ f 73 = sel (f 21 < f 72) (f 21) (f 71) ∧ f 74 = sel (f 21 < f 68) (f 73) (f 21) ∧ f 75 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 76 = f 75 - f 8 ∧ f 77 = sel (f 21 < f 76) (f 49) (f 21) ∧ f 78 = f 49 - f 77 ∧ f 79 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 80 = f 8 - f 79 ∧ f 81 = sel (f 21 < f 80) (f 21) (f 78) ∧ f 82 = sel (f 21 < f 74) (f 81) (f 21) ∧ f 83 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 84 = f 83 - f 9 ∧ f 85 = sel (f 21 < f 84) (f 49) (f 21) ∧ f 86 = f 49 - f 85 ∧ f 87 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 88 = f 9 - f 87 ∧ f 89 = sel (f 21 < f 88) (f 21) (f 86) ∧ f 90 = sel (f 21 < f 82) (f 89) (f 21) ∧ f 91 = (((500000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 91 - f 10 ∧ f 93 = sel (f 21 < f 92) (f 49) (f 21) ∧ True := (k2 E).1
theorem r69 (E : Eqs s u f) : f 69 = -f 3 := (S2 E).1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 21 < f 69) (f 49) (f 21) := (S2 E).2.1
theorem r71 (E : Eqs s u f) : f 71 = f 49 - f 70 := (S2 E).2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 3 - f 49 := (S2 E).2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 21 < f 72) (f 21) (f 71) := (S2 E).2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 21 < f 68) (f 73) (f 21) := (S2 E).2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 75 - f 8 := (S2 E).2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 21 < f 76) (f 49) (f 21) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 49 - f 77 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 8 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 21 < f 80) (f 21) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 21 < f 74) (f 81) (f 21) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((1) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 83 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 21 < f 84) (f 49) (f 21) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 49 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 9 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 21 < f 88) (f 21) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 21 < f 82) (f 89) (f 21) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = (((500000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 91 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 21 < f 92) (f 49) (f 21) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 94 = f 49 - f 93 ∧ f 95 = (((3000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 96 = f 10 - f 95 ∧ f 97 = sel (f 21 < f 96) (f 21) (f 94) ∧ f 98 = sel (f 21 < f 90) (f 97) (f 21) ∧ f 99 = (((1) : ℤ) : ℝ) / ((100000000000 : ℕ) : ℝ) ∧ f 100 = f 99 - f 11 ∧ f 101 = sel (f 21 < f 100) (f 49) (f 21) ∧ f 102 = f 49 - f 101 ∧ f 103 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 104 = f 11 - f 103 ∧ f 105 = sel (f 21 < f 104) (f 21) (f 102) ∧ f 106 = sel (f 21 < f 98) (f 105) (f 21) ∧ f 107 = f 99 - f 12 ∧ f 108 = sel (f 21 < f 107) (f 49) (f 21) ∧ f 109 = f 49 - f 108 ∧ f 110 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 111 = f 12 - f 110 ∧ f 112 = sel (f 21 < f 111) (f 21) (f 109) ∧ f 113 = sel (f 21 < f 106) (f 112) (f 21) ∧ f 114 = -f 13 ∧ f 115 = sel (f 21 < f 114) (f 49) (f 21) ∧ f 116 = f 49 - f 115 ∧ f 117 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) ∧ f 118 = f 13 - f 117 ∧ True := (k3 E).1
theorem r94 (E : Eqs s u f) : f 94 = f 49 - f 93 := (S3 E).1
theorem r95 (E : Eqs s u f) : f 95 = (((3000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r96 (E : Eqs s u f) : f 96 = f 10 - f 95 := (S3 E).2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 21 < f 96) (f 21) (f 94) := (S3 E).2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 21 < f 90) (f 97) (f 21) := (S3 E).2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = (((1) : ℤ) : ℝ) / ((100000000000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 99 - f 11 := (S3 E).2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 21 < f 100) (f 49) (f 21) := (S3 E).2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 49 - f 101 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 11 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 21 < f 104) (f 21) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 21 < f 98) (f 105) (f 21) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 99 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 21 < f 107) (f 49) (f 21) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 49 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 12 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 21 < f 111) (f 21) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 21 < f 106) (f 112) (f 21) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = -f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 21 < f 114) (f 49) (f 21) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 49 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 13 - f 117 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 119 = sel (f 21 < f 118) (f 21) (f 116) ∧ f 120 = sel (f 21 < f 113) (f 119) (f 21) ∧ f 121 = f 110 - f 14 ∧ f 122 = sel (f 21 < f 121) (f 49) (f 21) ∧ f 123 = f 49 - f 122 ∧ f 124 = f 14 - f 49 ∧ f 125 = sel (f 21 < f 124) (f 21) (f 123) ∧ f 126 = sel (f 21 < f 120) (f 125) (f 21) ∧ f 127 = f 110 - f 15 ∧ f 128 = sel (f 21 < f 127) (f 49) (f 21) ∧ f 129 = f 49 - f 128 ∧ f 130 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 131 = f 15 - f 130 ∧ f 132 = sel (f 21 < f 131) (f 21) (f 129) ∧ f 133 = sel (f 21 < f 126) (f 132) (f 21) ∧ f 134 = -f 16 ∧ f 135 = sel (f 21 < f 134) (f 49) (f 21) ∧ f 136 = f 49 - f 135 ∧ f 137 = f 16 - f 59 ∧ f 138 = sel (f 21 < f 137) (f 21) (f 136) ∧ f 139 = sel (f 21 < f 133) (f 138) (f 21) ∧ f 140 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 141 = f 140 - f 17 ∧ f 142 = sel (f 21 < f 141) (f 49) (f 21) ∧ f 143 = f 49 - f 142 ∧ True := (k4 E).1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 21 < f 118) (f 21) (f 116) := (S4 E).1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 21 < f 113) (f 119) (f 21) := (S4 E).2.1
theorem r121 (E : Eqs s u f) : f 121 = f 110 - f 14 := (S4 E).2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 21 < f 121) (f 49) (f 21) := (S4 E).2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 49 - f 122 := (S4 E).2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 14 - f 49 := (S4 E).2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 21 < f 124) (f 21) (f 123) := (S4 E).2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 21 < f 120) (f 125) (f 21) := (S4 E).2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 110 - f 15 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 21 < f 127) (f 49) (f 21) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 49 - f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 15 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 21 < f 131) (f 21) (f 129) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 21 < f 126) (f 132) (f 21) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = -f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 21 < f 134) (f 49) (f 21) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 49 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 16 - f 59 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 21 < f 137) (f 21) (f 136) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 21 < f 133) (f 138) (f 21) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 140 - f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 21 < f 141) (f 49) (f 21) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 49 - f 142 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 144 = (((45000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 145 = f 17 - f 144 ∧ f 146 = sel (f 21 < f 145) (f 21) (f 143) ∧ f 147 = sel (f 21 < f 139) (f 146) (f 21) ∧ f 148 = -f 18 ∧ f 149 = sel (f 21 < f 148) (f 49) (f 21) ∧ f 150 = f 49 - f 149 ∧ f 151 = f 18 - f 49 ∧ f 152 = sel (f 21 < f 151) (f 21) (f 150) ∧ f 153 = sel (f 21 < f 147) (f 152) (f 21) ∧ f 154 = f 39 - f 17 ∧ f 155 = f 20 * f 154 ∧ f 156 = -f 155 ∧ f 157 = -f 43 ∧ f 158 = sel (f 21 < f 157) (f 49) (f 21) ∧ f 159 = f 49 - f 158 ∧ f 160 = sel (f 21 < f 156) (f 21) (f 159) ∧ f 161 = sel (f 21 < f 153) (f 160) (f 21) ∧ f 162 = f 15 * f 27 ∧ f 163 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 164 = f 32 * f 163 ∧ f 165 = f 162 - f 164 ∧ f 166 = sel (f 21 < f 165) (f 49) (f 21) ∧ f 167 = f 49 - f 166 ∧ f 168 = sel (f 21 < f 161) (f 167) (f 21) ∧ True := (k5 E).1
theorem r144 (E : Eqs s u f) : f 144 = (((45000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).1
theorem r145 (E : Eqs s u f) : f 145 = f 17 - f 144 := (S5 E).2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 21 < f 145) (f 21) (f 143) := (S5 E).2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 21 < f 139) (f 146) (f 21) := (S5 E).2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = -f 18 := (S5 E).2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = sel (f 21 < f 148) (f 49) (f 21) := (S5 E).2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 49 - f 149 := (S5 E).2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 18 - f 49 := (S5 E).2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 21 < f 151) (f 21) (f 150) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 21 < f 147) (f 152) (f 21) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 39 - f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 20 * f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = -f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = -f 43 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 21 < f 157) (f 49) (f 21) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 49 - f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 21 < f 156) (f 21) (f 159) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 21 < f 153) (f 160) (f 21) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 15 * f 27 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 32 * f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 162 - f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = sel (f 21 < f 165) (f 49) (f 21) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 49 - f 166 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = sel (f 21 < f 161) (f 167) (f 21) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 169 = f 50 - f 38 ∧ f 170 = f 53 - f 0 ∧ f 171 = f 38 - f 170 ∧ f 172 = sel (f 21 < f 171) (f 49) (f 21) ∧ f 173 = f 49 - f 172 ∧ f 174 = sel (f 21 < f 169) (f 21) (f 173) ∧ f 175 = sel (f 21 < f 168) (f 174) (f 21) ∧ f 176 = f 59 - f 1 ∧ f 177 = f 44 - f 176 ∧ f 178 = sel (f 21 < f 177) (f 49) (f 21) ∧ f 179 = f 49 - f 178 ∧ f 180 = sel (f 21 < f 175) (f 179) (f 21) ∧ f 181 = f 59 - f 2 ∧ f 182 = f 48 - f 181 ∧ f 183 = sel (f 21 < f 182) (f 49) (f 21) ∧ f 184 = f 49 - f 183 ∧ f 185 = sel (f 21 < f 180) (f 184) (f 21) ∧ f 186 = |f 0| ∧ f 187 = |f 1| ∧ f 188 = f 186 + f 187 ∧ f 189 = |f 2| ∧ f 190 = f 188 + f 189 ∧ f 191 = |f 3| ∧ f 192 = f 190 + f 191 ∧ f 193 = |f 7| ∧ True := (k6 E).1
theorem r169 (E : Eqs s u f) : f 169 = f 50 - f 38 := (S6 E).1
theorem r170 (E : Eqs s u f) : f 170 = f 53 - f 0 := (S6 E).2.1
theorem r171 (E : Eqs s u f) : f 171 = f 38 - f 170 := (S6 E).2.2.1
theorem r172 (E : Eqs s u f) : f 172 = sel (f 21 < f 171) (f 49) (f 21) := (S6 E).2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 49 - f 172 := (S6 E).2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = sel (f 21 < f 169) (f 21) (f 173) := (S6 E).2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = sel (f 21 < f 168) (f 174) (f 21) := (S6 E).2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 59 - f 1 := (S6 E).2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 44 - f 176 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = sel (f 21 < f 177) (f 49) (f 21) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 49 - f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = sel (f 21 < f 175) (f 179) (f 21) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 59 - f 2 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 48 - f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 21 < f 182) (f 49) (f 21) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 49 - f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 21 < f 180) (f 184) (f 21) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = |f 0| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = |f 1| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 186 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 2| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 3| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 194 = f 192 + f 193 ∧ f 195 = |f 8| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 9| ∧ f 198 = f 196 + f 197 ∧ f 199 = |f 10| ∧ f 200 = f 198 + f 199 ∧ f 201 = |f 11| ∧ f 202 = f 200 + f 201 ∧ f 203 = |f 12| ∧ f 204 = f 202 + f 203 ∧ f 205 = |f 13| ∧ f 206 = f 204 + f 205 ∧ f 207 = |f 14| ∧ f 208 = f 206 + f 207 ∧ f 209 = |f 15| ∧ f 210 = f 208 + f 209 ∧ f 211 = |f 16| ∧ f 212 = f 210 + f 211 ∧ f 213 = |f 17| ∧ f 214 = f 212 + f 213 ∧ f 215 = |f 18| ∧ f 216 = f 214 + f 215 ∧ f 217 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 218 = f 217 - f 216 ∧ True := (k7 E).1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).1
theorem r195 (E : Eqs s u f) : f 195 = |f 8| := (S7 E).2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 9| := (S7 E).2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = |f 10| := (S7 E).2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 198 + f 199 := (S7 E).2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = |f 11| := (S7 E).2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 + f 201 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = |f 12| := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = f 202 + f 203 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = |f 13| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = f 204 + f 205 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = |f 14| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 206 + f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = |f 15| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 208 + f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = |f 16| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 210 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = |f 17| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 212 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = |f 18| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = f 214 + f 215 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = f 217 - f 216 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 219 = sel (f 21 < f 218) (f 49) (f 21) ∧ f 220 = -f 7 ∧ f 221 = sel (f 21 < f 220) (f 21) (f 219) ∧ f 222 = sel (f 21 < f 7) (f 21) (f 221) ∧ f 223 = sel (f 21 < f 222) (f 185) (f 21) ∧ f 224 = sel (f 21 < f 223) (f 39) (f 0) ∧ f 225 = f 1 + f 44 ∧ f 226 = sel (f 21 < f 223) (f 225) (f 1) ∧ f 227 = f 2 + f 48 ∧ f 228 = sel (f 21 < f 223) (f 227) (f 2) ∧ f 229 = f 14 - f 225 ∧ f 230 = sel (f 21 < f 229) (f 3) (f 49) ∧ f 231 = sel (f 21 < f 223) (f 230) (f 3) ∧ f 232 = sel (f 21 < f 223) (f 43) (f 4) ∧ f 233 = sel (f 21 < f 223) (f 45) (f 5) ∧ f 234 = f 19 * f 41 ∧ f 235 = sel (f 21 < f 223) (f 234) (f 6) ∧ f 236 = sel (f 21 < f 223) (f 21) (f 49) ∧ f 237 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 238 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 239 = (((7378697629483821) : ℤ) : ℝ) / ((147573952589676412928 : ℕ) : ℝ) ∧ f 240 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 241 = (((6189700196426901) : ℤ) : ℝ) / ((618970019642690137449562112 : ℕ) : ℝ) ∧ f 242 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 243 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := (k8 E).1
theorem r219 (E : Eqs s u f) : f 219 = sel (f 21 < f 218) (f 49) (f 21) := (S8 E).1
theorem r220 (E : Eqs s u f) : f 220 = -f 7 := (S8 E).2.1
theorem r221 (E : Eqs s u f) : f 221 = sel (f 21 < f 220) (f 21) (f 219) := (S8 E).2.2.1
theorem r222 (E : Eqs s u f) : f 222 = sel (f 21 < f 7) (f 21) (f 221) := (S8 E).2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 21 < f 222) (f 185) (f 21) := (S8 E).2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 21 < f 223) (f 39) (f 0) := (S8 E).2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 1 + f 44 := (S8 E).2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = sel (f 21 < f 223) (f 225) (f 1) := (S8 E).2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 2 + f 48 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = sel (f 21 < f 223) (f 227) (f 2) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 14 - f 225 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = sel (f 21 < f 229) (f 3) (f 49) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = sel (f 21 < f 223) (f 230) (f 3) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = sel (f 21 < f 223) (f 43) (f 4) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = sel (f 21 < f 223) (f 45) (f 5) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = f 19 * f 41 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r235 (E : Eqs s u f) : f 235 = sel (f 21 < f 223) (f 234) (f 6) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r236 (E : Eqs s u f) : f 236 = sel (f 21 < f 223) (f 21) (f 49) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r237 (E : Eqs s u f) : f 237 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = (((7378697629483821) : ℤ) : ℝ) / ((147573952589676412928 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = (((6189700196426901) : ℤ) : ℝ) / ((618970019642690137449562112 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 244 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) ∧ f 245 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ True := a9 E
theorem r244 (E : Eqs s u f) : f 244 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) := (S9 E).1
theorem r245 (E : Eqs s u f) : f 245 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S9 E).2.1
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
theorem n21 (E : Eqs s u f) : f 21 = (0:ℝ) := lit_of (r21 E) (by norm_num)
theorem n33 (E : Eqs s u f) : f 33 = (1/2:ℝ) := lit_of (r33 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (1:ℝ) := lit_of (r49 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (50000000:ℝ) := lit_of (r53 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (5:ℝ) := lit_of (r59 E) (by norm_num)
theorem n75 (E : Eqs s u f) : f 75 = (1/10000:ℝ) := lit_of (r75 E) (by norm_num)
theorem n79 (E : Eqs s u f) : f 79 = (1/50:ℝ) := lit_of (r79 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (1/20000:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (1/100:ℝ) := lit_of (r87 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (500000000:ℝ) := lit_of (r91 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (3000000000:ℝ) := lit_of (r95 E) (by norm_num)
theorem n99 (E : Eqs s u f) : f 99 = (1/100000000000:ℝ) := lit_of (r99 E) (by norm_num)
theorem n103 (E : Eqs s u f) : f 103 = (1/1000000:ℝ) := lit_of (r103 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (1/100000:ℝ) := lit_of (r110 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (1/100000000:ℝ) := lit_of (r117 E) (by norm_num)
theorem n130 (E : Eqs s u f) : f 130 = (1/20:ℝ) := lit_of (r130 E) (by norm_num)
theorem n140 (E : Eqs s u f) : f 140 = (100000:ℝ) := lit_of (r140 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (45000000:ℝ) := lit_of (r144 E) (by norm_num)
theorem n163 (E : Eqs s u f) : f 163 = (4:ℝ) := lit_of (r163 E) (by norm_num)
theorem n217 (E : Eqs s u f) : f 217 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r217 E) (by norm_num)
theorem n237 (E : Eqs s u f) : f 237 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r237 E) (by norm_num)
theorem n238 (E : Eqs s u f) : f 238 = (5764607523034235/288230376151711744:ℝ) := lit_of (r238 E) (by norm_num)
theorem n239 (E : Eqs s u f) : f 239 = (7378697629483821/147573952589676412928:ℝ) := lit_of (r239 E) (by norm_num)
theorem n240 (E : Eqs s u f) : f 240 = (5764607523034235/576460752303423488:ℝ) := lit_of (r240 E) (by norm_num)
theorem n241 (E : Eqs s u f) : f 241 = (6189700196426901/618970019642690137449562112:ℝ) := lit_of (r241 E) (by norm_num)
theorem n242 (E : Eqs s u f) : f 242 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r242 E) (by norm_num)
theorem n243 (E : Eqs s u f) : f 243 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r243 E) (by norm_num)
theorem n244 (E : Eqs s u f) : f 244 = (3022314549036573/302231454903657293676544:ℝ) := lit_of (r244 E) (by norm_num)
theorem n245 (E : Eqs s u f) : f 245 = (3602879701896397/72057594037927936:ℝ) := lit_of (r245 E) (by norm_num)
def P51 (f : ℕ → ℝ) : Prop := (f 21 < f 50)
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_if (r51 E) (n49 E) (n21 E) Iff.rfl
def P52 (f : ℕ → ℝ) : Prop := ¬P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_not (r52 E) (n49 E) (b51 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 54) ∧ P52 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n21 E) (b52 E)
def P57 (f : ℕ → ℝ) : Prop := (f 21 < f 56)
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_if (r57 E) (n49 E) (n21 E) Iff.rfl
def P58 (f : ℕ → ℝ) : Prop := ¬P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_not (r58 E) (n49 E) (b57 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 60) ∧ P58 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n21 E) (b58 E)
def P62 (f : ℕ → ℝ) : Prop := P55 f ∧ P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and (r62 E) ((gt_zero (n21 E) rfl).trans (says_pos (b55 E))) (b61 E) (n21 E)
def P64 (f : ℕ → ℝ) : Prop := (f 21 < f 63)
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_if (r64 E) (n49 E) (n21 E) Iff.rfl
def P65 (f : ℕ → ℝ) : Prop := ¬P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_not (r65 E) (n49 E) (b64 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 66) ∧ P65 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n21 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := P62 f ∧ P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and (r68 E) ((gt_zero (n21 E) rfl).trans (says_pos (b62 E))) (b67 E) (n21 E)
def P70 (f : ℕ → ℝ) : Prop := (f 21 < f 69)
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_if (r70 E) (n49 E) (n21 E) Iff.rfl
def P71 (f : ℕ → ℝ) : Prop := ¬P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_not (r71 E) (n49 E) (b70 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n21 E) (b71 E)
def P74 (f : ℕ → ℝ) : Prop := P68 f ∧ P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and (r74 E) ((gt_zero (n21 E) rfl).trans (says_pos (b68 E))) (b73 E) (n21 E)
def P77 (f : ℕ → ℝ) : Prop := (f 21 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n49 E) (n21 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n49 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 80) ∧ P78 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n21 E) (b78 E)
def P82 (f : ℕ → ℝ) : Prop := P74 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n21 E) rfl).trans (says_pos (b74 E))) (b81 E) (n21 E)
def P85 (f : ℕ → ℝ) : Prop := (f 21 < f 84)
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_if (r85 E) (n49 E) (n21 E) Iff.rfl
def P86 (f : ℕ → ℝ) : Prop := ¬P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_not (r86 E) (n49 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 88) ∧ P86 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n21 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := P82 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n21 E) rfl).trans (says_pos (b82 E))) (b89 E) (n21 E)
def P93 (f : ℕ → ℝ) : Prop := (f 21 < f 92)
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_if (r93 E) (n49 E) (n21 E) Iff.rfl
def P94 (f : ℕ → ℝ) : Prop := ¬P93 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_not (r94 E) (n49 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 96) ∧ P94 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n21 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := P90 f ∧ P97 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and (r98 E) ((gt_zero (n21 E) rfl).trans (says_pos (b90 E))) (b97 E) (n21 E)
def P101 (f : ℕ → ℝ) : Prop := (f 21 < f 100)
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_if (r101 E) (n49 E) (n21 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬P101 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_not (r102 E) (n49 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 104) ∧ P102 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n21 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := P98 f ∧ P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and (r106 E) ((gt_zero (n21 E) rfl).trans (says_pos (b98 E))) (b105 E) (n21 E)
def P108 (f : ℕ → ℝ) : Prop := (f 21 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n49 E) (n21 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n49 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 111) ∧ P109 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n21 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := P106 f ∧ P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and (r113 E) ((gt_zero (n21 E) rfl).trans (says_pos (b106 E))) (b112 E) (n21 E)
def P115 (f : ℕ → ℝ) : Prop := (f 21 < f 114)
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_if (r115 E) (n49 E) (n21 E) Iff.rfl
def P116 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_not (r116 E) (n49 E) (b115 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 118) ∧ P116 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n21 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := P113 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n21 E) rfl).trans (says_pos (b113 E))) (b119 E) (n21 E)
def P122 (f : ℕ → ℝ) : Prop := (f 21 < f 121)
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_if (r122 E) (n49 E) (n21 E) Iff.rfl
def P123 (f : ℕ → ℝ) : Prop := ¬P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_not (r123 E) (n49 E) (b122 E)
def P125 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 124) ∧ P123 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and_not (r125 E) Iff.rfl (n21 E) (b123 E)
def P126 (f : ℕ → ℝ) : Prop := P120 f ∧ P125 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and (r126 E) ((gt_zero (n21 E) rfl).trans (says_pos (b120 E))) (b125 E) (n21 E)
def P128 (f : ℕ → ℝ) : Prop := (f 21 < f 127)
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_if (r128 E) (n49 E) (n21 E) Iff.rfl
def P129 (f : ℕ → ℝ) : Prop := ¬P128 f
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_not (r129 E) (n49 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 131) ∧ P129 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and_not (r132 E) Iff.rfl (n21 E) (b129 E)
def P133 (f : ℕ → ℝ) : Prop := P126 f ∧ P132 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and (r133 E) ((gt_zero (n21 E) rfl).trans (says_pos (b126 E))) (b132 E) (n21 E)
def P135 (f : ℕ → ℝ) : Prop := (f 21 < f 134)
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_if (r135 E) (n49 E) (n21 E) Iff.rfl
def P136 (f : ℕ → ℝ) : Prop := ¬P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_not (r136 E) (n49 E) (b135 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 137) ∧ P136 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n21 E) (b136 E)
def P139 (f : ℕ → ℝ) : Prop := P133 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n21 E) rfl).trans (says_pos (b133 E))) (b138 E) (n21 E)
def P142 (f : ℕ → ℝ) : Prop := (f 21 < f 141)
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_if (r142 E) (n49 E) (n21 E) Iff.rfl
def P143 (f : ℕ → ℝ) : Prop := ¬P142 f
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_not (r143 E) (n49 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 145) ∧ P143 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n21 E) (b143 E)
def P147 (f : ℕ → ℝ) : Prop := P139 f ∧ P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and (r147 E) ((gt_zero (n21 E) rfl).trans (says_pos (b139 E))) (b146 E) (n21 E)
def P149 (f : ℕ → ℝ) : Prop := (f 21 < f 148)
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_if (r149 E) (n49 E) (n21 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_not (r150 E) (n49 E) (b149 E)
def P152 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 151) ∧ P150 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_and_not (r152 E) Iff.rfl (n21 E) (b150 E)
def P153 (f : ℕ → ℝ) : Prop := P147 f ∧ P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and (r153 E) ((gt_zero (n21 E) rfl).trans (says_pos (b147 E))) (b152 E) (n21 E)
def P158 (f : ℕ → ℝ) : Prop := (f 21 < f 157)
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_if (r158 E) (n49 E) (n21 E) Iff.rfl
def P159 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b159 (E : Eqs s u f) : Says (f 159) (P159 f) := says_not (r159 E) (n49 E) (b158 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 156) ∧ P159 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n21 E) (b159 E)
def P161 (f : ℕ → ℝ) : Prop := P153 f ∧ P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and (r161 E) ((gt_zero (n21 E) rfl).trans (says_pos (b153 E))) (b160 E) (n21 E)
def P166 (f : ℕ → ℝ) : Prop := (f 21 < f 165)
theorem b166 (E : Eqs s u f) : Says (f 166) (P166 f) := says_if (r166 E) (n49 E) (n21 E) Iff.rfl
def P167 (f : ℕ → ℝ) : Prop := ¬P166 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_not (r167 E) (n49 E) (b166 E)
def P168 (f : ℕ → ℝ) : Prop := P161 f ∧ P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_and (r168 E) ((gt_zero (n21 E) rfl).trans (says_pos (b161 E))) (b167 E) (n21 E)
def P172 (f : ℕ → ℝ) : Prop := (f 21 < f 171)
theorem b172 (E : Eqs s u f) : Says (f 172) (P172 f) := says_if (r172 E) (n49 E) (n21 E) Iff.rfl
def P173 (f : ℕ → ℝ) : Prop := ¬P172 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_not (r173 E) (n49 E) (b172 E)
def P174 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 169) ∧ P173 f
theorem b174 (E : Eqs s u f) : Says (f 174) (P174 f) := says_and_not (r174 E) Iff.rfl (n21 E) (b173 E)
def P175 (f : ℕ → ℝ) : Prop := P168 f ∧ P174 f
theorem b175 (E : Eqs s u f) : Says (f 175) (P175 f) := says_and (r175 E) ((gt_zero (n21 E) rfl).trans (says_pos (b168 E))) (b174 E) (n21 E)
def P178 (f : ℕ → ℝ) : Prop := (f 21 < f 177)
theorem b178 (E : Eqs s u f) : Says (f 178) (P178 f) := says_if (r178 E) (n49 E) (n21 E) Iff.rfl
def P179 (f : ℕ → ℝ) : Prop := ¬P178 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_not (r179 E) (n49 E) (b178 E)
def P180 (f : ℕ → ℝ) : Prop := P175 f ∧ P179 f
theorem b180 (E : Eqs s u f) : Says (f 180) (P180 f) := says_and (r180 E) ((gt_zero (n21 E) rfl).trans (says_pos (b175 E))) (b179 E) (n21 E)
def P183 (f : ℕ → ℝ) : Prop := (f 21 < f 182)
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_if (r183 E) (n49 E) (n21 E) Iff.rfl
def P184 (f : ℕ → ℝ) : Prop := ¬P183 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_not (r184 E) (n49 E) (b183 E)
def P185 (f : ℕ → ℝ) : Prop := P180 f ∧ P184 f
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_and (r185 E) ((gt_zero (n21 E) rfl).trans (says_pos (b180 E))) (b184 E) (n21 E)
def P219 (f : ℕ → ℝ) : Prop := (f 21 < f 218)
theorem b219 (E : Eqs s u f) : Says (f 219) (P219 f) := says_if (r219 E) (n49 E) (n21 E) Iff.rfl
def P221 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 220) ∧ P219 f
theorem b221 (E : Eqs s u f) : Says (f 221) (P221 f) := says_and_not (r221 E) Iff.rfl (n21 E) (b219 E)
def P222 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 7) ∧ P221 f
theorem b222 (E : Eqs s u f) : Says (f 222) (P222 f) := says_and_not (r222 E) Iff.rfl (n21 E) (b221 E)
def P223 (f : ℕ → ℝ) : Prop := P222 f ∧ P185 f
theorem b223 (E : Eqs s u f) : Says (f 223) (P223 f) := says_and (r223 E) ((gt_zero (n21 E) rfl).trans (says_pos (b222 E))) (b185 E) (n21 E)
def P236 (f : ℕ → ℝ) : Prop := ¬P223 f
theorem b236 (E : Eqs s u f) : Says (f 236) (P236 f) := says_unless (r236 E) (n21 E) (n49 E) ((gt_zero (n21 E) rfl).trans (says_pos (b223 E)))
noncomputable def p50 (s u : ℕ → ℝ) : ℝ := (-(s 0))
theorem t50 (E : Eqs s u f) : f 50 = (p50 s u) := (neg_of (r50 E) (l0 E))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 21 < f 50) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((t50 E).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 21 < f 54) ↔ ((s 0) ≤ (50000000:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r54 E) (l0 E) (n53 E))))
theorem g2 (E : Eqs s u f) : ¬(f 21 < f 56) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r56 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 21 < f 60) ↔ ((s 1) ≤ (5:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r60 E) (l1 E) (n59 E))))
theorem g4 (E : Eqs s u f) : ¬(f 21 < f 63) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r63 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 21 < f 66) ↔ ((s 2) ≤ (5:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r66 E) (l2 E) (n59 E))))
theorem g6 (E : Eqs s u f) : ¬(f 21 < f 69) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r69 E) (l3 E)).trans (e0 (s 3)))))
theorem g7 (E : Eqs s u f) : ¬(f 21 < f 72) ↔ ((s 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r72 E) (l3 E) (n49 E))))
theorem g8 (E : Eqs s u f) : ¬(f 21 < f 76) ↔ ((1/10000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r76 E) (n75 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 21 < f 80) ↔ ((u 0) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r80 E) (l8 E) (n79 E))))
theorem g10 (E : Eqs s u f) : ¬(f 21 < f 84) ↔ ((1/20000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r84 E) (n83 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 21 < f 88) ↔ ((u 1) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r88 E) (l9 E) (n87 E))))
theorem g12 (E : Eqs s u f) : ¬(f 21 < f 92) ↔ ((500000000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r92 E) (n91 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 21 < f 96) ↔ ((u 2) ≤ (3000000000:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r96 E) (l10 E) (n95 E))))
theorem g14 (E : Eqs s u f) : ¬(f 21 < f 100) ↔ ((1/100000000000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r100 E) (n99 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 21 < f 104) ↔ ((u 3) ≤ (1/1000000:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r104 E) (l11 E) (n103 E))))
theorem g16 (E : Eqs s u f) : ¬(f 21 < f 107) ↔ ((1/100000000000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r107 E) (n99 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 21 < f 111) ↔ ((u 4) ≤ (1/100000:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r111 E) (l12 E) (n110 E))))
theorem g18 (E : Eqs s u f) : ¬(f 21 < f 114) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r114 E) (l13 E)).trans (e0 (u 5)))))
theorem g19 (E : Eqs s u f) : ¬(f 21 < f 118) ↔ ((u 5) ≤ (1/100000000:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r118 E) (l13 E) (n117 E))))
theorem g20 (E : Eqs s u f) : ¬(f 21 < f 121) ↔ ((1/100000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r121 E) (n110 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 21 < f 124) ↔ ((u 6) ≤ (1:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r124 E) (l14 E) (n49 E))))
theorem g22 (E : Eqs s u f) : ¬(f 21 < f 127) ↔ ((1/100000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r127 E) (n110 E) (l15 E))))
theorem g23 (E : Eqs s u f) : ¬(f 21 < f 131) ↔ ((u 7) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r131 E) (l15 E) (n130 E))))
theorem g24 (E : Eqs s u f) : ¬(f 21 < f 134) ↔ ((0:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r134 E) (l16 E)).trans (e0 (u 8)))))
theorem g25 (E : Eqs s u f) : ¬(f 21 < f 137) ↔ ((u 8) ≤ (5:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r137 E) (l16 E) (n59 E))))
theorem g26 (E : Eqs s u f) : ¬(f 21 < f 141) ↔ ((100000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r141 E) (n140 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 21 < f 145) ↔ ((u 9) ≤ (45000000:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r145 E) (l17 E) (n144 E))))
theorem g28 (E : Eqs s u f) : ¬(f 21 < f 148) ↔ ((0:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r148 E) (l18 E)).trans (e0 (u 10)))))
theorem g29 (E : Eqs s u f) : ¬(f 21 < f 151) ↔ ((u 10) ≤ (1:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r151 E) (l18 E) (n49 E))))
theorem g30 (E : Eqs s u f) : ¬(f 21 < f 220) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r220 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 21 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
noncomputable def p20 (s u : ℕ → ℝ) : ℝ := ((s 0) - (u 9))
theorem t20 (E : Eqs s u f) : f 20 = (p20 s u) := (sub_of (r20 E) (l0 E) (l17 E))
theorem t19 (E : Eqs s u f) : f 19 = (c4 s u) := (mul_of (r19 E) (l8 E) (l16 E))
theorem t22 (E : Eqs s u f) : f 22 = (c1 s u) := (ite_of (r22 E) ((gt_zero (n21 E) rfl).trans (lt_iff (t20 E))) (l11 E) (n21 E))
theorem e2 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t25 (E : Eqs s u f) : f 25 = (c2 s u) := ((mul_of (r25 E) (l12 E) (l18 E)).trans (e2 (u 4) (u 10)))
theorem e3 (x0 x1 x2 : ℝ) : (x0 + (x1 + x2)) = ((x1 + x2) + x0) := by field_identity
theorem t27 (E : Eqs s u f) : f 27 = (c3 s u) := ((add_of (r27 E) (l13 E) (add_of (r26 E) (t22 E) (t25 E))).trans (e3 (u 5) (c1 s u) (c2 s u)))
theorem e4 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t32 (E : Eqs s u f) : f 32 = (c0 s u) := ((mul_of (r32 E) (l9 E) (rcp_of (r31 E) (l10 E))).trans (e4 (u 1) (u 2)))
theorem e5 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((x0 * ((x1 + (x2 * x3)) - (x4 * x5))) * ((x6 + (x5 * (x0 * (1/2:ℝ))))⁻¹)) = ((x0 * ((x1 + (x3 * x2)) - (x5 * x4))) / (x6 + (((1/2:ℝ) * x0) * x5))) := by field_identity
theorem t38 (E : Eqs s u f) : f 38 = (c5 s u) := ((mul_of (r38 E) (mul_of (r30 E) (l15 E) (sub_of (r29 E) (add_of (r24 E) (t19 E) (mul_of (r23 E) (l17 E) (t22 E))) (mul_of (r28 E) (l0 E) (t27 E)))) (rcp_of (r37 E) (add_of (r36 E) (t32 E) (mul_of (r35 E) (t27 E) (mul_of (r34 E) (l15 E) (n33 E)))))).trans (e5 (u 7) (c4 s u) (u 9) (c1 s u) (s 0) (c3 s u) (c0 s u)))
theorem t39 (E : Eqs s u f) : f 39 = (c6 s u) := (add_of (r39 E) (l0 E) (t38 E))
theorem e6 (x0 x1 x2 : ℝ) : (-((x0 - x1) * (x2 - x1))) = ((0:ℝ) - ((x0 - x1) * (x2 - x1))) := by field_identity
theorem g32 (E : Eqs s u f) : ¬(f 21 < f 156) ↔ ((0:ℝ) ≤ (((s 0) - (u 9)) * ((c6 s u) - (u 9)))) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r156 E) (mul_of (r155 E) (t20 E) (sub_of (r154 E) (t39 E) (l17 E)))).trans (e6 (s 0) (u 9) (c6 s u)))))
theorem t41 (E : Eqs s u f) : f 41 = (c7 s u) := (add_of (r41 E) (l0 E) (mul_of (r40 E) (n33 E) (t38 E)))
theorem t43 (E : Eqs s u f) : f 43 = (c8 s u) := (mul_of (r43 E) (t22 E) (sub_of (r42 E) (t41 E) (l17 E)))
theorem g33 (E : Eqs s u f) : ¬(f 21 < f 157) ↔ ((0:ℝ) ≤ (c8 s u)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r157 E) (t43 E)).trans (e0 (c8 s u)))))
theorem e7 (x0 x1 x2 : ℝ) : ((x0 * x1) - (x2 * (4:ℝ))) = ((x0 * x1) - ((4:ℝ) * x2)) := by field_identity
theorem g34 (E : Eqs s u f) : ¬(f 21 < f 165) ↔ (((u 7) * (c3 s u)) ≤ ((4:ℝ) * (c0 s u))) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((sub_of (r165 E) (mul_of (r162 E) (l15 E) (t27 E)) (mul_of (r164 E) (t32 E) (n163 E))).trans (e7 (u 7) (c3 s u) (c0 s u)))))
theorem e8 (x0 x1 : ℝ) : ((-x0) - x1) = (((0:ℝ) - x0) - x1) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 21 < f 169) ↔ (((0:ℝ) - (s 0)) ≤ (c5 s u)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((sub_of (r169 E) (t50 E) (t38 E)).trans (e8 (s 0) (c5 s u)))))
theorem g36 (E : Eqs s u f) : ¬(f 21 < f 171) ↔ ((c5 s u) ≤ ((50000000:ℝ) - (s 0))) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r171 E) (t38 E) (sub_of (r170 E) (n53 E) (l0 E)))))
theorem t44 (E : Eqs s u f) : f 44 = (c11 s u) := (mul_of (r44 E) (l15 E) (t43 E))
theorem g37 (E : Eqs s u f) : ¬(f 21 < f 177) ↔ ((c11 s u) ≤ ((5:ℝ) - (s 1))) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r177 E) (t44 E) (sub_of (r176 E) (n59 E) (l1 E)))))
theorem t45 (E : Eqs s u f) : f 45 = (c9 s u) := (mul_of (r45 E) (t25 E) (t41 E))
theorem t46 (E : Eqs s u f) : f 46 = (c10 s u) := (mul_of (r46 E) (l13 E) (t41 E))
theorem t48 (E : Eqs s u f) : f 48 = (c12 s u) := (mul_of (r48 E) (l15 E) (add_of (r47 E) (t45 E) (t46 E)))
theorem g38 (E : Eqs s u f) : ¬(f 21 < f 182) ↔ ((c12 s u) ≤ ((5:ℝ) - (s 2))) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r182 E) (t48 E) (sub_of (r181 E) (n59 E) (l2 E)))))
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (50000000:ℝ) := abs_le_of (r186 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (5:ℝ) := abs_le_of (r187 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (50000005:ℝ) := add_bound (r188 E) (m186 E h) (m187 E h) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (5:ℝ) := abs_le_of (r189 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (50000010:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (1:ℝ) := abs_le_of (r191 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (50000011:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (0:ℝ) := abs_le_of (r193 E) (l7 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (50000011:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (1/50:ℝ) := abs_le_of (r195 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (2500000551/50:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (1/100:ℝ) := abs_le_of (r197 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (5000001103/100:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem m199 (E : Eqs s u f) (h : Valid s u) : f 199 ≤ (3000000000:ℝ) := abs_le_of (r199 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m200 (E : Eqs s u f) (h : Valid s u) : f 200 ≤ (305000001103/100:ℝ) := add_bound (r200 E) (m198 E h) (m199 E h) (by norm_num)
theorem m201 (E : Eqs s u f) (h : Valid s u) : f 201 ≤ (1/1000000:ℝ) := abs_le_of (r201 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m202 (E : Eqs s u f) (h : Valid s u) : f 202 ≤ (3050000011030001/1000000:ℝ) := add_bound (r202 E) (m200 E h) (m201 E h) (by norm_num)
theorem m203 (E : Eqs s u f) (h : Valid s u) : f 203 ≤ (1/100000:ℝ) := abs_le_of (r203 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m204 (E : Eqs s u f) (h : Valid s u) : f 204 ≤ (3050000011030011/1000000:ℝ) := add_bound (r204 E) (m202 E h) (m203 E h) (by norm_num)
theorem m205 (E : Eqs s u f) (h : Valid s u) : f 205 ≤ (1/100000000:ℝ) := abs_le_of (r205 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m206 (E : Eqs s u f) (h : Valid s u) : f 206 ≤ (305000001103001101/100000000:ℝ) := add_bound (r206 E) (m204 E h) (m205 E h) (by norm_num)
theorem m207 (E : Eqs s u f) (h : Valid s u) : f 207 ≤ (1:ℝ) := abs_le_of (r207 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m208 (E : Eqs s u f) (h : Valid s u) : f 208 ≤ (305000001203001101/100000000:ℝ) := add_bound (r208 E) (m206 E h) (m207 E h) (by norm_num)
theorem m209 (E : Eqs s u f) (h : Valid s u) : f 209 ≤ (1/20:ℝ) := abs_le_of (r209 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m210 (E : Eqs s u f) (h : Valid s u) : f 210 ≤ (305000001208001101/100000000:ℝ) := add_bound (r210 E) (m208 E h) (m209 E h) (by norm_num)
theorem m211 (E : Eqs s u f) (h : Valid s u) : f 211 ≤ (5:ℝ) := abs_le_of (r211 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m212 (E : Eqs s u f) (h : Valid s u) : f 212 ≤ (305000001708001101/100000000:ℝ) := add_bound (r212 E) (m210 E h) (m211 E h) (by norm_num)
theorem m213 (E : Eqs s u f) (h : Valid s u) : f 213 ≤ (45000000:ℝ) := abs_le_of (r213 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m214 (E : Eqs s u f) (h : Valid s u) : f 214 ≤ (309500001708001101/100000000:ℝ) := add_bound (r214 E) (m212 E h) (m213 E h) (by norm_num)
theorem m215 (E : Eqs s u f) (h : Valid s u) : f 215 ≤ (1:ℝ) := abs_le_of (r215 E) (l18 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m216 (E : Eqs s u f) (h : Valid s u) : f 216 ≤ (309500001808001101/100000000:ℝ) := add_bound (r216 E) (m214 E h) (m215 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P223 f) : Valid s u := by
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
  have q46 := q43.1
  have q47 := q43.2
  have q48 := q41.1
  have q49 := q41.2
  have q50 := q39.1
  have q51 := q39.2
  have q52 := q37.1
  have q53 := q37.2
  have q54 := q35.1
  have q55 := q35.2
  have q56 := q33.1
  have q57 := q33.2
  have q58 := q31.1
  have q59 := q31.2
  have q60 := q29.1
  have q61 := q29.2
  have q62 := q27.1
  have q63 := q27.2
  have q64 := q25.1
  have q65 := q25.2
  have q66 := q23.1
  have q67 := q23.2
  have q68 := q21.1
  have q69 := q21.2
  have q70 := q19.1
  have q71 := q19.2
  have q72 := q17.1
  have q73 := q17.2
  have q74 := q15.1
  have q75 := q15.2
  have q76 := q11.1
  have q77 := q11.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q45) (And.intro ((g1 E).1 q44) (And.intro ((g2 E).1 q47) (And.intro ((g3 E).1 q46) (And.intro ((g4 E).1 q49) (And.intro ((g5 E).1 q48) (And.intro ((g6 E).1 q51) ((g7 E).1 q50)))))))) (And.intro (And.intro ((g8 E).1 q53) (And.intro ((g9 E).1 q52) (And.intro ((g10 E).1 q55) (And.intro ((g11 E).1 q54) (And.intro ((g12 E).1 q57) (And.intro ((g13 E).1 q56) (And.intro ((g14 E).1 q59) ((g15 E).1 q58)))))))) (And.intro (And.intro ((g16 E).1 q61) (And.intro ((g17 E).1 q60) (And.intro ((g18 E).1 q63) (And.intro ((g19 E).1 q62) (And.intro ((g20 E).1 q65) (And.intro ((g21 E).1 q64) (And.intro ((g22 E).1 q67) ((g23 E).1 q66)))))))) (And.intro ((g24 E).1 q69) (And.intro ((g25 E).1 q68) (And.intro ((g26 E).1 q71) (And.intro ((g27 E).1 q70) (And.intro ((g28 E).1 q73) ((g29 E).1 q72))))))))) (And.intro (And.intro ((g30 E).1 q4) (And.intro ((g31 E).1 q2) (And.intro ((g32 E).1 q74) (And.intro ((g33 E).1 q75) (And.intro ((g34 E).1 q13) (And.intro ((g35 E).1 q76) (And.intro ((g36 E).1 q77) ((g37 E).1 q9)))))))) ((g38 E).1 q7)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P223 f := by
  have v55 : P55 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v61 : P61 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v62 : P62 f := And.intro v55 v61
  have v67 : P67 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v68 : P68 f := And.intro v62 v67
  have v73 : P73 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v74 : P74 f := And.intro v68 v73
  have v81 : P81 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v82 : P82 f := And.intro v74 v81
  have v89 : P89 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v90 : P90 f := And.intro v82 v89
  have v97 : P97 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v98 : P98 f := And.intro v90 v97
  have v105 : P105 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v106 : P106 f := And.intro v98 v105
  have v112 : P112 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v113 : P113 f := And.intro v106 v112
  have v119 : P119 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v120 : P120 f := And.intro v113 v119
  have v125 : P125 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v126 : P126 f := And.intro v120 v125
  have v132 : P132 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v133 : P133 f := And.intro v126 v132
  have v138 : P138 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v139 : P139 f := And.intro v133 v138
  have v146 : P146 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v147 : P147 f := And.intro v139 v146
  have v152 : P152 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v153 : P153 f := And.intro v147 v152
  have v160 : P160 f := And.intro ((g32 E).2 h.2.1.2.2.1) ((g33 E).2 h.2.1.2.2.2.1)
  have v161 : P161 f := And.intro v153 v160
  have v168 : P168 f := And.intro v161 ((g34 E).2 h.2.1.2.2.2.2.1)
  have v174 : P174 f := And.intro ((g35 E).2 h.2.1.2.2.2.2.2.1) ((g36 E).2 h.2.1.2.2.2.2.2.2.1)
  have v175 : P175 f := And.intro v168 v174
  have v180 : P180 f := And.intro v175 ((g37 E).2 h.2.1.2.2.2.2.2.2.2)
  have v185 : P185 f := And.intro v180 ((g38 E).2 h.2.2)
  have v221 : P221 f := And.intro ((g30 E).2 h.2.1.1) ((gt_zero (n21 E) rfl).2 (fits (r218 E) (n217 E) (m216 E h) (by norm_num)))
  have v222 : P222 f := And.intro ((g31 E).2 h.2.1.2.1) v221
  have v223 : P223 f := And.intro v222 v185
  exact v223
theorem valid (E : Eqs s u f) : f 21 < f 223 ↔ Valid s u :=
  ((gt_zero (n21 E) rfl).trans (says_pos (b223 E))).trans ⟨back E, forth E⟩
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 224 = (c16 s u) := (pick_yes (r224 E) (valid E) h).trans (t39 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 224 = (s 0) := (pick_no (r224 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t225 (E : Eqs s u f) : f 225 = (c13 s u) := (add_of (r225 E) (l1 E) (t44 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 226 = (c17 s u) := (pick_yes (r226 E) (valid E) h).trans (t225 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 226 = (s 1) := (pick_no (r226 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t227 (E : Eqs s u f) : f 227 = (c14 s u) := (add_of (r227 E) (l2 E) (t48 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 228 = (c18 s u) := (pick_yes (r228 E) (valid E) h).trans (t227 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 228 = (s 2) := (pick_no (r228 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t230 (E : Eqs s u f) : f 230 = (c22 s u) := (unless_of (r230 E) ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r229 E) (l14 E) (t225 E)))) (l3 E) (n49 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 231 = (c22 s u) := (pick_yes (r231 E) (valid E) h).trans (t230 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 231 = (s 3) := (pick_no (r231 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 232 = (c19 s u) := (pick_yes (r232 E) (valid E) h).trans (t43 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 232 = (s 4) := (pick_no (r232 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 233 = (c20 s u) := (pick_yes (r233 E) (valid E) h).trans (t45 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 233 = (s 5) := (pick_no (r233 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t234 (E : Eqs s u f) : f 234 = (c15 s u) := ((mul_of (r234 E) (t19 E) (t41 E)).trans (e2 (c4 s u) (c7 s u)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 235 = (c21 s u) := (pick_yes (r235 E) (valid E) h).trans (t234 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 235 = (s 6) := (pick_no (r235 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 236 = (0:ℝ) := (pick_yes (r236 E) (valid E) h).trans (n21 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 236 = (1:ℝ) := (pick_no (r236 E) (valid E) h).trans (n49 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 112857369742692632532535596769612710442444368851799366740317905119685902336 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 30464739733880222967973727048332182661209973197470846904772979487932416 k = true → prog.defR s u k := closed_sound (C := 30464739733880222967973727048332182661209973197470846904772979487932416) (K := []) (N := [10, 36]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) h.1.2.1.2.2.2.2.1))) (And.intro (ne_of (add_of (r36 (eqs s u)) (t32 (eqs s u)) (mul_of (r35 (eqs s u)) (t27 (eqs s u)) (mul_of (r34 (eqs s u)) (l15 (eqs s u)) (n33 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) h.1.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) h.1.2.1.2.2.2.2.1))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (add_nonneg (add_nonneg (show (0:ℝ) ≤ (c1 s u) from (sel_le (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) h.1.2.1.2.2.2.2.2.2.1)) (le_refl (0:ℝ)))) (show (0:ℝ) ≤ (c2 s u) from (mul_nonneg (le_trans (le_refl (0:ℝ)) h.1.2.2.2.2.2.2.2.1) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) h.1.2.2.1.1))))) (le_trans (le_refl (0:ℝ)) h.1.2.2.1.2.2.1))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial)) trivial
theorem d161 (s u : ℕ → ℝ) : prog.defR s u 161 := (defR_ite (k := 142) (c := .gt) (a := 153) (b := 21) (x := 160) (y := 21) wf (by decide +kernel) (by decide +kernel) (dU s u 153 (by decide +kernel) (by decide +kernel)) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 2900167311578510478310437089921374697671880081408) (K := []) (N := [10, 36]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r36 (eqs s u)) (t32 (eqs s u)) (mul_of (r35 (eqs s u)) (t27 (eqs s u)) (mul_of (r34 (eqs s u)) (l15 (eqs s u)) (n33 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (add_nonneg (add_nonneg (show (0:ℝ) ≤ (c1 s u) from (sel_le (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (le_refl (0:ℝ)))) (show (0:ℝ) ≤ (c2 s u) from (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))))) (le_trans (le_refl (0:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial)) trivial 160 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 21 (by decide +kernel) (by decide +kernel))))
theorem d168 (s u : ℕ → ℝ) : prog.defR s u 168 := (defR_ite (k := 149) (c := .gt) (a := 161) (b := 21) (x := 167) (y := 21) wf (by decide +kernel) (by decide +kernel) (d161 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 368298412607387535387328577844503321516251638923264) (K := []) (N := [10]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b161 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) trivial) trivial 167 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 21 (by decide +kernel) (by decide +kernel))))
theorem d175 (s u : ℕ → ℝ) : prog.defR s u 175 := (defR_ite (k := 156) (c := .gt) (a := 168) (b := 21) (x := 174) (y := 21) wf (by decide +kernel) (by decide +kernel) (d168 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 47142196813745604529578057964096425092718358976528384) (K := []) (N := [10, 36]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r36 (eqs s u)) (t32 (eqs s u)) (mul_of (r35 (eqs s u)) (t27 (eqs s u)) (mul_of (r34 (eqs s u)) (l15 (eqs s u)) (n33 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (add_nonneg (add_nonneg (show (0:ℝ) ≤ (c1 s u) from (sel_le (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))) (le_refl (0:ℝ)))) (show (0:ℝ) ≤ (c2 s u) from (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))))) (le_trans (le_refl (0:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b168 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial)) trivial 174 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 21 (by decide +kernel) (by decide +kernel))))
theorem d180 (s u : ℕ → ℝ) : prog.defR s u 180 := (defR_ite (k := 161) (c := .gt) (a := 175) (b := 21) (x := 179) (y := 21) wf (by decide +kernel) (by decide +kernel) (d175 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1436714569561770804710950337953414860219626263919722496) (K := []) (N := [10, 36]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r36 (eqs s u)) (t32 (eqs s u)) (mul_of (r35 (eqs s u)) (t27 (eqs s u)) (mul_of (r34 (eqs s u)) (l15 (eqs s u)) (n33 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (add_nonneg (add_nonneg (show (0:ℝ) ≤ (c1 s u) from (sel_le (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2))) (le_refl (0:ℝ)))) (show (0:ℝ) ≤ (c2 s u) from (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))))) (le_trans (le_refl (0:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b175 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial)) trivial 179 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 21 (by decide +kernel) (by decide +kernel))))
theorem d185 (s u : ℕ → ℝ) : prog.defR s u 185 := (defR_ite (k := 166) (c := .gt) (a := 180) (b := 21) (x := 184) (y := 21) wf (by decide +kernel) (by decide +kernel) (d180 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 45974866225976665750750410814509275509139728981636415488) (K := []) (N := [10, 36]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l10 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (add_of (r36 (eqs s u)) (t32 (eqs s u)) (mul_of (r35 (eqs s u)) (t27 (eqs s u)) (mul_of (r34 (eqs s u)) (l15 (eqs s u)) (n33 (eqs s u))))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20000:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500000000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.1.2.2)))) (mul_nonneg (show (0:ℝ) ≤ (c3 s u) from (add_nonneg (add_nonneg (show (0:ℝ) ≤ (c1 s u) from (sel_le (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g14 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2))) (le_refl (0:ℝ)))) (show (0:ℝ) ≤ (c2 s u) from (mul_nonneg (le_trans (le_refl (0:ℝ)) ((g28 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.2.2)) (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000000:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)))))) (le_trans (le_refl (0:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g22 (eqs s u)).1 (((gt_zero (n21 (eqs s u)) rfl).trans (says_pos (b180 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1/2:ℝ)))))))) trivial)) trivial 184 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 21 (by decide +kernel) (by decide +kernel))))
theorem d223 (s u : ℕ → ℝ) : prog.defR s u 223 := (defR_ite (k := 204) (c := .gt) (a := 222) (b := 21) (x := 185) (y := 21) wf (by decide +kernel) (by decide +kernel) (dU s u 222 (by decide +kernel) (by decide +kernel)) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t0 => (d185 s u)) (fun t0 => (dU s u 21 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 39 := dV h 39 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 205) (c := .gt) (a := 223) (b := 21) (x := 39) (y := 0) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 225 := dV h 225 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 207) (c := .gt) (a := 223) (b := 21) (x := 225) (y := 1) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 227 := dV h 227 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 209) (c := .gt) (a := 223) (b := 21) (x := 227) (y := 2) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 230 := dV h 230 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 212) (c := .gt) (a := 223) (b := 21) (x := 230) (y := 3) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 43 := dV h 43 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 213) (c := .gt) (a := 223) (b := 21) (x := 43) (y := 4) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 45 := dV h 45 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 214) (c := .gt) (a := 223) (b := 21) (x := 45) (y := 5) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 234 := dV h 234 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 216) (c := .gt) (a := 223) (b := 21) (x := 234) (y := 6) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 21 := dV h 21 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 217) (c := .gt) (a := 223) (b := 21) (x := 21) (y := 49) wf (by decide +kernel) (by decide +kernel) (d223 s u) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 49 (by decide +kernel) (by decide +kernel)))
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
