import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract tank_slosh, SHA-256 0b63233266fd26fcb681f1839575ddbcba21514b9cf76167aeb3d71aee5ecc01. `s j` are the states, `u k` the inputs:
(s 0) x_s
(s 1) v_s
(s 2) splash_risk
(s 3) F_wall
(s 4) eta_wall
(s 5) invalid
(u 0) rho_f
(u 1) R_t
(u 2) h_f
(u 3) h_free
(u 4) zeta_s
(u 5) dt
(u 6) a_tank
-/

/-- th_1 -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1)))
/-- m_tot -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((((3141592653589793/1000000000000000:ℝ) * (u 0)) * ((u 1) ^ 2)) * (u 2))
/-- m_1 -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((c1 s u) * (((2:ℝ) * (u 1)) / (((1841183781340659/1000000000000000:ℝ) * (u 2)) * (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ))))) * (c0 s u))
/-- m_0 -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((c1 s u) - (c2 s u))
/-- w_1 -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (Real.sqrt ((((196133/20000:ℝ) * (1841183781340659/1000000000000000:ℝ)) / (u 1)) * (c0 s u)))
/-- k_1 -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((c2 s u) * ((c4 s u) ^ 2))
/-- c_1 -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((2:ℝ) * (u 4)) * (c2 s u)) * (c4 s u))
/-- v_new -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 5) * (((((-(c5 s u)) * (s 0)) - ((c6 s u) * (s 1))) - ((c2 s u) * (u 6))) / (c2 s u))))
/-- x_new -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (c7 s u)))
/-- eta_cur -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((((2:ℝ) * (1841183781340659/1000000000000000:ℝ)) / (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ))) * (c0 s u)) * (abs (s 0)))
/-- eta_new -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((((2:ℝ) * (1841183781340659/1000000000000000:ℝ)) / (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ))) * (c0 s u)) * (abs (c8 s u)))
/-- next.v_s -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c7 s u)
/-- next.x_s -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (c8 s u)
/-- next.F_wall -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((((-(c3 s u)) * (u 6)) + ((c5 s u) * (c12 s u))) + ((c6 s u) * (c11 s u)))
/-- next.eta_wall -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (c10 s u)
/-- next.splash_risk -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (sel ((u 3) ≤ (c14 s u)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1:ℝ)) ∧ ((-10:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (10:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((500:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2000:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (2:ℝ)) ∧ ((1/20:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (3:ℝ)) ∧ ((1/100:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1:ℝ)) ∧ ((0:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/2:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/100000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/20:ℝ)) ∧ ((-15:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (15:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (0:ℝ)) ∧ (((((2:ℝ) * (c6 s u)) * (u 5)) + (((4:ℝ) * (c5 s u)) * ((u 5) ^ 2))) ≤ (c2 s u)) ∧ (((4:ℝ) * (c9 s u)) ≤ (min (u 1) (u 2))) ∧ (((4:ℝ) * (c10 s u)) ≤ (min (u 1) (u 2))) ∧ ((abs (c8 s u)) ≤ (1:ℝ)) ∧ ((abs (c7 s u)) ≤ (10:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c12 s u), (c11 s u), (c15 s u), (c13 s u), (c14 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨6, 7, [
    .lit 0x400921fb54442d18 (3141592653589793) 1000000000000000,
    .bin .mul 6 13,
    .bin .mul 7 7,
    .bin .mul 14 15,
    .bin .mul 8 16,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 7 18,
    .lit 0x3ffd757d1fec8a39 (1841183781340659) 1000000000000000,
    .bin .mul 8 20,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40031ea226bf6dc1 (2389957716671887612419406554281) 1000000000000000000000000000000,
    .bin .mul 21 23,
    .una .rcp 24,
    .bin .mul 19 25,
    .bin .mul 17 26,
    .una .rcp 7,
    .bin .mul 21 28,
    .una .tanh 29,
    .bin .mul 27 30,
    .lit 0x40320e4bda70ec7f (361116898585687471647) 20000000000000000000,
    .bin .mul 28 32,
    .bin .mul 30 33,
    .una .sqrt 34,
    .bin .mul 35 35,
    .bin .mul 31 36,
    .una .neg 37,
    .bin .mul 0 38,
    .bin .mul 10 18,
    .bin .mul 31 40,
    .bin .mul 35 41,
    .bin .mul 1 42,
    .bin .sub 39 43,
    .bin .mul 12 31,
    .bin .sub 44 45,
    .una .rcp 31,
    .bin .mul 46 47,
    .bin .mul 11 48,
    .bin .add 1 49,
    .bin .mul 11 50,
    .bin .add 0 51,
    .lit 0x3ff8a6fb1d390087 (3682367562681318000000000000000) 2389957716671887612419406554281,
    .bin .mul 30 53,
    .una .abs 52,
    .bin .mul 54 55,
    .lit 0xbff0000000000000 (-1) 1,
    .bin .sub 57 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 58 59 22 59,
    .bin .sub 22 60,
    .bin .sub 0 22,
    .ite .gt 62 59 59 61,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc024000000000000 (-10) 1,
    .bin .sub 65 1,
    .ite .gt 66 59 22 59,
    .bin .sub 22 67,
    .bin .sub 1 64,
    .ite .gt 69 59 59 68,
    .ite .gt 63 59 70 59,
    .una .neg 2,
    .ite .gt 72 59 22 59,
    .bin .sub 22 73,
    .bin .sub 2 22,
    .ite .gt 75 59 59 74,
    .ite .gt 71 59 76 59,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 78 6,
    .ite .gt 79 59 22 59,
    .bin .sub 22 80,
    .lit 0x409f400000000000 (2000) 1,
    .bin .sub 6 82,
    .ite .gt 83 59 59 81,
    .ite .gt 77 59 84 59,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 86 7,
    .ite .gt 87 59 22 59,
    .bin .sub 22 88,
    .bin .sub 7 18,
    .ite .gt 90 59 59 89,
    .ite .gt 85 59 91 59,
    .bin .sub 86 8,
    .ite .gt 93 59 22 59,
    .bin .sub 22 94,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 8 96,
    .ite .gt 97 59 59 95,
    .ite .gt 92 59 98 59,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 100 9,
    .ite .gt 101 59 22 59,
    .bin .sub 22 102,
    .bin .sub 9 22,
    .ite .gt 104 59 59 103,
    .ite .gt 99 59 105 59,
    .una .neg 10,
    .ite .gt 107 59 22 59,
    .bin .sub 22 108,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 10 110,
    .ite .gt 111 59 59 109,
    .ite .gt 106 59 112 59,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 114 11,
    .ite .gt 115 59 22 59,
    .bin .sub 22 116,
    .bin .sub 11 86,
    .ite .gt 118 59 59 117,
    .ite .gt 113 59 119 59,
    .lit 0x402e000000000000 (15) 1,
    .lit 0xc02e000000000000 (-15) 1,
    .bin .sub 122 12,
    .ite .gt 123 59 22 59,
    .bin .sub 22 124,
    .bin .sub 12 121,
    .ite .gt 126 59 59 125,
    .ite .gt 120 59 127 59,
    .bin .mul 18 42,
    .bin .mul 11 129,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 37 131,
    .bin .mul 11 11,
    .bin .mul 132 133,
    .bin .add 130 134,
    .bin .sub 135 31,
    .ite .gt 136 59 22 59,
    .bin .sub 22 137,
    .ite .gt 128 59 138 59,
    .una .abs 0,
    .bin .mul 54 140,
    .bin .mul 131 141,
    .bin .sub 7 8,
    .ite .gt 143 59 8 7,
    .bin .sub 142 144,
    .ite .gt 145 59 22 59,
    .bin .sub 22 146,
    .ite .gt 139 59 147 59,
    .bin .mul 56 131,
    .bin .sub 149 144,
    .ite .gt 150 59 22 59,
    .bin .sub 22 151,
    .ite .gt 148 59 152 59,
    .bin .sub 55 22,
    .ite .gt 154 59 22 59,
    .bin .sub 22 155,
    .ite .gt 153 59 156 59,
    .una .abs 50,
    .bin .sub 158 64,
    .ite .gt 159 59 22 59,
    .bin .sub 22 160,
    .ite .gt 157 59 161 59,
    .una .abs 1,
    .bin .add 140 163,
    .una .abs 2,
    .bin .add 164 165,
    .una .abs 5,
    .bin .add 166 167,
    .una .abs 6,
    .bin .add 168 169,
    .una .abs 7,
    .bin .add 170 171,
    .una .abs 8,
    .bin .add 172 173,
    .una .abs 9,
    .bin .add 174 175,
    .una .abs 10,
    .bin .add 176 177,
    .una .abs 11,
    .bin .add 178 179,
    .una .abs 12,
    .bin .add 180 181,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 183 182,
    .ite .gt 184 59 22 59,
    .una .neg 5,
    .ite .gt 186 59 59 185,
    .ite .gt 5 59 59 187,
    .ite .gt 188 59 162 59,
    .ite .gt 189 59 52 0,
    .ite .gt 189 59 50 1,
    .bin .sub 9 56,
    .ite .gt 192 59 2 22,
    .ite .gt 189 59 193 2,
    .bin .sub 17 31,
    .una .neg 195,
    .bin .mul 12 196,
    .bin .mul 37 52,
    .bin .add 197 198,
    .bin .mul 42 50,
    .bin .add 199 200,
    .ite .gt 189 59 201 3,
    .ite .gt 189 59 56 4,
    .ite .gt 189 59 59 22,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712],
  [190, 191, 194, 202, 203, 204], [⟨.ge, 0, 57⟩, ⟨.le, 0, 22⟩, ⟨.ge, 1, 65⟩, ⟨.le, 1, 64⟩, ⟨.ge, 2, 59⟩, ⟨.le, 2, 22⟩, ⟨.ge, 5, 59⟩, ⟨.le, 5, 59⟩, ⟨.ge, 6, 78⟩, ⟨.le, 6, 82⟩, ⟨.ge, 7, 205⟩, ⟨.le, 7, 18⟩, ⟨.ge, 8, 205⟩, ⟨.le, 8, 96⟩, ⟨.ge, 9, 206⟩, ⟨.le, 9, 22⟩, ⟨.ge, 10, 59⟩, ⟨.le, 10, 110⟩, ⟨.ge, 11, 207⟩, ⟨.le, 11, 205⟩, ⟨.ge, 12, 122⟩, ⟨.le, 12, 121⟩]⟩

def B0 : List Node := [.lit 0x400921fb54442d18 (3141592653589793) 1000000000000000, .bin .mul 6 13, .bin .mul 7 7, .bin .mul 14 15, .bin .mul 8 16, .lit 0x4000000000000000 (2) 1, .bin .mul 7 18, .lit 0x3ffd757d1fec8a39 (1841183781340659) 1000000000000000, .bin .mul 8 20, .lit 0x3ff0000000000000 (1) 1, .lit 0x40031ea226bf6dc1 (2389957716671887612419406554281) 1000000000000000000000000000000, .bin .mul 21 23, .una .rcp 24, .bin .mul 19 25, .bin .mul 17 26, .una .rcp 7, .bin .mul 21 28, .una .tanh 29, .bin .mul 27 30, .lit 0x40320e4bda70ec7f (361116898585687471647) 20000000000000000000, .bin .mul 28 32, .bin .mul 30 33, .una .sqrt 34, .bin .mul 35 35, .bin .mul 31 36]
def B1 : List Node := [.una .neg 37, .bin .mul 0 38, .bin .mul 10 18, .bin .mul 31 40, .bin .mul 35 41, .bin .mul 1 42, .bin .sub 39 43, .bin .mul 12 31, .bin .sub 44 45, .una .rcp 31, .bin .mul 46 47, .bin .mul 11 48, .bin .add 1 49, .bin .mul 11 50, .bin .add 0 51, .lit 0x3ff8a6fb1d390087 (3682367562681318000000000000000) 2389957716671887612419406554281, .bin .mul 30 53, .una .abs 52, .bin .mul 54 55, .lit 0xbff0000000000000 (-1) 1, .bin .sub 57 0, .lit 0x0000000000000000 (0) 1, .ite .gt 58 59 22 59, .bin .sub 22 60, .bin .sub 0 22]
def B2 : List Node := [.ite .gt 62 59 59 61, .lit 0x4024000000000000 (10) 1, .lit 0xc024000000000000 (-10) 1, .bin .sub 65 1, .ite .gt 66 59 22 59, .bin .sub 22 67, .bin .sub 1 64, .ite .gt 69 59 59 68, .ite .gt 63 59 70 59, .una .neg 2, .ite .gt 72 59 22 59, .bin .sub 22 73, .bin .sub 2 22, .ite .gt 75 59 59 74, .ite .gt 71 59 76 59, .lit 0x407f400000000000 (500) 1, .bin .sub 78 6, .ite .gt 79 59 22 59, .bin .sub 22 80, .lit 0x409f400000000000 (2000) 1, .bin .sub 6 82, .ite .gt 83 59 59 81, .ite .gt 77 59 84 59, .lit 0x3fa999999999999a (1) 20, .bin .sub 86 7]
def B3 : List Node := [.ite .gt 87 59 22 59, .bin .sub 22 88, .bin .sub 7 18, .ite .gt 90 59 59 89, .ite .gt 85 59 91 59, .bin .sub 86 8, .ite .gt 93 59 22 59, .bin .sub 22 94, .lit 0x4008000000000000 (3) 1, .bin .sub 8 96, .ite .gt 97 59 59 95, .ite .gt 92 59 98 59, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 100 9, .ite .gt 101 59 22 59, .bin .sub 22 102, .bin .sub 9 22, .ite .gt 104 59 59 103, .ite .gt 99 59 105 59, .una .neg 10, .ite .gt 107 59 22 59, .bin .sub 22 108, .lit 0x3fe0000000000000 (1) 2, .bin .sub 10 110, .ite .gt 111 59 59 109]
def B4 : List Node := [.ite .gt 106 59 112 59, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 114 11, .ite .gt 115 59 22 59, .bin .sub 22 116, .bin .sub 11 86, .ite .gt 118 59 59 117, .ite .gt 113 59 119 59, .lit 0x402e000000000000 (15) 1, .lit 0xc02e000000000000 (-15) 1, .bin .sub 122 12, .ite .gt 123 59 22 59, .bin .sub 22 124, .bin .sub 12 121, .ite .gt 126 59 59 125, .ite .gt 120 59 127 59, .bin .mul 18 42, .bin .mul 11 129, .lit 0x4010000000000000 (4) 1, .bin .mul 37 131, .bin .mul 11 11, .bin .mul 132 133, .bin .add 130 134, .bin .sub 135 31, .ite .gt 136 59 22 59]
def B5 : List Node := [.bin .sub 22 137, .ite .gt 128 59 138 59, .una .abs 0, .bin .mul 54 140, .bin .mul 131 141, .bin .sub 7 8, .ite .gt 143 59 8 7, .bin .sub 142 144, .ite .gt 145 59 22 59, .bin .sub 22 146, .ite .gt 139 59 147 59, .bin .mul 56 131, .bin .sub 149 144, .ite .gt 150 59 22 59, .bin .sub 22 151, .ite .gt 148 59 152 59, .bin .sub 55 22, .ite .gt 154 59 22 59, .bin .sub 22 155, .ite .gt 153 59 156 59, .una .abs 50, .bin .sub 158 64, .ite .gt 159 59 22 59, .bin .sub 22 160, .ite .gt 157 59 161 59]
def B6 : List Node := [.una .abs 1, .bin .add 140 163, .una .abs 2, .bin .add 164 165, .una .abs 5, .bin .add 166 167, .una .abs 6, .bin .add 168 169, .una .abs 7, .bin .add 170 171, .una .abs 8, .bin .add 172 173, .una .abs 9, .bin .add 174 175, .una .abs 10, .bin .add 176 177, .una .abs 11, .bin .add 178 179, .una .abs 12, .bin .add 180 181, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 183 182, .ite .gt 184 59 22 59, .una .neg 5, .ite .gt 186 59 59 185]
def B7 : List Node := [.ite .gt 5 59 59 187, .ite .gt 188 59 162 59, .ite .gt 189 59 52 0, .ite .gt 189 59 50 1, .bin .sub 9 56, .ite .gt 192 59 2 22, .ite .gt 189 59 193 2, .bin .sub 17 31, .una .neg 195, .bin .mul 12 196, .bin .mul 37 52, .bin .add 197 198, .bin .mul 42 50, .bin .add 199 200, .ite .gt 189 59 201 3, .ite .gt 189 59 56 4, .ite .gt 189 59 59 22, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712]
def T7 : List Node := B7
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
  state : ∀ k < 6, f k = s k
  input : ∀ k < 7, f (6 + k) = u k
  rows : Rows f T0 13
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 13 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 13 ∧ Rows f T1 38 := rows_append B0 T1 13 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 38 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 38 ∧ Rows f T2 63 := rows_append B1 T2 38 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 63 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 63 ∧ Rows f T3 88 := rows_append B2 T3 63 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 88 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 88 ∧ Rows f T4 113 := rows_append B3 T4 88 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 113 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 113 ∧ Rows f T5 138 := rows_append B4 T5 113 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 138 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 138 ∧ Rows f T6 163 := rows_append B5 T6 138 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 163 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 163 ∧ Rows f T7 188 := rows_append B6 T7 163 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 188 := (k6 E).2
theorem S0 (E : Eqs s u f) : f 13 = (((3141592653589793) : ℤ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) ∧ f 14 = f 6 * f 13 ∧ f 15 = f 7 * f 7 ∧ f 16 = f 14 * f 15 ∧ f 17 = f 8 * f 16 ∧ f 18 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 19 = f 7 * f 18 ∧ f 20 = (((1841183781340659) : ℤ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) ∧ f 21 = f 8 * f 20 ∧ f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = (((2389957716671887612419406554281) : ℤ) : ℝ) / ((1000000000000000000000000000000 : ℕ) : ℝ) ∧ f 24 = f 21 * f 23 ∧ f 25 = (f 24)⁻¹ ∧ f 26 = f 19 * f 25 ∧ f 27 = f 17 * f 26 ∧ f 28 = (f 7)⁻¹ ∧ f 29 = f 21 * f 28 ∧ f 30 = Real.tanh (f 29) ∧ f 31 = f 27 * f 30 ∧ f 32 = (((361116898585687471647) : ℤ) : ℝ) / ((20000000000000000000 : ℕ) : ℝ) ∧ f 33 = f 28 * f 32 ∧ f 34 = f 30 * f 33 ∧ f 35 = √(f 34) ∧ f 36 = f 35 * f 35 ∧ f 37 = f 31 * f 36 ∧ True := (k0 E).1
theorem r13 (E : Eqs s u f) : f 13 = (((3141592653589793) : ℤ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) := (S0 E).1
theorem r14 (E : Eqs s u f) : f 14 = f 6 * f 13 := (S0 E).2.1
theorem r15 (E : Eqs s u f) : f 15 = f 7 * f 7 := (S0 E).2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 14 * f 15 := (S0 E).2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 8 * f 16 := (S0 E).2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 7 * f 18 := (S0 E).2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (((1841183781340659) : ℤ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 8 * f 20 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((2389957716671887612419406554281) : ℤ) : ℝ) / ((1000000000000000000000000000000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 21 * f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (f 24)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 19 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 17 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (f 7)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 21 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = Real.tanh (f 29) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 27 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (((361116898585687471647) : ℤ) : ℝ) / ((20000000000000000000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 28 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 30 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = √(f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 35 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 31 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 38 = -f 37 ∧ f 39 = f 0 * f 38 ∧ f 40 = f 10 * f 18 ∧ f 41 = f 31 * f 40 ∧ f 42 = f 35 * f 41 ∧ f 43 = f 1 * f 42 ∧ f 44 = f 39 - f 43 ∧ f 45 = f 12 * f 31 ∧ f 46 = f 44 - f 45 ∧ f 47 = (f 31)⁻¹ ∧ f 48 = f 46 * f 47 ∧ f 49 = f 11 * f 48 ∧ f 50 = f 1 + f 49 ∧ f 51 = f 11 * f 50 ∧ f 52 = f 0 + f 51 ∧ f 53 = (((3682367562681318000000000000000) : ℤ) : ℝ) / ((2389957716671887612419406554281 : ℕ) : ℝ) ∧ f 54 = f 30 * f 53 ∧ f 55 = |f 52| ∧ f 56 = f 54 * f 55 ∧ f 57 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 58 = f 57 - f 0 ∧ f 59 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 60 = sel (f 59 < f 58) (f 22) (f 59) ∧ f 61 = f 22 - f 60 ∧ f 62 = f 0 - f 22 ∧ True := (k1 E).1
theorem r38 (E : Eqs s u f) : f 38 = -f 37 := (S1 E).1
theorem r39 (E : Eqs s u f) : f 39 = f 0 * f 38 := (S1 E).2.1
theorem r40 (E : Eqs s u f) : f 40 = f 10 * f 18 := (S1 E).2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 31 * f 40 := (S1 E).2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 35 * f 41 := (S1 E).2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 1 * f 42 := (S1 E).2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 39 - f 43 := (S1 E).2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 12 * f 31 := (S1 E).2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 44 - f 45 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (f 31)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 46 * f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 11 * f 48 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 1 + f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 11 * f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 0 + f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((3682367562681318000000000000000) : ℤ) : ℝ) / ((2389957716671887612419406554281 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 30 * f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = |f 52| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 54 * f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 57 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 59 < f 58) (f 22) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 22 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 0 - f 22 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 63 = sel (f 59 < f 62) (f 59) (f 61) ∧ f 64 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 65 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 66 = f 65 - f 1 ∧ f 67 = sel (f 59 < f 66) (f 22) (f 59) ∧ f 68 = f 22 - f 67 ∧ f 69 = f 1 - f 64 ∧ f 70 = sel (f 59 < f 69) (f 59) (f 68) ∧ f 71 = sel (f 59 < f 63) (f 70) (f 59) ∧ f 72 = -f 2 ∧ f 73 = sel (f 59 < f 72) (f 22) (f 59) ∧ f 74 = f 22 - f 73 ∧ f 75 = f 2 - f 22 ∧ f 76 = sel (f 59 < f 75) (f 59) (f 74) ∧ f 77 = sel (f 59 < f 71) (f 76) (f 59) ∧ f 78 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 79 = f 78 - f 6 ∧ f 80 = sel (f 59 < f 79) (f 22) (f 59) ∧ f 81 = f 22 - f 80 ∧ f 82 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 83 = f 6 - f 82 ∧ f 84 = sel (f 59 < f 83) (f 59) (f 81) ∧ f 85 = sel (f 59 < f 77) (f 84) (f 59) ∧ f 86 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 87 = f 86 - f 7 ∧ True := (k2 E).1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 59 < f 62) (f 59) (f 61) := (S2 E).1
theorem r64 (E : Eqs s u f) : f 64 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.1
theorem r65 (E : Eqs s u f) : f 65 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 65 - f 1 := (S2 E).2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 59 < f 66) (f 22) (f 59) := (S2 E).2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 22 - f 67 := (S2 E).2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 1 - f 64 := (S2 E).2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 59 < f 69) (f 59) (f 68) := (S2 E).2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 59 < f 63) (f 70) (f 59) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = -f 2 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 59 < f 72) (f 22) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 22 - f 73 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 2 - f 22 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 59 < f 75) (f 59) (f 74) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 59 < f 71) (f 76) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 78 - f 6 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 59 < f 79) (f 22) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 22 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((2000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 6 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 59 < f 83) (f 59) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 59 < f 77) (f 84) (f 59) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 86 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 88 = sel (f 59 < f 87) (f 22) (f 59) ∧ f 89 = f 22 - f 88 ∧ f 90 = f 7 - f 18 ∧ f 91 = sel (f 59 < f 90) (f 59) (f 89) ∧ f 92 = sel (f 59 < f 85) (f 91) (f 59) ∧ f 93 = f 86 - f 8 ∧ f 94 = sel (f 59 < f 93) (f 22) (f 59) ∧ f 95 = f 22 - f 94 ∧ f 96 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 97 = f 8 - f 96 ∧ f 98 = sel (f 59 < f 97) (f 59) (f 95) ∧ f 99 = sel (f 59 < f 92) (f 98) (f 59) ∧ f 100 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 101 = f 100 - f 9 ∧ f 102 = sel (f 59 < f 101) (f 22) (f 59) ∧ f 103 = f 22 - f 102 ∧ f 104 = f 9 - f 22 ∧ f 105 = sel (f 59 < f 104) (f 59) (f 103) ∧ f 106 = sel (f 59 < f 99) (f 105) (f 59) ∧ f 107 = -f 10 ∧ f 108 = sel (f 59 < f 107) (f 22) (f 59) ∧ f 109 = f 22 - f 108 ∧ f 110 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 111 = f 10 - f 110 ∧ f 112 = sel (f 59 < f 111) (f 59) (f 109) ∧ True := (k3 E).1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 59 < f 87) (f 22) (f 59) := (S3 E).1
theorem r89 (E : Eqs s u f) : f 89 = f 22 - f 88 := (S3 E).2.1
theorem r90 (E : Eqs s u f) : f 90 = f 7 - f 18 := (S3 E).2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 59 < f 90) (f 59) (f 89) := (S3 E).2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 59 < f 85) (f 91) (f 59) := (S3 E).2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 86 - f 8 := (S3 E).2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 59 < f 93) (f 22) (f 59) := (S3 E).2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 22 - f 94 := (S3 E).2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 8 - f 96 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 59 < f 97) (f 59) (f 95) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 59 < f 92) (f 98) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 100 - f 9 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 59 < f 101) (f 22) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 22 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 9 - f 22 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 59 < f 104) (f 59) (f 103) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 59 < f 99) (f 105) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = -f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 59 < f 107) (f 22) (f 59) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 22 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 10 - f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 59 < f 111) (f 59) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 113 = sel (f 59 < f 106) (f 112) (f 59) ∧ f 114 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 115 = f 114 - f 11 ∧ f 116 = sel (f 59 < f 115) (f 22) (f 59) ∧ f 117 = f 22 - f 116 ∧ f 118 = f 11 - f 86 ∧ f 119 = sel (f 59 < f 118) (f 59) (f 117) ∧ f 120 = sel (f 59 < f 113) (f 119) (f 59) ∧ f 121 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 122 = (((-15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 123 = f 122 - f 12 ∧ f 124 = sel (f 59 < f 123) (f 22) (f 59) ∧ f 125 = f 22 - f 124 ∧ f 126 = f 12 - f 121 ∧ f 127 = sel (f 59 < f 126) (f 59) (f 125) ∧ f 128 = sel (f 59 < f 120) (f 127) (f 59) ∧ f 129 = f 18 * f 42 ∧ f 130 = f 11 * f 129 ∧ f 131 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 132 = f 37 * f 131 ∧ f 133 = f 11 * f 11 ∧ f 134 = f 132 * f 133 ∧ f 135 = f 130 + f 134 ∧ f 136 = f 135 - f 31 ∧ f 137 = sel (f 59 < f 136) (f 22) (f 59) ∧ True := (k4 E).1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 59 < f 106) (f 112) (f 59) := (S4 E).1
theorem r114 (E : Eqs s u f) : f 114 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S4 E).2.1
theorem r115 (E : Eqs s u f) : f 115 = f 114 - f 11 := (S4 E).2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 59 < f 115) (f 22) (f 59) := (S4 E).2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 22 - f 116 := (S4 E).2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 11 - f 86 := (S4 E).2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 59 < f 118) (f 59) (f 117) := (S4 E).2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 59 < f 113) (f 119) (f 59) := (S4 E).2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = (((15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = (((-15) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 122 - f 12 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 59 < f 123) (f 22) (f 59) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 22 - f 124 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 12 - f 121 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 59 < f 126) (f 59) (f 125) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 59 < f 120) (f 127) (f 59) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 18 * f 42 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 11 * f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 37 * f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 11 * f 11 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 132 * f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 130 + f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 135 - f 31 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 59 < f 136) (f 22) (f 59) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 138 = f 22 - f 137 ∧ f 139 = sel (f 59 < f 128) (f 138) (f 59) ∧ f 140 = |f 0| ∧ f 141 = f 54 * f 140 ∧ f 142 = f 131 * f 141 ∧ f 143 = f 7 - f 8 ∧ f 144 = sel (f 59 < f 143) (f 8) (f 7) ∧ f 145 = f 142 - f 144 ∧ f 146 = sel (f 59 < f 145) (f 22) (f 59) ∧ f 147 = f 22 - f 146 ∧ f 148 = sel (f 59 < f 139) (f 147) (f 59) ∧ f 149 = f 56 * f 131 ∧ f 150 = f 149 - f 144 ∧ f 151 = sel (f 59 < f 150) (f 22) (f 59) ∧ f 152 = f 22 - f 151 ∧ f 153 = sel (f 59 < f 148) (f 152) (f 59) ∧ f 154 = f 55 - f 22 ∧ f 155 = sel (f 59 < f 154) (f 22) (f 59) ∧ f 156 = f 22 - f 155 ∧ f 157 = sel (f 59 < f 153) (f 156) (f 59) ∧ f 158 = |f 50| ∧ f 159 = f 158 - f 64 ∧ f 160 = sel (f 59 < f 159) (f 22) (f 59) ∧ f 161 = f 22 - f 160 ∧ f 162 = sel (f 59 < f 157) (f 161) (f 59) ∧ True := (k5 E).1
theorem r138 (E : Eqs s u f) : f 138 = f 22 - f 137 := (S5 E).1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 59 < f 128) (f 138) (f 59) := (S5 E).2.1
theorem r140 (E : Eqs s u f) : f 140 = |f 0| := (S5 E).2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 54 * f 140 := (S5 E).2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 131 * f 141 := (S5 E).2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 7 - f 8 := (S5 E).2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 59 < f 143) (f 8) (f 7) := (S5 E).2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 142 - f 144 := (S5 E).2.2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 59 < f 145) (f 22) (f 59) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 22 - f 146 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 59 < f 139) (f 147) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 56 * f 131 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 149 - f 144 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 59 < f 150) (f 22) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 22 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 59 < f 148) (f 152) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 55 - f 22 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = sel (f 59 < f 154) (f 22) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 22 - f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 59 < f 153) (f 156) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = |f 50| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 158 - f 64 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 59 < f 159) (f 22) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 22 - f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 59 < f 157) (f 161) (f 59) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 163 = |f 1| ∧ f 164 = f 140 + f 163 ∧ f 165 = |f 2| ∧ f 166 = f 164 + f 165 ∧ f 167 = |f 5| ∧ f 168 = f 166 + f 167 ∧ f 169 = |f 6| ∧ f 170 = f 168 + f 169 ∧ f 171 = |f 7| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 8| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 9| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 10| ∧ f 178 = f 176 + f 177 ∧ f 179 = |f 11| ∧ f 180 = f 178 + f 179 ∧ f 181 = |f 12| ∧ f 182 = f 180 + f 181 ∧ f 183 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 184 = f 183 - f 182 ∧ f 185 = sel (f 59 < f 184) (f 22) (f 59) ∧ f 186 = -f 5 ∧ f 187 = sel (f 59 < f 186) (f 59) (f 185) ∧ True := (k6 E).1
theorem r163 (E : Eqs s u f) : f 163 = |f 1| := (S6 E).1
theorem r164 (E : Eqs s u f) : f 164 = f 140 + f 163 := (S6 E).2.1
theorem r165 (E : Eqs s u f) : f 165 = |f 2| := (S6 E).2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 164 + f 165 := (S6 E).2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = |f 5| := (S6 E).2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 166 + f 167 := (S6 E).2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = |f 6| := (S6 E).2.2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 168 + f 169 := (S6 E).2.2.2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 + f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 183 - f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 59 < f 184) (f 22) (f 59) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = -f 5 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 59 < f 186) (f 59) (f 185) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 188 = sel (f 59 < f 5) (f 59) (f 187) ∧ f 189 = sel (f 59 < f 188) (f 162) (f 59) ∧ f 190 = sel (f 59 < f 189) (f 52) (f 0) ∧ f 191 = sel (f 59 < f 189) (f 50) (f 1) ∧ f 192 = f 9 - f 56 ∧ f 193 = sel (f 59 < f 192) (f 2) (f 22) ∧ f 194 = sel (f 59 < f 189) (f 193) (f 2) ∧ f 195 = f 17 - f 31 ∧ f 196 = -f 195 ∧ f 197 = f 12 * f 196 ∧ f 198 = f 37 * f 52 ∧ f 199 = f 197 + f 198 ∧ f 200 = f 42 * f 50 ∧ f 201 = f 199 + f 200 ∧ f 202 = sel (f 59 < f 189) (f 201) (f 3) ∧ f 203 = sel (f 59 < f 189) (f 56) (f 4) ∧ f 204 = sel (f 59 < f 189) (f 59) (f 22) ∧ f 205 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 206 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 207 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ True := a7 E
theorem r188 (E : Eqs s u f) : f 188 = sel (f 59 < f 5) (f 59) (f 187) := (S7 E).1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 59 < f 188) (f 162) (f 59) := (S7 E).2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 59 < f 189) (f 52) (f 0) := (S7 E).2.2.1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 59 < f 189) (f 50) (f 1) := (S7 E).2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 9 - f 56 := (S7 E).2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = sel (f 59 < f 192) (f 2) (f 22) := (S7 E).2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = sel (f 59 < f 189) (f 193) (f 2) := (S7 E).2.2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = f 17 - f 31 := (S7 E).2.2.2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = -f 195 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = f 12 * f 196 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 37 * f 52 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 197 + f 198 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 42 * f 50 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 199 + f 200 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 59 < f 189) (f 201) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 59 < f 189) (f 56) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 59 < f 189) (f 59) (f 22) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 0) := E.input 0 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 1) := E.input 1 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 2) := E.input 2 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 3) := E.input 3 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 4) := E.input 4 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 5) := E.input 5 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 6) := E.input 6 (by decide)
theorem n13 (E : Eqs s u f) : f 13 = (3141592653589793/1000000000000000:ℝ) := lit_of (r13 E) (by norm_num)
theorem n18 (E : Eqs s u f) : f 18 = (2:ℝ) := lit_of (r18 E) (by norm_num)
theorem n20 (E : Eqs s u f) : f 20 = (1841183781340659/1000000000000000:ℝ) := lit_of (r20 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (1:ℝ) := lit_of (r22 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (2389957716671887612419406554281/1000000000000000000000000000000:ℝ) := lit_of (r23 E) (by norm_num)
theorem n32 (E : Eqs s u f) : f 32 = (361116898585687471647/20000000000000000000:ℝ) := lit_of (r32 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (3682367562681318000000000000000/2389957716671887612419406554281:ℝ) := lit_of (r53 E) (by norm_num)
theorem n57 (E : Eqs s u f) : f 57 = (-1:ℝ) := lit_of (r57 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (0:ℝ) := lit_of (r59 E) (by norm_num)
theorem n64 (E : Eqs s u f) : f 64 = (10:ℝ) := lit_of (r64 E) (by norm_num)
theorem n65 (E : Eqs s u f) : f 65 = (-10:ℝ) := lit_of (r65 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (500:ℝ) := lit_of (r78 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (2000:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (1/20:ℝ) := lit_of (r86 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (3:ℝ) := lit_of (r96 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (1/100:ℝ) := lit_of (r100 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (1/2:ℝ) := lit_of (r110 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (1/100000:ℝ) := lit_of (r114 E) (by norm_num)
theorem n121 (E : Eqs s u f) : f 121 = (15:ℝ) := lit_of (r121 E) (by norm_num)
theorem n122 (E : Eqs s u f) : f 122 = (-15:ℝ) := lit_of (r122 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (4:ℝ) := lit_of (r131 E) (by norm_num)
theorem n183 (E : Eqs s u f) : f 183 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r183 E) (by norm_num)
theorem n205 (E : Eqs s u f) : f 205 = (3602879701896397/72057594037927936:ℝ) := lit_of (r205 E) (by norm_num)
theorem n206 (E : Eqs s u f) : f 206 = (5764607523034235/576460752303423488:ℝ) := lit_of (r206 E) (by norm_num)
theorem n207 (E : Eqs s u f) : f 207 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r207 E) (by norm_num)
def P60 (f : ℕ → ℝ) : Prop := (f 59 < f 58)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n22 E) (n59 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n22 E) (b60 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 62) ∧ P61 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n59 E) (b61 E)
def P67 (f : ℕ → ℝ) : Prop := (f 59 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n22 E) (n59 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n22 E) (b67 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 69) ∧ P68 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n59 E) (b68 E)
def P71 (f : ℕ → ℝ) : Prop := P63 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n59 E) rfl).trans (says_pos (b63 E))) (b70 E) (n59 E)
def P73 (f : ℕ → ℝ) : Prop := (f 59 < f 72)
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_if (r73 E) (n22 E) (n59 E) Iff.rfl
def P74 (f : ℕ → ℝ) : Prop := ¬P73 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_not (r74 E) (n22 E) (b73 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 75) ∧ P74 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n59 E) (b74 E)
def P77 (f : ℕ → ℝ) : Prop := P71 f ∧ P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n59 E) rfl).trans (says_pos (b71 E))) (b76 E) (n59 E)
def P80 (f : ℕ → ℝ) : Prop := (f 59 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n22 E) (n59 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n22 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n59 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := P77 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n59 E) rfl).trans (says_pos (b77 E))) (b84 E) (n59 E)
def P88 (f : ℕ → ℝ) : Prop := (f 59 < f 87)
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_if (r88 E) (n22 E) (n59 E) Iff.rfl
def P89 (f : ℕ → ℝ) : Prop := ¬P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_not (r89 E) (n22 E) (b88 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 90) ∧ P89 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n59 E) (b89 E)
def P92 (f : ℕ → ℝ) : Prop := P85 f ∧ P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and (r92 E) ((gt_zero (n59 E) rfl).trans (says_pos (b85 E))) (b91 E) (n59 E)
def P94 (f : ℕ → ℝ) : Prop := (f 59 < f 93)
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_if (r94 E) (n22 E) (n59 E) Iff.rfl
def P95 (f : ℕ → ℝ) : Prop := ¬P94 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_not (r95 E) (n22 E) (b94 E)
def P98 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 97) ∧ P95 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and_not (r98 E) Iff.rfl (n59 E) (b95 E)
def P99 (f : ℕ → ℝ) : Prop := P92 f ∧ P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and (r99 E) ((gt_zero (n59 E) rfl).trans (says_pos (b92 E))) (b98 E) (n59 E)
def P102 (f : ℕ → ℝ) : Prop := (f 59 < f 101)
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_if (r102 E) (n22 E) (n59 E) Iff.rfl
def P103 (f : ℕ → ℝ) : Prop := ¬P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_not (r103 E) (n22 E) (b102 E)
def P105 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 104) ∧ P103 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and_not (r105 E) Iff.rfl (n59 E) (b103 E)
def P106 (f : ℕ → ℝ) : Prop := P99 f ∧ P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and (r106 E) ((gt_zero (n59 E) rfl).trans (says_pos (b99 E))) (b105 E) (n59 E)
def P108 (f : ℕ → ℝ) : Prop := (f 59 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n22 E) (n59 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n22 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 111) ∧ P109 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n59 E) (b109 E)
def P113 (f : ℕ → ℝ) : Prop := P106 f ∧ P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and (r113 E) ((gt_zero (n59 E) rfl).trans (says_pos (b106 E))) (b112 E) (n59 E)
def P116 (f : ℕ → ℝ) : Prop := (f 59 < f 115)
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_if (r116 E) (n22 E) (n59 E) Iff.rfl
def P117 (f : ℕ → ℝ) : Prop := ¬P116 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_not (r117 E) (n22 E) (b116 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 118) ∧ P117 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n59 E) (b117 E)
def P120 (f : ℕ → ℝ) : Prop := P113 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n59 E) rfl).trans (says_pos (b113 E))) (b119 E) (n59 E)
def P124 (f : ℕ → ℝ) : Prop := (f 59 < f 123)
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_if (r124 E) (n22 E) (n59 E) Iff.rfl
def P125 (f : ℕ → ℝ) : Prop := ¬P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_not (r125 E) (n22 E) (b124 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 126) ∧ P125 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n59 E) (b125 E)
def P128 (f : ℕ → ℝ) : Prop := P120 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n59 E) rfl).trans (says_pos (b120 E))) (b127 E) (n59 E)
def P137 (f : ℕ → ℝ) : Prop := (f 59 < f 136)
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_if (r137 E) (n22 E) (n59 E) Iff.rfl
def P138 (f : ℕ → ℝ) : Prop := ¬P137 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_not (r138 E) (n22 E) (b137 E)
def P139 (f : ℕ → ℝ) : Prop := P128 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n59 E) rfl).trans (says_pos (b128 E))) (b138 E) (n59 E)
def P146 (f : ℕ → ℝ) : Prop := (f 59 < f 145)
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_if (r146 E) (n22 E) (n59 E) Iff.rfl
def P147 (f : ℕ → ℝ) : Prop := ¬P146 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_not (r147 E) (n22 E) (b146 E)
def P148 (f : ℕ → ℝ) : Prop := P139 f ∧ P147 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and (r148 E) ((gt_zero (n59 E) rfl).trans (says_pos (b139 E))) (b147 E) (n59 E)
def P151 (f : ℕ → ℝ) : Prop := (f 59 < f 150)
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_if (r151 E) (n22 E) (n59 E) Iff.rfl
def P152 (f : ℕ → ℝ) : Prop := ¬P151 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_not (r152 E) (n22 E) (b151 E)
def P153 (f : ℕ → ℝ) : Prop := P148 f ∧ P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and (r153 E) ((gt_zero (n59 E) rfl).trans (says_pos (b148 E))) (b152 E) (n59 E)
def P155 (f : ℕ → ℝ) : Prop := (f 59 < f 154)
theorem b155 (E : Eqs s u f) : Says (f 155) (P155 f) := says_if (r155 E) (n22 E) (n59 E) Iff.rfl
def P156 (f : ℕ → ℝ) : Prop := ¬P155 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_not (r156 E) (n22 E) (b155 E)
def P157 (f : ℕ → ℝ) : Prop := P153 f ∧ P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and (r157 E) ((gt_zero (n59 E) rfl).trans (says_pos (b153 E))) (b156 E) (n59 E)
def P160 (f : ℕ → ℝ) : Prop := (f 59 < f 159)
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_if (r160 E) (n22 E) (n59 E) Iff.rfl
def P161 (f : ℕ → ℝ) : Prop := ¬P160 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_not (r161 E) (n22 E) (b160 E)
def P162 (f : ℕ → ℝ) : Prop := P157 f ∧ P161 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_and (r162 E) ((gt_zero (n59 E) rfl).trans (says_pos (b157 E))) (b161 E) (n59 E)
def P185 (f : ℕ → ℝ) : Prop := (f 59 < f 184)
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_if (r185 E) (n22 E) (n59 E) Iff.rfl
def P187 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 186) ∧ P185 f
theorem b187 (E : Eqs s u f) : Says (f 187) (P187 f) := says_and_not (r187 E) Iff.rfl (n59 E) (b185 E)
def P188 (f : ℕ → ℝ) : Prop := ¬(f 59 < f 5) ∧ P187 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and_not (r188 E) Iff.rfl (n59 E) (b187 E)
def P189 (f : ℕ → ℝ) : Prop := P188 f ∧ P162 f
theorem b189 (E : Eqs s u f) : Says (f 189) (P189 f) := says_and (r189 E) ((gt_zero (n59 E) rfl).trans (says_pos (b188 E))) (b162 E) (n59 E)
def P204 (f : ℕ → ℝ) : Prop := ¬P189 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_unless (r204 E) (n59 E) (n22 E) ((gt_zero (n59 E) rfl).trans (says_pos (b189 E)))
theorem g0 (E : Eqs s u f) : ¬(f 59 < f 58) ↔ ((-1:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r58 E) (n57 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 59 < f 62) ↔ ((s 0) ≤ (1:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r62 E) (l0 E) (n22 E))))
theorem g2 (E : Eqs s u f) : ¬(f 59 < f 66) ↔ ((-10:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r66 E) (n65 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 59 < f 69) ↔ ((s 1) ≤ (10:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r69 E) (l1 E) (n64 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 59 < f 72) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r72 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 59 < f 75) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r75 E) (l2 E) (n22 E))))
theorem g6 (E : Eqs s u f) : ¬(f 59 < f 79) ↔ ((500:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r79 E) (n78 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 59 < f 83) ↔ ((u 0) ≤ (2000:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r83 E) (l6 E) (n82 E))))
theorem g8 (E : Eqs s u f) : ¬(f 59 < f 87) ↔ ((1/20:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r87 E) (n86 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 59 < f 90) ↔ ((u 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r90 E) (l7 E) (n18 E))))
theorem g10 (E : Eqs s u f) : ¬(f 59 < f 93) ↔ ((1/20:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r93 E) (n86 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 59 < f 97) ↔ ((u 2) ≤ (3:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r97 E) (l8 E) (n96 E))))
theorem g12 (E : Eqs s u f) : ¬(f 59 < f 101) ↔ ((1/100:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r101 E) (n100 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 59 < f 104) ↔ ((u 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r104 E) (l9 E) (n22 E))))
theorem g14 (E : Eqs s u f) : ¬(f 59 < f 107) ↔ ((0:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r107 E) (l10 E)).trans (e0 (u 4)))))
theorem g15 (E : Eqs s u f) : ¬(f 59 < f 111) ↔ ((u 4) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r111 E) (l10 E) (n110 E))))
theorem g16 (E : Eqs s u f) : ¬(f 59 < f 115) ↔ ((1/100000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r115 E) (n114 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 59 < f 118) ↔ ((u 5) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r118 E) (l11 E) (n86 E))))
theorem g18 (E : Eqs s u f) : ¬(f 59 < f 123) ↔ ((-15:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r123 E) (n122 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 59 < f 126) ↔ ((u 6) ≤ (15:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r126 E) (l12 E) (n121 E))))
theorem g20 (E : Eqs s u f) : ¬(f 59 < f 186) ↔ ((0:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((neg_of (r186 E) (l5 E)).trans (e0 (s 5)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g21 (E : Eqs s u f) : ¬(f 59 < f 5) ↔ ((s 5) ≤ (0:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((l5 E).trans (e1 (s 5)))))
noncomputable def p21 (s u : ℕ → ℝ) : ℝ := ((u 2) * (1841183781340659/1000000000000000:ℝ))
theorem t21 (E : Eqs s u f) : f 21 = (p21 s u) := (mul_of (r21 E) (l8 E) (n20 E))
noncomputable def p28 (s u : ℕ → ℝ) : ℝ := ((u 1)⁻¹)
theorem t28 (E : Eqs s u f) : f 28 = (p28 s u) := (rcp_of (r28 E) (l7 E))
theorem e2 (x0 x1 : ℝ) : ((x0 * (1841183781340659/1000000000000000:ℝ)) * (x1⁻¹)) = (((1841183781340659/1000000000000000:ℝ) * x0) / x1) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c0 s u) := (tanh_of (r30 E) ((mul_of (r29 E) (t21 E) (t28 E)).trans (e2 (u 2) (u 1))))
theorem e3 (x0 x1 : ℝ) : (x0 * ((x1⁻¹) * (361116898585687471647/20000000000000000000:ℝ))) = ((((196133/20000:ℝ) * (1841183781340659/1000000000000000:ℝ)) / x1) * x0) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c4 s u) := (sqrt_of (r35 E) ((mul_of (r34 E) (t30 E) (mul_of (r33 E) (t28 E) (n32 E))).trans (e3 (c0 s u) (u 1))))
theorem e4 (x0 x1 x2 : ℝ) : (x0 * ((x1 * (3141592653589793/1000000000000000:ℝ)) * (x2 * x2))) = ((((3141592653589793/1000000000000000:ℝ) * x1) * (x2 ^ 2)) * x0) := by field_identity
theorem t17 (E : Eqs s u f) : f 17 = (c1 s u) := ((mul_of (r17 E) (l8 E) (mul_of (r16 E) (mul_of (r14 E) (l6 E) (n13 E)) (mul_of (r15 E) (l7 E) (l7 E)))).trans (e4 (u 2) (u 0) (u 1)))
theorem e5 (x0 x1 x2 x3 : ℝ) : ((x0 * ((x1 * (2:ℝ)) * (((x2 * (1841183781340659/1000000000000000:ℝ)) * (2389957716671887612419406554281/1000000000000000000000000000000:ℝ))⁻¹))) * x3) = ((x0 * (((2:ℝ) * x1) / (((1841183781340659/1000000000000000:ℝ) * x2) * (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ))))) * x3) := by field_identity
theorem t31 (E : Eqs s u f) : f 31 = (c2 s u) := ((mul_of (r31 E) (mul_of (r27 E) (t17 E) (mul_of (r26 E) (mul_of (r19 E) (l7 E) (n18 E)) (rcp_of (r25 E) (mul_of (r24 E) (t21 E) (n23 E))))) (t30 E)).trans (e5 (c1 s u) (u 1) (u 2) (c0 s u)))
theorem e6 (x0 x1 x2 : ℝ) : (x0 * (x1 * (x2 * (2:ℝ)))) = ((((2:ℝ) * x2) * x1) * x0) := by field_identity
theorem t42 (E : Eqs s u f) : f 42 = (c6 s u) := ((mul_of (r42 E) (t35 E) (mul_of (r41 E) (t31 E) (mul_of (r40 E) (l10 E) (n18 E)))).trans (e6 (c4 s u) (c2 s u) (u 4)))
theorem e7 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t37 (E : Eqs s u f) : f 37 = (c5 s u) := ((mul_of (r37 E) (t31 E) (mul_of (r36 E) (t35 E) (t35 E))).trans (e7 (c2 s u) (c4 s u)))
theorem e8 (x0 x1 x2 x3 : ℝ) : (((x0 * ((2:ℝ) * x1)) + ((x2 * (4:ℝ)) * (x0 * x0))) - x3) = (((((2:ℝ) * x1) * x0) + (((4:ℝ) * x2) * (x0 ^ 2))) - x3) := by field_identity
theorem g22 (E : Eqs s u f) : ¬(f 59 < f 136) ↔ (((((2:ℝ) * (c6 s u)) * (u 5)) + (((4:ℝ) * (c5 s u)) * ((u 5) ^ 2))) ≤ (c2 s u)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((sub_of (r136 E) (add_of (r135 E) (mul_of (r130 E) (l11 E) (mul_of (r129 E) (n18 E) (t42 E))) (mul_of (r134 E) (mul_of (r132 E) (t37 E) (n131 E)) (mul_of (r133 E) (l11 E) (l11 E)))) (t31 E)).trans (e8 (u 5) (c6 s u) (c5 s u) (c2 s u)))))
noncomputable def p54 (s u : ℕ → ℝ) : ℝ := ((c0 s u) * (3682367562681318000000000000000/2389957716671887612419406554281:ℝ))
theorem t54 (E : Eqs s u f) : f 54 = (p54 s u) := (mul_of (r54 E) (t30 E) (n53 E))
theorem t140 (E : Eqs s u f) : f 140 = (abs (s 0)) := (abs_of (r140 E) (l0 E))
theorem e9 (x0 x1 : ℝ) : ((x0 * (3682367562681318000000000000000/2389957716671887612419406554281:ℝ)) * x1) = (((((2:ℝ) * (1841183781340659/1000000000000000:ℝ)) / (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ))) * x0) * x1) := by field_identity
theorem t141 (E : Eqs s u f) : f 141 = (c9 s u) := ((mul_of (r141 E) (t54 E) (t140 E)).trans (e9 (c0 s u) (abs (s 0))))
theorem t144 (E : Eqs s u f) : f 144 = (min (u 1) (u 2)) := ((min_sel (r144 E) (n59 E) (sub_of (r143 E) (l7 E) (l8 E)) (l8 E) (l7 E)))
theorem g23 (E : Eqs s u f) : ¬(f 59 < f 145) ↔ (((4:ℝ) * (c9 s u)) ≤ (min (u 1) (u 2))) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r145 E) (mul_of (r142 E) (n131 E) (t141 E)) (t144 E))))
theorem e10 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : (x0 + (x1 * ((((x2 * (-x3)) - (x0 * x4)) - (x5 * x6)) * (x6⁻¹)))) = (x0 + (x1 * (((((-x3) * x2) - (x4 * x0)) - (x6 * x5)) / x6))) := by field_identity
theorem t50 (E : Eqs s u f) : f 50 = (c7 s u) := ((add_of (r50 E) (l1 E) (mul_of (r49 E) (l11 E) (mul_of (r48 E) (sub_of (r46 E) (sub_of (r44 E) (mul_of (r39 E) (l0 E) (neg_of (r38 E) (t37 E))) (mul_of (r43 E) (l1 E) (t42 E))) (mul_of (r45 E) (l12 E) (t31 E))) (rcp_of (r47 E) (t31 E))))).trans (e10 (s 1) (u 5) (s 0) (c5 s u) (c6 s u) (u 6) (c2 s u)))
theorem t52 (E : Eqs s u f) : f 52 = (c8 s u) := (add_of (r52 E) (l0 E) (mul_of (r51 E) (l11 E) (t50 E)))
theorem t55 (E : Eqs s u f) : f 55 = (abs (c8 s u)) := (abs_of (r55 E) (t52 E))
theorem t56 (E : Eqs s u f) : f 56 = (c10 s u) := ((mul_of (r56 E) (t54 E) (t55 E)).trans (e9 (c0 s u) (abs (c8 s u))))
theorem e11 (x0 x1 : ℝ) : ((x0 * (4:ℝ)) - x1) = (((4:ℝ) * x0) - x1) := by field_identity
theorem g24 (E : Eqs s u f) : ¬(f 59 < f 150) ↔ (((4:ℝ) * (c10 s u)) ≤ (min (u 1) (u 2))) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff ((sub_of (r150 E) (mul_of (r149 E) (t56 E) (n131 E)) (t144 E)).trans (e11 (c10 s u) (min (u 1) (u 2))))))
theorem g25 (E : Eqs s u f) : ¬(f 59 < f 154) ↔ ((abs (c8 s u)) ≤ (1:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r154 E) (t55 E) (n22 E))))
theorem t158 (E : Eqs s u f) : f 158 = (abs (c7 s u)) := (abs_of (r158 E) (t50 E))
theorem g26 (E : Eqs s u f) : ¬(f 59 < f 159) ↔ ((abs (c7 s u)) ≤ (10:ℝ)) := ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r159 E) (t158 E) (n64 E))))
theorem m140 (E : Eqs s u f) (h : Valid s u) : f 140 ≤ (1:ℝ) := abs_le_of (r140 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m163 (E : Eqs s u f) (h : Valid s u) : f 163 ≤ (10:ℝ) := abs_le_of (r163 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m164 (E : Eqs s u f) (h : Valid s u) : f 164 ≤ (11:ℝ) := add_bound (r164 E) (m140 E h) (m163 E h) (by norm_num)
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (1:ℝ) := abs_le_of (r165 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (12:ℝ) := add_bound (r166 E) (m164 E h) (m165 E h) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (0:ℝ) := abs_le_of (r167 E) (l5 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (12:ℝ) := add_bound (r168 E) (m166 E h) (m167 E h) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (2000:ℝ) := abs_le_of (r169 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (2012:ℝ) := add_bound (r170 E) (m168 E h) (m169 E h) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (2:ℝ) := abs_le_of (r171 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (2014:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (3:ℝ) := abs_le_of (r173 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (2017:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (1:ℝ) := abs_le_of (r175 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (2018:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (1/2:ℝ) := abs_le_of (r177 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (4037/2:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (1/20:ℝ) := abs_le_of (r179 E) (l11 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (40371/20:ℝ) := add_bound (r180 E) (m178 E h) (m179 E h) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (15:ℝ) := abs_le_of (r181 E) (l12 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (40671/20:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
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
  have q36 := q33.1
  have q37 := q33.2
  have q38 := q31.1
  have q39 := q31.2
  have q40 := q29.1
  have q41 := q29.2
  have q42 := q27.1
  have q43 := q27.2
  have q44 := q25.1
  have q45 := q25.2
  have q46 := q23.1
  have q47 := q23.2
  have q48 := q21.1
  have q49 := q21.2
  have q50 := q19.1
  have q51 := q19.2
  have q52 := q17.1
  have q53 := q17.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q35) (And.intro ((g1 E).1 q34) (And.intro ((g2 E).1 q37) (And.intro ((g3 E).1 q36) (And.intro ((g4 E).1 q39) (And.intro ((g5 E).1 q38) (And.intro ((g6 E).1 q41) ((g7 E).1 q40)))))))) (And.intro (And.intro ((g8 E).1 q43) (And.intro ((g9 E).1 q42) (And.intro ((g10 E).1 q45) (And.intro ((g11 E).1 q44) (And.intro ((g12 E).1 q47) (And.intro ((g13 E).1 q46) (And.intro ((g14 E).1 q49) ((g15 E).1 q48)))))))) (And.intro ((g16 E).1 q51) (And.intro ((g17 E).1 q50) (And.intro ((g18 E).1 q53) ((g19 E).1 q52)))))) (And.intro ((g20 E).1 q4) (And.intro ((g21 E).1 q2) (And.intro ((g22 E).1 q15) (And.intro ((g23 E).1 q13) (And.intro ((g24 E).1 q11) (And.intro ((g25 E).1 q9) ((g26 E).1 q7))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P189 f := by
  have v63 : P63 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v70 : P70 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v71 : P71 f := And.intro v63 v70
  have v76 : P76 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v77 : P77 f := And.intro v71 v76
  have v84 : P84 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v85 : P85 f := And.intro v77 v84
  have v91 : P91 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v92 : P92 f := And.intro v85 v91
  have v98 : P98 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v99 : P99 f := And.intro v92 v98
  have v105 : P105 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v106 : P106 f := And.intro v99 v105
  have v112 : P112 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v113 : P113 f := And.intro v106 v112
  have v119 : P119 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v120 : P120 f := And.intro v113 v119
  have v127 : P127 f := And.intro ((g19 E).2 h.1.2.2.2.2.2) ((g18 E).2 h.1.2.2.2.2.1)
  have v128 : P128 f := And.intro v120 v127
  have v139 : P139 f := And.intro v128 ((g22 E).2 h.2.2.2.1)
  have v148 : P148 f := And.intro v139 ((g23 E).2 h.2.2.2.2.1)
  have v153 : P153 f := And.intro v148 ((g24 E).2 h.2.2.2.2.2.1)
  have v157 : P157 f := And.intro v153 ((g25 E).2 h.2.2.2.2.2.2.1)
  have v162 : P162 f := And.intro v157 ((g26 E).2 h.2.2.2.2.2.2.2)
  have v187 : P187 f := And.intro ((g20 E).2 h.2.1) ((gt_zero (n59 E) rfl).2 (fits (r184 E) (n183 E) (m182 E h) (by norm_num)))
  have v188 : P188 f := And.intro ((g21 E).2 h.2.2.1) v187
  have v189 : P189 f := And.intro v188 v162
  exact v189
theorem valid (E : Eqs s u f) : f 59 < f 189 ↔ Valid s u :=
  ((gt_zero (n59 E) rfl).trans (says_pos (b189 E))).trans ⟨back E, forth E⟩
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 190 = (c12 s u) := (pick_yes (r190 E) (valid E) h).trans (t52 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 190 = (s 0) := (pick_no (r190 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 5 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 191 = (c11 s u) := (pick_yes (r191 E) (valid E) h).trans (t50 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 191 = (s 1) := (pick_no (r191 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 5 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t193 (E : Eqs s u f) : f 193 = (c15 s u) := (unless_of (r193 E) ((not_congr (gt_zero (n59 E) rfl)).trans (le_iff (sub_of (r192 E) (l9 E) (t56 E)))) (l2 E) (n22 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 194 = (c15 s u) := (pick_yes (r194 E) (valid E) h).trans (t193 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 194 = (s 2) := (pick_no (r194 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 5 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t195 (E : Eqs s u f) : f 195 = (c3 s u) := (sub_of (r195 E) (t17 E) (t31 E))
theorem e12 (x0 x1 x2 x3 x4 x5 : ℝ) : (((x0 * (-x1)) + (x2 * x3)) + (x4 * x5)) = ((((-x1) * x0) + (x2 * x3)) + (x4 * x5)) := by field_identity
theorem t201 (E : Eqs s u f) : f 201 = (c13 s u) := ((add_of (r201 E) (add_of (r199 E) (mul_of (r197 E) (l12 E) (neg_of (r196 E) (t195 E))) (mul_of (r198 E) (t37 E) (t52 E))) (mul_of (r200 E) (t42 E) (t50 E))).trans (e12 (u 6) (c3 s u) (c5 s u) (c8 s u) (c6 s u) (c7 s u)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 202 = (c13 s u) := (pick_yes (r202 E) (valid E) h).trans (t201 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 202 = (s 3) := (pick_no (r202 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 5 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 203 = (c14 s u) := (pick_yes (r203 E) (valid E) h).trans (t56 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 203 = (s 4) := (pick_no (r203 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 5 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 204 = (0:ℝ) := (pick_yes (r204 E) (valid E) h).trans (n59 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 204 = (1:ℝ) := (pick_no (r204 E) (valid E) h).trans (n22 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 5 then 1 else s 5 := (w5 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 359954906551719053078255547166867472518728774537037219788480512 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 6396366668359027698348669422248612078008300918484791547912192 k = true → prog.defR s u k := closed_sound (C := 6396366668359027698348669422248612078008300918484791547912192) (K := []) (N := [7, 24, 31]) (R := [34]) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1))) (And.intro (ne_of (mul_of (r24 (eqs s u)) (t21 (eqs s u)) (n23 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p21 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1) (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)))) (by norm_num : (0:ℝ) < (2389957716671887612419406554281/1000000000000000000000000000000:ℝ))))) (And.intro (ne_of (t31 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (mul_pos (mul_pos (show (0:ℝ) < (c1 s u) from (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (3141592653589793/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) h.1.1.2.2.2.2.2.2.1)) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1))) (div_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1)) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1)) (by norm_num : (0:ℝ) < (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ)))))) (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1))) (Real.cosh_pos _))))))) trivial))) (And.intro (nn_of (mul_of (r34 (eqs s u)) (t30 (eqs s u)) (mul_of (r33 (eqs s u)) (t28 (eqs s u)) (n32 (eqs s u)))) (le_of_lt (mul_pos (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1))) (Real.cosh_pos _))) (mul_pos (show (0:ℝ) < (p28 s u) from (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.1))) (by norm_num : (0:ℝ) < (361116898585687471647/20000000000000000000:ℝ)))))) trivial)
theorem d139 (s u : ℕ → ℝ) : prog.defR s u 139 := (defR_ite (k := 126) (c := .gt) (a := 128) (b := 59) (x := 138) (y := 59) wf (by decide +kernel) (by decide +kernel) (dU s u 128 (by decide +kernel) (by decide +kernel)) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 696217722720240096246065023274121523355648) (K := []) (N := [7, 24]) (R := [34]) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b128 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r24 (eqs s u)) (t21 (eqs s u)) (n23 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p21 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b128 (eqs s u)))).1 t0).1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)))) (by norm_num : (0:ℝ) < (2389957716671887612419406554281/1000000000000000000000000000000:ℝ))))) trivial)) (And.intro (nn_of (mul_of (r34 (eqs s u)) (t30 (eqs s u)) (mul_of (r33 (eqs s u)) (t28 (eqs s u)) (n32 (eqs s u)))) (le_of_lt (mul_pos (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b128 (eqs s u)))).1 t0).1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b128 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (Real.cosh_pos _))) (mul_pos (show (0:ℝ) < (p28 s u) from (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b128 (eqs s u)))).1 t0).1.1.1.1.1.2.2)))) (by norm_num : (0:ℝ) < (361116898585687471647/20000000000000000000:ℝ)))))) trivial) 138 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d148 (s u : ℕ → ℝ) : prog.defR s u 148 := (defR_ite (k := 135) (c := .gt) (a := 139) (b := 59) (x := 147) (y := 59) wf (by decide +kernel) (by decide +kernel) (d139 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 355420848860517173825933217570675067601289216) (K := []) (N := [7]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b139 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))) trivial) trivial 147 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d153 (s u : ℕ → ℝ) : prog.defR s u 153 := (defR_ite (k := 140) (c := .gt) (a := 148) (b := 59) (x := 152) (y := 59) wf (by decide +kernel) (by decide +kernel) (d148 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 10737811535351430410157156055997621459654533120) (K := []) (N := [7, 24, 31]) (R := [34]) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r24 (eqs s u)) (t21 (eqs s u)) (n23 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p21 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)))) (by norm_num : (0:ℝ) < (2389957716671887612419406554281/1000000000000000000000000000000:ℝ))))) (And.intro (ne_of (t31 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (mul_pos (mul_pos (show (0:ℝ) < (c1 s u) from (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (3141592653589793/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)))) (div_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (by norm_num : (0:ℝ) < (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ)))))) (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (Real.cosh_pos _))))))) trivial))) (And.intro (nn_of (mul_of (r34 (eqs s u)) (t30 (eqs s u)) (mul_of (r33 (eqs s u)) (t28 (eqs s u)) (n32 (eqs s u)))) (le_of_lt (mul_pos (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (Real.cosh_pos _))) (mul_pos (show (0:ℝ) < (p28 s u) from (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b148 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (by norm_num : (0:ℝ) < (361116898585687471647/20000000000000000000:ℝ)))))) trivial) 152 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d157 (s u : ℕ → ℝ) : prog.defR s u 157 := (defR_ite (k := 144) (c := .gt) (a := 153) (b := 59) (x := 156) (y := 59) wf (by decide +kernel) (by decide +kernel) (d153 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 159851741583067506678528028578964952023444742144) (K := []) (N := [7, 24, 31]) (R := [34]) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r24 (eqs s u)) (t21 (eqs s u)) (n23 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p21 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)))) (by norm_num : (0:ℝ) < (2389957716671887612419406554281/1000000000000000000000000000000:ℝ))))) (And.intro (ne_of (t31 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (mul_pos (mul_pos (show (0:ℝ) < (c1 s u) from (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (3141592653589793/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2)))) (div_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (by norm_num : (0:ℝ) < (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ)))))) (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (Real.cosh_pos _))))))) trivial))) (And.intro (nn_of (mul_of (r34 (eqs s u)) (t30 (eqs s u)) (mul_of (r33 (eqs s u)) (t28 (eqs s u)) (n32 (eqs s u)))) (le_of_lt (mul_pos (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (Real.cosh_pos _))) (mul_pos (show (0:ℝ) < (p28 s u) from (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (by norm_num : (0:ℝ) < (361116898585687471647/20000000000000000000:ℝ)))))) trivial) 156 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d162 (s u : ℕ → ℝ) : prog.defR s u 162 := (defR_ite (k := 149) (c := .gt) (a := 157) (b := 59) (x := 161) (y := 59) wf (by decide +kernel) (by decide +kernel) (d157 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 5480631139990885943263818122705086780335573688320) (K := []) (N := [7, 24, 31]) (R := [34]) wf (by decide +kernel) trivial (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (And.intro (ne_of (mul_of (r24 (eqs s u)) (t21 (eqs s u)) (n23 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p21 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)) (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)))) (by norm_num : (0:ℝ) < (2389957716671887612419406554281/1000000000000000000000000000000:ℝ))))) (And.intro (ne_of (t31 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c2 s u) from (mul_pos (mul_pos (show (0:ℝ) < (c1 s u) from (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < (3141592653589793/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (500:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2))) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) 2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2)))) (div_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2))) (mul_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (by norm_num : (0:ℝ) < (((1841183781340659/1000000000000000:ℝ) ^ 2) - (1:ℝ)))))) (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (Real.cosh_pos _))))))) trivial))) (And.intro (nn_of (mul_of (r34 (eqs s u)) (t30 (eqs s u)) (mul_of (r33 (eqs s u)) (t28 (eqs s u)) (n32 (eqs s u)))) (le_of_lt (mul_pos (show (0:ℝ) < (c0 s u) from (show (0:ℝ) < (Real.tanh (((1841183781340659/1000000000000000:ℝ) * (u 2)) / (u 1))) from by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (div_pos (mul_pos (by norm_num : (0:ℝ) < (1841183781340659/1000000000000000:ℝ)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.2.2))) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (Real.cosh_pos _))) (mul_pos (show (0:ℝ) < (p28 s u) from (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n59 (eqs s u)) rfl).trans (says_pos (b157 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)))) (by norm_num : (0:ℝ) < (361116898585687471647/20000000000000000000:ℝ)))))) trivial) 161 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem d189 (s u : ℕ → ℝ) : prog.defR s u 189 := (defR_ite (k := 176) (c := .gt) (a := 188) (b := 59) (x := 162) (y := 59) wf (by decide +kernel) (by decide +kernel) (dU s u 188 (by decide +kernel) (by decide +kernel)) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t0 => (d162 s u)) (fun t0 => (dU s u 59 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 52 := dV h 52 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 177) (c := .gt) (a := 189) (b := 59) (x := 52) (y := 0) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 50 := dV h 50 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 178) (c := .gt) (a := 189) (b := 59) (x := 50) (y := 1) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 193 := dV h 193 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 181) (c := .gt) (a := 189) (b := 59) (x := 193) (y := 2) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 201 := dV h 201 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 189) (c := .gt) (a := 189) (b := 59) (x := 201) (y := 3) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 56 := dV h 56 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 190) (c := .gt) (a := 189) (b := 59) (x := 56) (y := 4) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 59 := dV h 59 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 191) (c := .gt) (a := 189) (b := 59) (x := 59) (y := 22) wf (by decide +kernel) (by decide +kernel) (d189 s u) (dU s u 59 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 22 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 6 7 5 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 5 then 1 else s j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 6 7 5 Valid next := judged

#print axioms verdict
