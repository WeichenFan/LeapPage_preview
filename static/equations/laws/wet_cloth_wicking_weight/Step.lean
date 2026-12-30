import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract wet_cloth_wicking_weight, SHA-256 777da0ed854f6e443b1d99977779353be52d1bb00827a8db7434ca9754ff9f36. `s j` are the states, `u k` the inputs:
(s 0) h_wick
(s 1) m_bath
(s 2) heavy_cloth
(s 3) m_water
(s 4) W_wet
(s 5) P_diss
(s 6) invalid
(u 0) m_dry
(u 1) A_cloth
(u 2) phi_cloth
(u 3) K_perm
(u 4) P_cap
(u 5) rho_l
(u 6) mu_l
(u 7) h_0
(u 8) sin_psi
(u 9) dt
(u 10) P_squeeze
-/

/-- H_col -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((s 0) + (u 7))
/-- dP_drive -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 4) - (u 10)) - ((((u 5) * (196133/20000:ℝ)) * (u 8)) * (s 0)))
/-- r_h -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 3) * (c1 s u)) / (((u 2) * (u 6)) * (c0 s u)))
/-- r_bath -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((-(u 2)) * (u 5)) * (u 1)) * (c2 s u))
/-- h_next -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c2 s u)))
/-- mw_next -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((((u 2) * (u 5)) * (u 1)) * (c4 s u))
/-- next.h_wick -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c2 s u)))
/-- next.m_bath -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 9) * (c3 s u)))
/-- next.m_water -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (c5 s u)
/-- next.W_wet -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((u 0) + (c5 s u)) * (196133/20000:ℝ))
/-- next.P_diss -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((((u 1) * (u 2)) * (c1 s u)) * (c2 s u))
/-- next.heavy_cloth -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (sel ((3/2:ℝ) ≤ (c9 s u)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/2:ℝ)) ∧ ((1/50:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (5:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/100:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/2:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/200:ℝ)) ∧ ((1/5:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (9/10:ℝ)) ∧ ((1/1000000000000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/1000000000:ℝ)) ∧ ((200:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (5000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((700:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1300:ℝ)) ∧ ((3/10000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/50:ℝ)) ∧ ((1/200:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/10:ℝ)) ∧ ((0:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/10000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (2:ℝ)) ∧ ((0:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (3000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((((2:ℝ) * (u 9)) * (u 3)) * ((u 4) + (u 10))) ≤ (((u 2) * (u 6)) * (((s 0) + (u 7)) ^ 2))) ∧ (((-(u 9)) * (c2 s u)) ≤ (s 0)) ∧ (((u 9) * (c2 s u)) ≤ ((1/2:ℝ) - (s 0))) ∧ (((-(u 9)) * (c3 s u)) ≤ ((s 1) - (1/50:ℝ))) ∧ (((u 9) * (c3 s u)) ≤ ((5:ℝ) - (s 1)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c6 s u), (c7 s u), (c11 s u), (c8 s u), (c9 s u), (c10 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 11, [
    .bin .sub 11 17,
    .lit 0x40239d013a92a305 (196133) 20000,
    .bin .mul 12 19,
    .bin .mul 15 20,
    .bin .mul 0 21,
    .bin .sub 18 22,
    .bin .mul 10 23,
    .bin .mul 9 13,
    .bin .add 0 14,
    .bin .mul 25 26,
    .una .rcp 27,
    .bin .mul 24 28,
    .bin .mul 16 29,
    .bin .add 0 30,
    .una .neg 9,
    .bin .mul 12 32,
    .bin .mul 8 33,
    .bin .mul 29 34,
    .bin .mul 16 35,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 39 38 37 38,
    .bin .sub 37 40,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 0 42,
    .ite .gt 43 38 38 41,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 45 1,
    .ite .gt 46 38 37 38,
    .bin .sub 37 47,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 1 49,
    .ite .gt 50 38 38 48,
    .ite .gt 44 38 51 38,
    .una .neg 2,
    .ite .gt 53 38 37 38,
    .bin .sub 37 54,
    .bin .sub 2 37,
    .ite .gt 56 38 38 55,
    .ite .gt 52 38 57 38,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 59 7,
    .ite .gt 60 38 37 38,
    .bin .sub 37 61,
    .bin .sub 7 42,
    .ite .gt 63 38 38 62,
    .ite .gt 58 38 64 38,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 66 8,
    .ite .gt 67 38 37 38,
    .bin .sub 37 68,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 8 70,
    .ite .gt 71 38 38 69,
    .ite .gt 65 38 72 38,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 74 9,
    .ite .gt 75 38 37 38,
    .bin .sub 37 76,
    .lit 0x3feccccccccccccd (9) 10,
    .bin .sub 9 78,
    .ite .gt 79 38 38 77,
    .ite .gt 73 38 80 38,
    .lit 0x3d719799812dea11 (1) 1000000000000,
    .bin .sub 82 10,
    .ite .gt 83 38 37 38,
    .bin .sub 37 84,
    .lit 0x3e112e0be826d695 (1) 1000000000,
    .bin .sub 10 86,
    .ite .gt 87 38 38 85,
    .ite .gt 81 38 88 38,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 90 11,
    .ite .gt 91 38 37 38,
    .bin .sub 37 92,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 11 94,
    .ite .gt 95 38 38 93,
    .ite .gt 89 38 96 38,
    .lit 0x4085e00000000000 (700) 1,
    .bin .sub 98 12,
    .ite .gt 99 38 37 38,
    .bin .sub 37 100,
    .lit 0x4094500000000000 (1300) 1,
    .bin .sub 12 102,
    .ite .gt 103 38 38 101,
    .ite .gt 97 38 104 38,
    .lit 0x3f33a92a30553261 (3) 10000,
    .bin .sub 106 13,
    .ite .gt 107 38 37 38,
    .bin .sub 37 108,
    .bin .sub 13 45,
    .ite .gt 110 38 38 109,
    .ite .gt 105 38 111 38,
    .bin .sub 70 14,
    .ite .gt 113 38 37 38,
    .bin .sub 37 114,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 14 116,
    .ite .gt 117 38 38 115,
    .ite .gt 112 38 118 38,
    .una .neg 15,
    .ite .gt 120 38 37 38,
    .bin .sub 37 121,
    .bin .sub 15 37,
    .ite .gt 123 38 38 122,
    .ite .gt 119 38 124 38,
    .bin .sub 66 16,
    .ite .gt 126 38 37 38,
    .bin .sub 37 127,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 16 129,
    .ite .gt 130 38 38 128,
    .ite .gt 125 38 131 38,
    .una .neg 17,
    .ite .gt 133 38 37 38,
    .bin .sub 37 134,
    .lit 0x40a7700000000000 (3000) 1,
    .bin .sub 17 136,
    .ite .gt 137 38 38 135,
    .ite .gt 132 38 138 38,
    .bin .mul 16 129,
    .bin .mul 10 140,
    .bin .add 11 17,
    .bin .mul 141 142,
    .bin .mul 26 26,
    .bin .mul 25 144,
    .bin .sub 143 145,
    .ite .gt 146 38 38 139,
    .una .neg 16,
    .bin .mul 29 148,
    .bin .sub 149 0,
    .ite .gt 150 38 37 38,
    .bin .sub 37 151,
    .ite .gt 147 38 152 38,
    .bin .sub 42 0,
    .bin .sub 30 154,
    .ite .gt 155 38 37 38,
    .bin .sub 37 156,
    .ite .gt 153 38 157 38,
    .bin .mul 35 148,
    .bin .sub 1 45,
    .bin .sub 159 160,
    .ite .gt 161 38 37 38,
    .bin .sub 37 162,
    .ite .gt 158 38 163 38,
    .bin .sub 49 1,
    .bin .sub 36 165,
    .ite .gt 166 38 37 38,
    .bin .sub 37 167,
    .ite .gt 164 38 168 38,
    .una .abs 0,
    .una .abs 1,
    .bin .add 170 171,
    .una .abs 2,
    .bin .add 172 173,
    .una .abs 6,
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
    .una .abs 17,
    .bin .add 196 197,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 199 198,
    .ite .gt 200 38 37 38,
    .una .neg 6,
    .ite .gt 202 38 38 201,
    .ite .gt 6 38 38 203,
    .ite .gt 204 38 169 38,
    .ite .gt 205 38 31 0,
    .bin .add 1 36,
    .ite .gt 205 38 207 1,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .mul 9 12,
    .bin .mul 8 210,
    .bin .mul 31 211,
    .bin .add 7 212,
    .bin .mul 19 213,
    .bin .sub 209 214,
    .ite .gt 215 38 2 37,
    .ite .gt 205 38 216 2,
    .ite .gt 205 38 212 3,
    .ite .gt 205 38 214 4,
    .bin .mul 8 9,
    .bin .mul 23 220,
    .bin .mul 29 221,
    .ite .gt 205 38 222 5,
    .ite .gt 205 38 38 37,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992,
    .lit 0x3d719799812dea11 (4951760157141521) 4951760157141521099596496896,
    .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704,
    .lit 0x3f33a92a30553261 (5534023222112865) 18446744073709551616,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968],
  [206, 208, 217, 218, 219, 223, 224], [⟨.ge, 0, 38⟩, ⟨.le, 0, 42⟩, ⟨.ge, 1, 225⟩, ⟨.le, 1, 49⟩, ⟨.ge, 2, 38⟩, ⟨.le, 2, 37⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 38⟩, ⟨.ge, 7, 226⟩, ⟨.le, 7, 42⟩, ⟨.ge, 8, 227⟩, ⟨.le, 8, 228⟩, ⟨.ge, 9, 229⟩, ⟨.le, 9, 230⟩, ⟨.ge, 10, 231⟩, ⟨.le, 10, 232⟩, ⟨.ge, 11, 90⟩, ⟨.le, 11, 94⟩, ⟨.ge, 12, 98⟩, ⟨.le, 12, 102⟩, ⟨.ge, 13, 233⟩, ⟨.le, 13, 225⟩, ⟨.ge, 14, 228⟩, ⟨.le, 14, 234⟩, ⟨.ge, 15, 38⟩, ⟨.le, 15, 37⟩, ⟨.ge, 16, 227⟩, ⟨.le, 16, 129⟩, ⟨.ge, 17, 38⟩, ⟨.le, 17, 136⟩]⟩

def B0 : List Node := [.bin .sub 11 17, .lit 0x40239d013a92a305 (196133) 20000, .bin .mul 12 19, .bin .mul 15 20, .bin .mul 0 21, .bin .sub 18 22, .bin .mul 10 23, .bin .mul 9 13, .bin .add 0 14, .bin .mul 25 26, .una .rcp 27, .bin .mul 24 28, .bin .mul 16 29, .bin .add 0 30, .una .neg 9, .bin .mul 12 32, .bin .mul 8 33, .bin .mul 29 34, .bin .mul 16 35, .lit 0x3ff0000000000000 (1) 1, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 39 38 37 38, .bin .sub 37 40, .lit 0x3fe0000000000000 (1) 2]
def B1 : List Node := [.bin .sub 0 42, .ite .gt 43 38 38 41, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 45 1, .ite .gt 46 38 37 38, .bin .sub 37 47, .lit 0x4014000000000000 (5) 1, .bin .sub 1 49, .ite .gt 50 38 38 48, .ite .gt 44 38 51 38, .una .neg 2, .ite .gt 53 38 37 38, .bin .sub 37 54, .bin .sub 2 37, .ite .gt 56 38 38 55, .ite .gt 52 38 57 38, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 59 7, .ite .gt 60 38 37 38, .bin .sub 37 61, .bin .sub 7 42, .ite .gt 63 38 38 62, .ite .gt 58 38 64 38, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 66 8]
def B2 : List Node := [.ite .gt 67 38 37 38, .bin .sub 37 68, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 8 70, .ite .gt 71 38 38 69, .ite .gt 65 38 72 38, .lit 0x3fc999999999999a (1) 5, .bin .sub 74 9, .ite .gt 75 38 37 38, .bin .sub 37 76, .lit 0x3feccccccccccccd (9) 10, .bin .sub 9 78, .ite .gt 79 38 38 77, .ite .gt 73 38 80 38, .lit 0x3d719799812dea11 (1) 1000000000000, .bin .sub 82 10, .ite .gt 83 38 37 38, .bin .sub 37 84, .lit 0x3e112e0be826d695 (1) 1000000000, .bin .sub 10 86, .ite .gt 87 38 38 85, .ite .gt 81 38 88 38, .lit 0x4069000000000000 (200) 1, .bin .sub 90 11, .ite .gt 91 38 37 38]
def B3 : List Node := [.bin .sub 37 92, .lit 0x40b3880000000000 (5000) 1, .bin .sub 11 94, .ite .gt 95 38 38 93, .ite .gt 89 38 96 38, .lit 0x4085e00000000000 (700) 1, .bin .sub 98 12, .ite .gt 99 38 37 38, .bin .sub 37 100, .lit 0x4094500000000000 (1300) 1, .bin .sub 12 102, .ite .gt 103 38 38 101, .ite .gt 97 38 104 38, .lit 0x3f33a92a30553261 (3) 10000, .bin .sub 106 13, .ite .gt 107 38 37 38, .bin .sub 37 108, .bin .sub 13 45, .ite .gt 110 38 38 109, .ite .gt 105 38 111 38, .bin .sub 70 14, .ite .gt 113 38 37 38, .bin .sub 37 114, .lit 0x3fb999999999999a (1) 10, .bin .sub 14 116]
def B4 : List Node := [.ite .gt 117 38 38 115, .ite .gt 112 38 118 38, .una .neg 15, .ite .gt 120 38 37 38, .bin .sub 37 121, .bin .sub 15 37, .ite .gt 123 38 38 122, .ite .gt 119 38 124 38, .bin .sub 66 16, .ite .gt 126 38 37 38, .bin .sub 37 127, .lit 0x4000000000000000 (2) 1, .bin .sub 16 129, .ite .gt 130 38 38 128, .ite .gt 125 38 131 38, .una .neg 17, .ite .gt 133 38 37 38, .bin .sub 37 134, .lit 0x40a7700000000000 (3000) 1, .bin .sub 17 136, .ite .gt 137 38 38 135, .ite .gt 132 38 138 38, .bin .mul 16 129, .bin .mul 10 140, .bin .add 11 17]
def B5 : List Node := [.bin .mul 141 142, .bin .mul 26 26, .bin .mul 25 144, .bin .sub 143 145, .ite .gt 146 38 38 139, .una .neg 16, .bin .mul 29 148, .bin .sub 149 0, .ite .gt 150 38 37 38, .bin .sub 37 151, .ite .gt 147 38 152 38, .bin .sub 42 0, .bin .sub 30 154, .ite .gt 155 38 37 38, .bin .sub 37 156, .ite .gt 153 38 157 38, .bin .mul 35 148, .bin .sub 1 45, .bin .sub 159 160, .ite .gt 161 38 37 38, .bin .sub 37 162, .ite .gt 158 38 163 38, .bin .sub 49 1, .bin .sub 36 165, .ite .gt 166 38 37 38]
def B6 : List Node := [.bin .sub 37 167, .ite .gt 164 38 168 38, .una .abs 0, .una .abs 1, .bin .add 170 171, .una .abs 2, .bin .add 172 173, .una .abs 6, .bin .add 174 175, .una .abs 7, .bin .add 176 177, .una .abs 8, .bin .add 178 179, .una .abs 9, .bin .add 180 181, .una .abs 10, .bin .add 182 183, .una .abs 11, .bin .add 184 185, .una .abs 12, .bin .add 186 187, .una .abs 13, .bin .add 188 189, .una .abs 14, .bin .add 190 191]
def B7 : List Node := [.una .abs 15, .bin .add 192 193, .una .abs 16, .bin .add 194 195, .una .abs 17, .bin .add 196 197, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 199 198, .ite .gt 200 38 37 38, .una .neg 6, .ite .gt 202 38 38 201, .ite .gt 6 38 38 203, .ite .gt 204 38 169 38, .ite .gt 205 38 31 0, .bin .add 1 36, .ite .gt 205 38 207 1, .lit 0x3ff8000000000000 (3) 2, .bin .mul 9 12, .bin .mul 8 210, .bin .mul 31 211, .bin .add 7 212, .bin .mul 19 213, .bin .sub 209 214, .ite .gt 215 38 2 37, .ite .gt 205 38 216 2]
def B8 : List Node := [.ite .gt 205 38 212 3, .ite .gt 205 38 214 4, .bin .mul 8 9, .bin .mul 23 220, .bin .mul 29 221, .ite .gt 205 38 222 5, .ite .gt 205 38 38 37, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3feccccccccccccd (8106479329266893) 9007199254740992, .lit 0x3d719799812dea11 (4951760157141521) 4951760157141521099596496896, .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704, .lit 0x3f33a92a30553261 (5534023222112865) 18446744073709551616, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968]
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
theorem S0 (E : Eqs s u f) : f 18 = f 11 - f 17 ∧ f 19 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 20 = f 12 * f 19 ∧ f 21 = f 15 * f 20 ∧ f 22 = f 0 * f 21 ∧ f 23 = f 18 - f 22 ∧ f 24 = f 10 * f 23 ∧ f 25 = f 9 * f 13 ∧ f 26 = f 0 + f 14 ∧ f 27 = f 25 * f 26 ∧ f 28 = (f 27)⁻¹ ∧ f 29 = f 24 * f 28 ∧ f 30 = f 16 * f 29 ∧ f 31 = f 0 + f 30 ∧ f 32 = -f 9 ∧ f 33 = f 12 * f 32 ∧ f 34 = f 8 * f 33 ∧ f 35 = f 29 * f 34 ∧ f 36 = f 16 * f 35 ∧ f 37 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 39 = -f 0 ∧ f 40 = sel (f 38 < f 39) (f 37) (f 38) ∧ f 41 = f 37 - f 40 ∧ f 42 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ True := (k0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 11 - f 17 := (S0 E).1
theorem r19 (E : Eqs s u f) : f 19 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S0 E).2.1
theorem r20 (E : Eqs s u f) : f 20 = f 12 * f 19 := (S0 E).2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 15 * f 20 := (S0 E).2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 0 * f 21 := (S0 E).2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 18 - f 22 := (S0 E).2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 10 * f 23 := (S0 E).2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 9 * f 13 := (S0 E).2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 0 + f 14 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 25 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (f 27)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 24 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 16 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 0 + f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = -f 9 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 12 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 8 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 29 * f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 16 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = -f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 38 < f 39) (f 37) (f 38) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 37 - f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 43 = f 0 - f 42 ∧ f 44 = sel (f 38 < f 43) (f 38) (f 41) ∧ f 45 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 46 = f 45 - f 1 ∧ f 47 = sel (f 38 < f 46) (f 37) (f 38) ∧ f 48 = f 37 - f 47 ∧ f 49 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = f 1 - f 49 ∧ f 51 = sel (f 38 < f 50) (f 38) (f 48) ∧ f 52 = sel (f 38 < f 44) (f 51) (f 38) ∧ f 53 = -f 2 ∧ f 54 = sel (f 38 < f 53) (f 37) (f 38) ∧ f 55 = f 37 - f 54 ∧ f 56 = f 2 - f 37 ∧ f 57 = sel (f 38 < f 56) (f 38) (f 55) ∧ f 58 = sel (f 38 < f 52) (f 57) (f 38) ∧ f 59 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 60 = f 59 - f 7 ∧ f 61 = sel (f 38 < f 60) (f 37) (f 38) ∧ f 62 = f 37 - f 61 ∧ f 63 = f 7 - f 42 ∧ f 64 = sel (f 38 < f 63) (f 38) (f 62) ∧ f 65 = sel (f 38 < f 58) (f 64) (f 38) ∧ f 66 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 67 = f 66 - f 8 ∧ True := (k1 E).1
theorem r43 (E : Eqs s u f) : f 43 = f 0 - f 42 := (S1 E).1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 38 < f 43) (f 38) (f 41) := (S1 E).2.1
theorem r45 (E : Eqs s u f) : f 45 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 45 - f 1 := (S1 E).2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 38 < f 46) (f 37) (f 38) := (S1 E).2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 37 - f 47 := (S1 E).2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((5) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 1 - f 49 := (S1 E).2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 38 < f 50) (f 38) (f 48) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 38 < f 44) (f 51) (f 38) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 38 < f 53) (f 37) (f 38) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 37 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 2 - f 37 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 38 < f 56) (f 38) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 38 < f 52) (f 57) (f 38) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 59 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 38 < f 60) (f 37) (f 38) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 37 - f 61 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 7 - f 42 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 38 < f 63) (f 38) (f 62) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 38 < f 58) (f 64) (f 38) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 66 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 68 = sel (f 38 < f 67) (f 37) (f 38) ∧ f 69 = f 37 - f 68 ∧ f 70 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 71 = f 8 - f 70 ∧ f 72 = sel (f 38 < f 71) (f 38) (f 69) ∧ f 73 = sel (f 38 < f 65) (f 72) (f 38) ∧ f 74 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 75 = f 74 - f 9 ∧ f 76 = sel (f 38 < f 75) (f 37) (f 38) ∧ f 77 = f 37 - f 76 ∧ f 78 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 79 = f 9 - f 78 ∧ f 80 = sel (f 38 < f 79) (f 38) (f 77) ∧ f 81 = sel (f 38 < f 73) (f 80) (f 38) ∧ f 82 = (((1) : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) ∧ f 83 = f 82 - f 10 ∧ f 84 = sel (f 38 < f 83) (f 37) (f 38) ∧ f 85 = f 37 - f 84 ∧ f 86 = (((1) : ℤ) : ℝ) / ((1000000000 : ℕ) : ℝ) ∧ f 87 = f 10 - f 86 ∧ f 88 = sel (f 38 < f 87) (f 38) (f 85) ∧ f 89 = sel (f 38 < f 81) (f 88) (f 38) ∧ f 90 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 91 = f 90 - f 11 ∧ f 92 = sel (f 38 < f 91) (f 37) (f 38) ∧ True := (k2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 38 < f 67) (f 37) (f 38) := (S2 E).1
theorem r69 (E : Eqs s u f) : f 69 = f 37 - f 68 := (S2 E).2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 8 - f 70 := (S2 E).2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 38 < f 71) (f 38) (f 69) := (S2 E).2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 38 < f 65) (f 72) (f 38) := (S2 E).2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 74 - f 9 := (S2 E).2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 38 < f 75) (f 37) (f 38) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 37 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (((9) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 9 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 38 < f 79) (f 38) (f 77) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 38 < f 73) (f 80) (f 38) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1) : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 82 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 38 < f 83) (f 37) (f 38) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 37 - f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((1) : ℤ) : ℝ) / ((1000000000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 10 - f 86 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 38 < f 87) (f 38) (f 85) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 38 < f 81) (f 88) (f 38) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 90 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 38 < f 91) (f 37) (f 38) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 93 = f 37 - f 92 ∧ f 94 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 95 = f 11 - f 94 ∧ f 96 = sel (f 38 < f 95) (f 38) (f 93) ∧ f 97 = sel (f 38 < f 89) (f 96) (f 38) ∧ f 98 = (((700) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 99 = f 98 - f 12 ∧ f 100 = sel (f 38 < f 99) (f 37) (f 38) ∧ f 101 = f 37 - f 100 ∧ f 102 = (((1300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 103 = f 12 - f 102 ∧ f 104 = sel (f 38 < f 103) (f 38) (f 101) ∧ f 105 = sel (f 38 < f 97) (f 104) (f 38) ∧ f 106 = (((3) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 107 = f 106 - f 13 ∧ f 108 = sel (f 38 < f 107) (f 37) (f 38) ∧ f 109 = f 37 - f 108 ∧ f 110 = f 13 - f 45 ∧ f 111 = sel (f 38 < f 110) (f 38) (f 109) ∧ f 112 = sel (f 38 < f 105) (f 111) (f 38) ∧ f 113 = f 70 - f 14 ∧ f 114 = sel (f 38 < f 113) (f 37) (f 38) ∧ f 115 = f 37 - f 114 ∧ f 116 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 117 = f 14 - f 116 ∧ True := (k3 E).1
theorem r93 (E : Eqs s u f) : f 93 = f 37 - f 92 := (S3 E).1
theorem r94 (E : Eqs s u f) : f 94 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r95 (E : Eqs s u f) : f 95 = f 11 - f 94 := (S3 E).2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 38 < f 95) (f 38) (f 93) := (S3 E).2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 38 < f 89) (f 96) (f 38) := (S3 E).2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((700) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 98 - f 12 := (S3 E).2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 38 < f 99) (f 37) (f 38) := (S3 E).2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 37 - f 100 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((1300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 12 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 38 < f 103) (f 38) (f 101) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 38 < f 97) (f 104) (f 38) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((3) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 106 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 38 < f 107) (f 37) (f 38) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 37 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 13 - f 45 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 38 < f 110) (f 38) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 38 < f 105) (f 111) (f 38) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 70 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 38 < f 113) (f 37) (f 38) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 37 - f 114 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 14 - f 116 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 118 = sel (f 38 < f 117) (f 38) (f 115) ∧ f 119 = sel (f 38 < f 112) (f 118) (f 38) ∧ f 120 = -f 15 ∧ f 121 = sel (f 38 < f 120) (f 37) (f 38) ∧ f 122 = f 37 - f 121 ∧ f 123 = f 15 - f 37 ∧ f 124 = sel (f 38 < f 123) (f 38) (f 122) ∧ f 125 = sel (f 38 < f 119) (f 124) (f 38) ∧ f 126 = f 66 - f 16 ∧ f 127 = sel (f 38 < f 126) (f 37) (f 38) ∧ f 128 = f 37 - f 127 ∧ f 129 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 130 = f 16 - f 129 ∧ f 131 = sel (f 38 < f 130) (f 38) (f 128) ∧ f 132 = sel (f 38 < f 125) (f 131) (f 38) ∧ f 133 = -f 17 ∧ f 134 = sel (f 38 < f 133) (f 37) (f 38) ∧ f 135 = f 37 - f 134 ∧ f 136 = (((3000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 137 = f 17 - f 136 ∧ f 138 = sel (f 38 < f 137) (f 38) (f 135) ∧ f 139 = sel (f 38 < f 132) (f 138) (f 38) ∧ f 140 = f 16 * f 129 ∧ f 141 = f 10 * f 140 ∧ f 142 = f 11 + f 17 ∧ True := (k4 E).1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 38 < f 117) (f 38) (f 115) := (S4 E).1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 38 < f 112) (f 118) (f 38) := (S4 E).2.1
theorem r120 (E : Eqs s u f) : f 120 = -f 15 := (S4 E).2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 38 < f 120) (f 37) (f 38) := (S4 E).2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 37 - f 121 := (S4 E).2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 15 - f 37 := (S4 E).2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 38 < f 123) (f 38) (f 122) := (S4 E).2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 38 < f 119) (f 124) (f 38) := (S4 E).2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 66 - f 16 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 38 < f 126) (f 37) (f 38) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 37 - f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 16 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 38 < f 130) (f 38) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 38 < f 125) (f 131) (f 38) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = -f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 38 < f 133) (f 37) (f 38) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 37 - f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((3000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 17 - f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 38 < f 137) (f 38) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 38 < f 132) (f 138) (f 38) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 16 * f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 10 * f 140 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 11 + f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 143 = f 141 * f 142 ∧ f 144 = f 26 * f 26 ∧ f 145 = f 25 * f 144 ∧ f 146 = f 143 - f 145 ∧ f 147 = sel (f 38 < f 146) (f 38) (f 139) ∧ f 148 = -f 16 ∧ f 149 = f 29 * f 148 ∧ f 150 = f 149 - f 0 ∧ f 151 = sel (f 38 < f 150) (f 37) (f 38) ∧ f 152 = f 37 - f 151 ∧ f 153 = sel (f 38 < f 147) (f 152) (f 38) ∧ f 154 = f 42 - f 0 ∧ f 155 = f 30 - f 154 ∧ f 156 = sel (f 38 < f 155) (f 37) (f 38) ∧ f 157 = f 37 - f 156 ∧ f 158 = sel (f 38 < f 153) (f 157) (f 38) ∧ f 159 = f 35 * f 148 ∧ f 160 = f 1 - f 45 ∧ f 161 = f 159 - f 160 ∧ f 162 = sel (f 38 < f 161) (f 37) (f 38) ∧ f 163 = f 37 - f 162 ∧ f 164 = sel (f 38 < f 158) (f 163) (f 38) ∧ f 165 = f 49 - f 1 ∧ f 166 = f 36 - f 165 ∧ f 167 = sel (f 38 < f 166) (f 37) (f 38) ∧ True := (k5 E).1
theorem r143 (E : Eqs s u f) : f 143 = f 141 * f 142 := (S5 E).1
theorem r144 (E : Eqs s u f) : f 144 = f 26 * f 26 := (S5 E).2.1
theorem r145 (E : Eqs s u f) : f 145 = f 25 * f 144 := (S5 E).2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 143 - f 145 := (S5 E).2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 38 < f 146) (f 38) (f 139) := (S5 E).2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = -f 16 := (S5 E).2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 29 * f 148 := (S5 E).2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 149 - f 0 := (S5 E).2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 38 < f 150) (f 37) (f 38) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 37 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 38 < f 147) (f 152) (f 38) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 42 - f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 30 - f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 38 < f 155) (f 37) (f 38) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 37 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 38 < f 153) (f 157) (f 38) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 35 * f 148 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 1 - f 45 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 159 - f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 38 < f 161) (f 37) (f 38) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 37 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 38 < f 158) (f 163) (f 38) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 49 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 36 - f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 38 < f 166) (f 37) (f 38) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 168 = f 37 - f 167 ∧ f 169 = sel (f 38 < f 164) (f 168) (f 38) ∧ f 170 = |f 0| ∧ f 171 = |f 1| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 2| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 6| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 7| ∧ f 178 = f 176 + f 177 ∧ f 179 = |f 8| ∧ f 180 = f 178 + f 179 ∧ f 181 = |f 9| ∧ f 182 = f 180 + f 181 ∧ f 183 = |f 10| ∧ f 184 = f 182 + f 183 ∧ f 185 = |f 11| ∧ f 186 = f 184 + f 185 ∧ f 187 = |f 12| ∧ f 188 = f 186 + f 187 ∧ f 189 = |f 13| ∧ f 190 = f 188 + f 189 ∧ f 191 = |f 14| ∧ f 192 = f 190 + f 191 ∧ True := (k6 E).1
theorem r168 (E : Eqs s u f) : f 168 = f 37 - f 167 := (S6 E).1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 38 < f 164) (f 168) (f 38) := (S6 E).2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 0| := (S6 E).2.2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 1| := (S6 E).2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 2| := (S6 E).2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 6| := (S6 E).2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 7| := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = |f 8| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 178 + f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = |f 9| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 180 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 182 + f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 184 + f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 186 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 188 + f 189 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 190 + f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 193 = |f 15| ∧ f 194 = f 192 + f 193 ∧ f 195 = |f 16| ∧ f 196 = f 194 + f 195 ∧ f 197 = |f 17| ∧ f 198 = f 196 + f 197 ∧ f 199 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 200 = f 199 - f 198 ∧ f 201 = sel (f 38 < f 200) (f 37) (f 38) ∧ f 202 = -f 6 ∧ f 203 = sel (f 38 < f 202) (f 38) (f 201) ∧ f 204 = sel (f 38 < f 6) (f 38) (f 203) ∧ f 205 = sel (f 38 < f 204) (f 169) (f 38) ∧ f 206 = sel (f 38 < f 205) (f 31) (f 0) ∧ f 207 = f 1 + f 36 ∧ f 208 = sel (f 38 < f 205) (f 207) (f 1) ∧ f 209 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 210 = f 9 * f 12 ∧ f 211 = f 8 * f 210 ∧ f 212 = f 31 * f 211 ∧ f 213 = f 7 + f 212 ∧ f 214 = f 19 * f 213 ∧ f 215 = f 209 - f 214 ∧ f 216 = sel (f 38 < f 215) (f 2) (f 37) ∧ f 217 = sel (f 38 < f 205) (f 216) (f 2) ∧ True := (k7 E).1
theorem r193 (E : Eqs s u f) : f 193 = |f 15| := (S7 E).1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.1
theorem r195 (E : Eqs s u f) : f 195 = |f 16| := (S7 E).2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 194 + f 195 := (S7 E).2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 17| := (S7 E).2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 196 + f 197 := (S7 E).2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 199 - f 198 := (S7 E).2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 38 < f 200) (f 37) (f 38) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = -f 6 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 38 < f 202) (f 38) (f 201) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 38 < f 6) (f 38) (f 203) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 38 < f 204) (f 169) (f 38) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 38 < f 205) (f 31) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 1 + f 36 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 38 < f 205) (f 207) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = (((3) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 9 * f 12 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 8 * f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 31 * f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 7 + f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 19 * f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 209 - f 214 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = sel (f 38 < f 215) (f 2) (f 37) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 38 < f 205) (f 216) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 218 = sel (f 38 < f 205) (f 212) (f 3) ∧ f 219 = sel (f 38 < f 205) (f 214) (f 4) ∧ f 220 = f 8 * f 9 ∧ f 221 = f 23 * f 220 ∧ f 222 = f 29 * f 221 ∧ f 223 = sel (f 38 < f 205) (f 222) (f 5) ∧ f 224 = sel (f 38 < f 205) (f 38) (f 37) ∧ f 225 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 226 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 227 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 228 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 229 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 230 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 231 = (((4951760157141521) : ℤ) : ℝ) / ((4951760157141521099596496896 : ℕ) : ℝ) ∧ f 232 = (((4835703278458517) : ℤ) : ℝ) / ((4835703278458516698824704 : ℕ) : ℝ) ∧ f 233 = (((5534023222112865) : ℤ) : ℝ) / ((18446744073709551616 : ℕ) : ℝ) ∧ f 234 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ True := a8 E
theorem r218 (E : Eqs s u f) : f 218 = sel (f 38 < f 205) (f 212) (f 3) := (S8 E).1
theorem r219 (E : Eqs s u f) : f 219 = sel (f 38 < f 205) (f 214) (f 4) := (S8 E).2.1
theorem r220 (E : Eqs s u f) : f 220 = f 8 * f 9 := (S8 E).2.2.1
theorem r221 (E : Eqs s u f) : f 221 = f 23 * f 220 := (S8 E).2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = f 29 * f 221 := (S8 E).2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = sel (f 38 < f 205) (f 222) (f 5) := (S8 E).2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 38 < f 205) (f 38) (f 37) := (S8 E).2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = (((8106479329266893) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = (((4951760157141521) : ℤ) : ℝ) / ((4951760157141521099596496896 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = (((4835703278458517) : ℤ) : ℝ) / ((4835703278458516698824704 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = (((5534023222112865) : ℤ) : ℝ) / ((18446744073709551616 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r234 (E : Eqs s u f) : f 234 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n19 (E : Eqs s u f) : f 19 = (196133/20000:ℝ) := lit_of (r19 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (1:ℝ) := lit_of (r37 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (0:ℝ) := lit_of (r38 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (1/2:ℝ) := lit_of (r42 E) (by norm_num)
theorem n45 (E : Eqs s u f) : f 45 = (1/50:ℝ) := lit_of (r45 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (5:ℝ) := lit_of (r49 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (1/100:ℝ) := lit_of (r59 E) (by norm_num)
theorem n66 (E : Eqs s u f) : f 66 = (1/10000:ℝ) := lit_of (r66 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1/200:ℝ) := lit_of (r70 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (1/5:ℝ) := lit_of (r74 E) (by norm_num)
theorem n78 (E : Eqs s u f) : f 78 = (9/10:ℝ) := lit_of (r78 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1/1000000000000:ℝ) := lit_of (r82 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (1/1000000000:ℝ) := lit_of (r86 E) (by norm_num)
theorem n90 (E : Eqs s u f) : f 90 = (200:ℝ) := lit_of (r90 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (5000:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (700:ℝ) := lit_of (r98 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (1300:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (3/10000:ℝ) := lit_of (r106 E) (by norm_num)
theorem n116 (E : Eqs s u f) : f 116 = (1/10:ℝ) := lit_of (r116 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (2:ℝ) := lit_of (r129 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (3000:ℝ) := lit_of (r136 E) (by norm_num)
theorem n199 (E : Eqs s u f) : f 199 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r199 E) (by norm_num)
theorem n209 (E : Eqs s u f) : f 209 = (3/2:ℝ) := lit_of (r209 E) (by norm_num)
theorem n225 (E : Eqs s u f) : f 225 = (5764607523034235/288230376151711744:ℝ) := lit_of (r225 E) (by norm_num)
theorem n226 (E : Eqs s u f) : f 226 = (5764607523034235/576460752303423488:ℝ) := lit_of (r226 E) (by norm_num)
theorem n227 (E : Eqs s u f) : f 227 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r227 E) (by norm_num)
theorem n228 (E : Eqs s u f) : f 228 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r228 E) (by norm_num)
theorem n229 (E : Eqs s u f) : f 229 = (3602879701896397/18014398509481984:ℝ) := lit_of (r229 E) (by norm_num)
theorem n230 (E : Eqs s u f) : f 230 = (8106479329266893/9007199254740992:ℝ) := lit_of (r230 E) (by norm_num)
theorem n231 (E : Eqs s u f) : f 231 = (4951760157141521/4951760157141521099596496896:ℝ) := lit_of (r231 E) (by norm_num)
theorem n232 (E : Eqs s u f) : f 232 = (4835703278458517/4835703278458516698824704:ℝ) := lit_of (r232 E) (by norm_num)
theorem n233 (E : Eqs s u f) : f 233 = (5534023222112865/18446744073709551616:ℝ) := lit_of (r233 E) (by norm_num)
theorem n234 (E : Eqs s u f) : f 234 = (3602879701896397/36028797018963968:ℝ) := lit_of (r234 E) (by norm_num)
def P40 (f : ℕ → ℝ) : Prop := (f 38 < f 39)
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_if (r40 E) (n37 E) (n38 E) Iff.rfl
def P41 (f : ℕ → ℝ) : Prop := ¬P40 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_not (r41 E) (n37 E) (b40 E)
def P44 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 43) ∧ P41 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and_not (r44 E) Iff.rfl (n38 E) (b41 E)
def P47 (f : ℕ → ℝ) : Prop := (f 38 < f 46)
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_if (r47 E) (n37 E) (n38 E) Iff.rfl
def P48 (f : ℕ → ℝ) : Prop := ¬P47 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_not (r48 E) (n37 E) (b47 E)
def P51 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 50) ∧ P48 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and_not (r51 E) Iff.rfl (n38 E) (b48 E)
def P52 (f : ℕ → ℝ) : Prop := P44 f ∧ P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_and (r52 E) ((gt_zero (n38 E) rfl).trans (says_pos (b44 E))) (b51 E) (n38 E)
def P54 (f : ℕ → ℝ) : Prop := (f 38 < f 53)
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_if (r54 E) (n37 E) (n38 E) Iff.rfl
def P55 (f : ℕ → ℝ) : Prop := ¬P54 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_not (r55 E) (n37 E) (b54 E)
def P57 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 56) ∧ P55 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n38 E) (b55 E)
def P58 (f : ℕ → ℝ) : Prop := P52 f ∧ P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and (r58 E) ((gt_zero (n38 E) rfl).trans (says_pos (b52 E))) (b57 E) (n38 E)
def P61 (f : ℕ → ℝ) : Prop := (f 38 < f 60)
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_if (r61 E) (n37 E) (n38 E) Iff.rfl
def P62 (f : ℕ → ℝ) : Prop := ¬P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_not (r62 E) (n37 E) (b61 E)
def P64 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 63) ∧ P62 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n38 E) (b62 E)
def P65 (f : ℕ → ℝ) : Prop := P58 f ∧ P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and (r65 E) ((gt_zero (n38 E) rfl).trans (says_pos (b58 E))) (b64 E) (n38 E)
def P68 (f : ℕ → ℝ) : Prop := (f 38 < f 67)
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_if (r68 E) (n37 E) (n38 E) Iff.rfl
def P69 (f : ℕ → ℝ) : Prop := ¬P68 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_not (r69 E) (n37 E) (b68 E)
def P72 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 71) ∧ P69 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and_not (r72 E) Iff.rfl (n38 E) (b69 E)
def P73 (f : ℕ → ℝ) : Prop := P65 f ∧ P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and (r73 E) ((gt_zero (n38 E) rfl).trans (says_pos (b65 E))) (b72 E) (n38 E)
def P76 (f : ℕ → ℝ) : Prop := (f 38 < f 75)
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_if (r76 E) (n37 E) (n38 E) Iff.rfl
def P77 (f : ℕ → ℝ) : Prop := ¬P76 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_not (r77 E) (n37 E) (b76 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 79) ∧ P77 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n38 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := P73 f ∧ P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and (r81 E) ((gt_zero (n38 E) rfl).trans (says_pos (b73 E))) (b80 E) (n38 E)
def P84 (f : ℕ → ℝ) : Prop := (f 38 < f 83)
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_if (r84 E) (n37 E) (n38 E) Iff.rfl
def P85 (f : ℕ → ℝ) : Prop := ¬P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_not (r85 E) (n37 E) (b84 E)
def P88 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 87) ∧ P85 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and_not (r88 E) Iff.rfl (n38 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := P81 f ∧ P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and (r89 E) ((gt_zero (n38 E) rfl).trans (says_pos (b81 E))) (b88 E) (n38 E)
def P92 (f : ℕ → ℝ) : Prop := (f 38 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n37 E) (n38 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n37 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 95) ∧ P93 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and_not (r96 E) Iff.rfl (n38 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := P89 f ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and (r97 E) ((gt_zero (n38 E) rfl).trans (says_pos (b89 E))) (b96 E) (n38 E)
def P100 (f : ℕ → ℝ) : Prop := (f 38 < f 99)
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_if (r100 E) (n37 E) (n38 E) Iff.rfl
def P101 (f : ℕ → ℝ) : Prop := ¬P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_not (r101 E) (n37 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 103) ∧ P101 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n38 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := P97 f ∧ P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and (r105 E) ((gt_zero (n38 E) rfl).trans (says_pos (b97 E))) (b104 E) (n38 E)
def P108 (f : ℕ → ℝ) : Prop := (f 38 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n37 E) (n38 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n37 E) (b108 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 110) ∧ P109 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n38 E) (b109 E)
def P112 (f : ℕ → ℝ) : Prop := P105 f ∧ P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and (r112 E) ((gt_zero (n38 E) rfl).trans (says_pos (b105 E))) (b111 E) (n38 E)
def P114 (f : ℕ → ℝ) : Prop := (f 38 < f 113)
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_if (r114 E) (n37 E) (n38 E) Iff.rfl
def P115 (f : ℕ → ℝ) : Prop := ¬P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_not (r115 E) (n37 E) (b114 E)
def P118 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 117) ∧ P115 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and_not (r118 E) Iff.rfl (n38 E) (b115 E)
def P119 (f : ℕ → ℝ) : Prop := P112 f ∧ P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and (r119 E) ((gt_zero (n38 E) rfl).trans (says_pos (b112 E))) (b118 E) (n38 E)
def P121 (f : ℕ → ℝ) : Prop := (f 38 < f 120)
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_if (r121 E) (n37 E) (n38 E) Iff.rfl
def P122 (f : ℕ → ℝ) : Prop := ¬P121 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_not (r122 E) (n37 E) (b121 E)
def P124 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 123) ∧ P122 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and_not (r124 E) Iff.rfl (n38 E) (b122 E)
def P125 (f : ℕ → ℝ) : Prop := P119 f ∧ P124 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_and (r125 E) ((gt_zero (n38 E) rfl).trans (says_pos (b119 E))) (b124 E) (n38 E)
def P127 (f : ℕ → ℝ) : Prop := (f 38 < f 126)
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_if (r127 E) (n37 E) (n38 E) Iff.rfl
def P128 (f : ℕ → ℝ) : Prop := ¬P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_not (r128 E) (n37 E) (b127 E)
def P131 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 130) ∧ P128 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and_not (r131 E) Iff.rfl (n38 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := P125 f ∧ P131 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and (r132 E) ((gt_zero (n38 E) rfl).trans (says_pos (b125 E))) (b131 E) (n38 E)
def P134 (f : ℕ → ℝ) : Prop := (f 38 < f 133)
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_if (r134 E) (n37 E) (n38 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬P134 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_not (r135 E) (n37 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 137) ∧ P135 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n38 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := P132 f ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and (r139 E) ((gt_zero (n38 E) rfl).trans (says_pos (b132 E))) (b138 E) (n38 E)
def P147 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 146) ∧ P139 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and_not (r147 E) Iff.rfl (n38 E) (b139 E)
def P151 (f : ℕ → ℝ) : Prop := (f 38 < f 150)
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_if (r151 E) (n37 E) (n38 E) Iff.rfl
def P152 (f : ℕ → ℝ) : Prop := ¬P151 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_not (r152 E) (n37 E) (b151 E)
def P153 (f : ℕ → ℝ) : Prop := P147 f ∧ P152 f
theorem b153 (E : Eqs s u f) : Says (f 153) (P153 f) := says_and (r153 E) ((gt_zero (n38 E) rfl).trans (says_pos (b147 E))) (b152 E) (n38 E)
def P156 (f : ℕ → ℝ) : Prop := (f 38 < f 155)
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_if (r156 E) (n37 E) (n38 E) Iff.rfl
def P157 (f : ℕ → ℝ) : Prop := ¬P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_not (r157 E) (n37 E) (b156 E)
def P158 (f : ℕ → ℝ) : Prop := P153 f ∧ P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and (r158 E) ((gt_zero (n38 E) rfl).trans (says_pos (b153 E))) (b157 E) (n38 E)
def P162 (f : ℕ → ℝ) : Prop := (f 38 < f 161)
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_if (r162 E) (n37 E) (n38 E) Iff.rfl
def P163 (f : ℕ → ℝ) : Prop := ¬P162 f
theorem b163 (E : Eqs s u f) : Says (f 163) (P163 f) := says_not (r163 E) (n37 E) (b162 E)
def P164 (f : ℕ → ℝ) : Prop := P158 f ∧ P163 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and (r164 E) ((gt_zero (n38 E) rfl).trans (says_pos (b158 E))) (b163 E) (n38 E)
def P167 (f : ℕ → ℝ) : Prop := (f 38 < f 166)
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_if (r167 E) (n37 E) (n38 E) Iff.rfl
def P168 (f : ℕ → ℝ) : Prop := ¬P167 f
theorem b168 (E : Eqs s u f) : Says (f 168) (P168 f) := says_not (r168 E) (n37 E) (b167 E)
def P169 (f : ℕ → ℝ) : Prop := P164 f ∧ P168 f
theorem b169 (E : Eqs s u f) : Says (f 169) (P169 f) := says_and (r169 E) ((gt_zero (n38 E) rfl).trans (says_pos (b164 E))) (b168 E) (n38 E)
def P201 (f : ℕ → ℝ) : Prop := (f 38 < f 200)
theorem b201 (E : Eqs s u f) : Says (f 201) (P201 f) := says_if (r201 E) (n37 E) (n38 E) Iff.rfl
def P203 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 202) ∧ P201 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_and_not (r203 E) Iff.rfl (n38 E) (b201 E)
def P204 (f : ℕ → ℝ) : Prop := ¬(f 38 < f 6) ∧ P203 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and_not (r204 E) Iff.rfl (n38 E) (b203 E)
def P205 (f : ℕ → ℝ) : Prop := P204 f ∧ P169 f
theorem b205 (E : Eqs s u f) : Says (f 205) (P205 f) := says_and (r205 E) ((gt_zero (n38 E) rfl).trans (says_pos (b204 E))) (b169 E) (n38 E)
def P224 (f : ℕ → ℝ) : Prop := ¬P205 f
theorem b224 (E : Eqs s u f) : Says (f 224) (P224 f) := says_unless (r224 E) (n38 E) (n37 E) ((gt_zero (n38 E) rfl).trans (says_pos (b205 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 38 < f 39) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((neg_of (r39 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 38 < f 43) ↔ ((s 0) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r43 E) (l0 E) (n42 E))))
theorem g2 (E : Eqs s u f) : ¬(f 38 < f 46) ↔ ((1/50:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r46 E) (n45 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 38 < f 50) ↔ ((s 1) ≤ (5:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r50 E) (l1 E) (n49 E))))
theorem g4 (E : Eqs s u f) : ¬(f 38 < f 53) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((neg_of (r53 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 38 < f 56) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r56 E) (l2 E) (n37 E))))
theorem g6 (E : Eqs s u f) : ¬(f 38 < f 60) ↔ ((1/100:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r60 E) (n59 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 38 < f 63) ↔ ((u 0) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r63 E) (l7 E) (n42 E))))
theorem g8 (E : Eqs s u f) : ¬(f 38 < f 67) ↔ ((1/10000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r67 E) (n66 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 38 < f 71) ↔ ((u 1) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r71 E) (l8 E) (n70 E))))
theorem g10 (E : Eqs s u f) : ¬(f 38 < f 75) ↔ ((1/5:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r75 E) (n74 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 38 < f 79) ↔ ((u 2) ≤ (9/10:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r79 E) (l9 E) (n78 E))))
theorem g12 (E : Eqs s u f) : ¬(f 38 < f 83) ↔ ((1/1000000000000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r83 E) (n82 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 38 < f 87) ↔ ((u 3) ≤ (1/1000000000:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r87 E) (l10 E) (n86 E))))
theorem g14 (E : Eqs s u f) : ¬(f 38 < f 91) ↔ ((200:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r91 E) (n90 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 38 < f 95) ↔ ((u 4) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r95 E) (l11 E) (n94 E))))
theorem g16 (E : Eqs s u f) : ¬(f 38 < f 99) ↔ ((700:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r99 E) (n98 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 38 < f 103) ↔ ((u 5) ≤ (1300:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r103 E) (l12 E) (n102 E))))
theorem g18 (E : Eqs s u f) : ¬(f 38 < f 107) ↔ ((3/10000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r107 E) (n106 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 38 < f 110) ↔ ((u 6) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r110 E) (l13 E) (n45 E))))
theorem g20 (E : Eqs s u f) : ¬(f 38 < f 113) ↔ ((1/200:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r113 E) (n70 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 38 < f 117) ↔ ((u 7) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r117 E) (l14 E) (n116 E))))
theorem g22 (E : Eqs s u f) : ¬(f 38 < f 120) ↔ ((0:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((neg_of (r120 E) (l15 E)).trans (e0 (u 8)))))
theorem g23 (E : Eqs s u f) : ¬(f 38 < f 123) ↔ ((u 8) ≤ (1:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r123 E) (l15 E) (n37 E))))
theorem g24 (E : Eqs s u f) : ¬(f 38 < f 126) ↔ ((1/10000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r126 E) (n66 E) (l16 E))))
theorem g25 (E : Eqs s u f) : ¬(f 38 < f 130) ↔ ((u 9) ≤ (2:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r130 E) (l16 E) (n129 E))))
theorem g26 (E : Eqs s u f) : ¬(f 38 < f 133) ↔ ((0:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((neg_of (r133 E) (l17 E)).trans (e0 (u 10)))))
theorem g27 (E : Eqs s u f) : ¬(f 38 < f 137) ↔ ((u 10) ≤ (3000:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r137 E) (l17 E) (n136 E))))
theorem g28 (E : Eqs s u f) : ¬(f 38 < f 202) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((neg_of (r202 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 38 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
noncomputable def p25 (s u : ℕ → ℝ) : ℝ := ((u 2) * (u 6))
theorem t25 (E : Eqs s u f) : f 25 = (p25 s u) := (mul_of (r25 E) (l9 E) (l13 E))
theorem t26 (E : Eqs s u f) : f 26 = (c0 s u) := (add_of (r26 E) (l0 E) (l14 E))
theorem e2 (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : (((x0 * (x1 * (2:ℝ))) * (x2 + x3)) - ((x4 * x5) * ((x6 + x7) * (x6 + x7)))) = (((((2:ℝ) * x1) * x0) * (x2 + x3)) - ((x4 * x5) * ((x6 + x7) ^ 2))) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 38 < f 146) ↔ (((((2:ℝ) * (u 9)) * (u 3)) * ((u 4) + (u 10))) ≤ (((u 2) * (u 6)) * (((s 0) + (u 7)) ^ 2))) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((sub_of (r146 E) (mul_of (r143 E) (mul_of (r141 E) (l10 E) (mul_of (r140 E) (l16 E) (n129 E))) (add_of (r142 E) (l11 E) (l17 E))) (mul_of (r145 E) (t25 E) (mul_of (r144 E) (t26 E) (t26 E)))).trans (e2 (u 3) (u 9) (u 4) (u 10) (u 2) (u 6) (s 0) (u 7)))))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : ((x0 - x1) - (x2 * (x3 * (x4 * (196133/20000:ℝ))))) = ((x0 - x1) - (((x4 * (196133/20000:ℝ)) * x3) * x2)) := by field_identity
theorem t23 (E : Eqs s u f) : f 23 = (c1 s u) := ((sub_of (r23 E) (sub_of (r18 E) (l11 E) (l17 E)) (mul_of (r22 E) (l0 E) (mul_of (r21 E) (l15 E) (mul_of (r20 E) (l12 E) (n19 E))))).trans (e3 (u 4) (u 10) (s 0) (u 8) (u 5)))
theorem e4 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * x1) * (((x2 * x3) * x4)⁻¹)) = ((x0 * x1) / ((x2 * x3) * x4)) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c2 s u) := ((mul_of (r29 E) (mul_of (r24 E) (l10 E) (t23 E)) (rcp_of (r28 E) (mul_of (r27 E) (t25 E) (t26 E)))).trans (e4 (u 3) (c1 s u) (u 2) (u 6) (c0 s u)))
noncomputable def p148 (s u : ℕ → ℝ) : ℝ := (-(u 9))
theorem t148 (E : Eqs s u f) : f 148 = (p148 s u) := (neg_of (r148 E) (l16 E))
theorem e5 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - x2) = (((-x1) * x0) - x2) := by field_identity
theorem g31 (E : Eqs s u f) : ¬(f 38 < f 150) ↔ (((-(u 9)) * (c2 s u)) ≤ (s 0)) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((sub_of (r150 E) (mul_of (r149 E) (t29 E) (t148 E)) (l0 E)).trans (e5 (c2 s u) (u 9) (s 0)))))
noncomputable def p30 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c2 s u))
theorem t30 (E : Eqs s u f) : f 30 = (p30 s u) := (mul_of (r30 E) (l16 E) (t29 E))
theorem g32 (E : Eqs s u f) : ¬(f 38 < f 155) ↔ (((u 9) * (c2 s u)) ≤ ((1/2:ℝ) - (s 0))) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r155 E) (t30 E) (sub_of (r154 E) (n42 E) (l0 E)))))
theorem e6 (x0 x1 x2 x3 : ℝ) : (x0 * (x1 * (x2 * (-x3)))) = ((((-x3) * x2) * x1) * x0) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c3 s u) := ((mul_of (r35 E) (t29 E) (mul_of (r34 E) (l8 E) (mul_of (r33 E) (l12 E) (neg_of (r32 E) (l9 E))))).trans (e6 (c2 s u) (u 1) (u 5) (u 2)))
theorem e7 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - (x2 - (1/50:ℝ))) = (((-x1) * x0) - (x2 - (1/50:ℝ))) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 38 < f 161) ↔ (((-(u 9)) * (c3 s u)) ≤ ((s 1) - (1/50:ℝ))) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff ((sub_of (r161 E) (mul_of (r159 E) (t35 E) (t148 E)) (sub_of (r160 E) (l1 E) (n45 E))).trans (e7 (c3 s u) (u 9) (s 1)))))
noncomputable def p36 (s u : ℕ → ℝ) : ℝ := ((u 9) * (c3 s u))
theorem t36 (E : Eqs s u f) : f 36 = (p36 s u) := (mul_of (r36 E) (l16 E) (t35 E))
theorem g34 (E : Eqs s u f) : ¬(f 38 < f 166) ↔ (((u 9) * (c3 s u)) ≤ ((5:ℝ) - (s 1))) := ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r166 E) (t36 E) (sub_of (r165 E) (n49 E) (l1 E)))))
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (1/2:ℝ) := abs_le_of (r170 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (5:ℝ) := abs_le_of (r171 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (11/2:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (1:ℝ) := abs_le_of (r173 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (13/2:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (0:ℝ) := abs_le_of (r175 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (13/2:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (1/2:ℝ) := abs_le_of (r177 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (7:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (1/200:ℝ) := abs_le_of (r179 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (1401/200:ℝ) := add_bound (r180 E) (m178 E h) (m179 E h) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (9/10:ℝ) := abs_le_of (r181 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (1581/200:ℝ) := add_bound (r182 E) (m180 E h) (m181 E h) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (1/1000000000:ℝ) := abs_le_of (r183 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (7905000001/1000000000:ℝ) := add_bound (r184 E) (m182 E h) (m183 E h) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (5000:ℝ) := abs_le_of (r185 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (5007905000001/1000000000:ℝ) := add_bound (r186 E) (m184 E h) (m185 E h) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (1300:ℝ) := abs_le_of (r187 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (6307905000001/1000000000:ℝ) := add_bound (r188 E) (m186 E h) (m187 E h) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (1/50:ℝ) := abs_le_of (r189 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (6307925000001/1000000000:ℝ) := add_bound (r190 E) (m188 E h) (m189 E h) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (1/10:ℝ) := abs_le_of (r191 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (6308025000001/1000000000:ℝ) := add_bound (r192 E) (m190 E h) (m191 E h) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (1:ℝ) := abs_le_of (r193 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (6309025000001/1000000000:ℝ) := add_bound (r194 E) (m192 E h) (m193 E h) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (2:ℝ) := abs_le_of (r195 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (6311025000001/1000000000:ℝ) := add_bound (r196 E) (m194 E h) (m195 E h) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (3000:ℝ) := abs_le_of (r197 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m198 (E : Eqs s u f) (h : Valid s u) : f 198 ≤ (9311025000001/1000000000:ℝ) := add_bound (r198 E) (m196 E h) (m197 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P205 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q43) (And.intro ((g1 E).1 q42) (And.intro ((g2 E).1 q45) (And.intro ((g3 E).1 q44) (And.intro ((g4 E).1 q47) (And.intro ((g5 E).1 q46) (And.intro ((g6 E).1 q49) ((g7 E).1 q48)))))))) (And.intro (And.intro ((g8 E).1 q51) (And.intro ((g9 E).1 q50) (And.intro ((g10 E).1 q53) (And.intro ((g11 E).1 q52) (And.intro ((g12 E).1 q55) (And.intro ((g13 E).1 q54) (And.intro ((g14 E).1 q57) ((g15 E).1 q56)))))))) (And.intro (And.intro ((g16 E).1 q59) (And.intro ((g17 E).1 q58) (And.intro ((g18 E).1 q61) (And.intro ((g19 E).1 q60) (And.intro ((g20 E).1 q63) (And.intro ((g21 E).1 q62) (And.intro ((g22 E).1 q65) ((g23 E).1 q64)))))))) (And.intro ((g24 E).1 q67) (And.intro ((g25 E).1 q66) (And.intro ((g26 E).1 q69) ((g27 E).1 q68))))))) (And.intro ((g28 E).1 q4) (And.intro ((g29 E).1 q2) (And.intro ((g30 E).1 q14) (And.intro ((g31 E).1 q13) (And.intro ((g32 E).1 q11) (And.intro ((g33 E).1 q9) ((g34 E).1 q7))))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P205 f := by
  have v44 : P44 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v51 : P51 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v52 : P52 f := And.intro v44 v51
  have v57 : P57 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v58 : P58 f := And.intro v52 v57
  have v64 : P64 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v65 : P65 f := And.intro v58 v64
  have v72 : P72 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v73 : P73 f := And.intro v65 v72
  have v80 : P80 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v81 : P81 f := And.intro v73 v80
  have v88 : P88 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v89 : P89 f := And.intro v81 v88
  have v96 : P96 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v97 : P97 f := And.intro v89 v96
  have v104 : P104 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v105 : P105 f := And.intro v97 v104
  have v111 : P111 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v112 : P112 f := And.intro v105 v111
  have v118 : P118 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v119 : P119 f := And.intro v112 v118
  have v124 : P124 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v125 : P125 f := And.intro v119 v124
  have v131 : P131 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v132 : P132 f := And.intro v125 v131
  have v138 : P138 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v139 : P139 f := And.intro v132 v138
  have v147 : P147 f := And.intro ((g30 E).2 h.2.2.2.1) v139
  have v153 : P153 f := And.intro v147 ((g31 E).2 h.2.2.2.2.1)
  have v158 : P158 f := And.intro v153 ((g32 E).2 h.2.2.2.2.2.1)
  have v164 : P164 f := And.intro v158 ((g33 E).2 h.2.2.2.2.2.2.1)
  have v169 : P169 f := And.intro v164 ((g34 E).2 h.2.2.2.2.2.2.2)
  have v203 : P203 f := And.intro ((g28 E).2 h.2.1) ((gt_zero (n38 E) rfl).2 (fits (r200 E) (n199 E) (m198 E h) (by norm_num)))
  have v204 : P204 f := And.intro ((g29 E).2 h.2.2.1) v203
  have v205 : P205 f := And.intro v204 v169
  exact v205
theorem valid (E : Eqs s u f) : f 38 < f 205 ↔ Valid s u :=
  ((gt_zero (n38 E) rfl).trans (says_pos (b205 E))).trans ⟨back E, forth E⟩
theorem t31 (E : Eqs s u f) : f 31 = (c4 s u) := (add_of (r31 E) (l0 E) (t30 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 206 = (c6 s u) := (pick_yes (r206 E) (valid E) h).trans (t31 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 206 = (s 0) := (pick_no (r206 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t207 (E : Eqs s u f) : f 207 = (c7 s u) := (add_of (r207 E) (l1 E) (t36 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 208 = (c7 s u) := (pick_yes (r208 E) (valid E) h).trans (t207 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 208 = (s 1) := (pick_no (r208 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e8 (x0 x1 x2 x3 : ℝ) : (x0 * (x1 * (x2 * x3))) = (((x2 * x3) * x1) * x0) := by field_identity
theorem t212 (E : Eqs s u f) : f 212 = (c5 s u) := ((mul_of (r212 E) (t31 E) (mul_of (r211 E) (l8 E) (mul_of (r210 E) (l9 E) (l12 E)))).trans (e8 (c4 s u) (u 1) (u 2) (u 5)))
theorem e9 (x0 x1 : ℝ) : ((196133/20000:ℝ) * (x0 + x1)) = ((x0 + x1) * (196133/20000:ℝ)) := by field_identity
theorem t214 (E : Eqs s u f) : f 214 = (c9 s u) := ((mul_of (r214 E) (n19 E) (add_of (r213 E) (l7 E) (t212 E))).trans (e9 (u 0) (c5 s u)))
theorem t216 (E : Eqs s u f) : f 216 = (c11 s u) := (unless_of (r216 E) ((not_congr (gt_zero (n38 E) rfl)).trans (le_iff (sub_of (r215 E) (n209 E) (t214 E)))) (l2 E) (n37 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 217 = (c11 s u) := (pick_yes (r217 E) (valid E) h).trans (t216 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 217 = (s 2) := (pick_no (r217 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 218 = (c8 s u) := (pick_yes (r218 E) (valid E) h).trans (t212 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 218 = (s 3) := (pick_no (r218 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 219 = (c9 s u) := (pick_yes (r219 E) (valid E) h).trans (t214 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 219 = (s 4) := (pick_no (r219 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t222 (E : Eqs s u f) : f 222 = (c10 s u) := ((mul_of (r222 E) (t29 E) (mul_of (r221 E) (t23 E) (mul_of (r220 E) (l8 E) (l9 E)))).trans (e8 (c2 s u) (c1 s u) (u 1) (u 2)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 223 = (c10 s u) := (pick_yes (r223 E) (valid E) h).trans (t222 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 223 = (s 5) := (pick_no (r223 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 224 = (0:ℝ) := (pick_yes (r224 E) (valid E) h).trans (n38 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 224 = (1:ℝ) := (pick_no (r224 E) (valid E) h).trans (n37 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 55165111681678267803910724720097911301055060965879922616447700005814272 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 12004984186006523831296847042494970277914672349712986091092451262464 k = true → prog.defR s u k := closed_sound (C := 12004984186006523831296847042494970277914672349712986091092451262464) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r27 (eqs s u)) (t25 (eqs s u)) (t26 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p25 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/10000:ℝ)) h.1.2.2.1.2.2.1))) (show (0:ℝ) < (c0 s u) from (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) h.1.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) h.1.2.2.1.2.2.2.2.1)))))) trivial) trivial
theorem d153 (s u : ℕ → ℝ) : prog.defR s u 153 := (defR_ite (k := 135) (c := .gt) (a := 147) (b := 38) (x := 152) (y := 38) wf (by decide +kernel) (by decide +kernel) (dU s u 147 (by decide +kernel) (by decide +kernel)) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 11061169618471189078201716263233587720356626432) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r27 (eqs s u)) (t25 (eqs s u)) (t26 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p25 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/10000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).2.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g0 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).2.1.1.1.1.1.1.1.1.1.1.1.1.1.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b147 (eqs s u)))).1 t0).2.1.1.1.2.2))))))) trivial) trivial 152 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 38 (by decide +kernel) (by decide +kernel))))
theorem d158 (s u : ℕ → ℝ) : prog.defR s u 158 := (defR_ite (k := 140) (c := .gt) (a := 153) (b := 38) (x := 157) (y := 38) wf (by decide +kernel) (by decide +kernel) (d153 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 342539446249430371453988632667878837544369782784) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r27 (eqs s u)) (t25 (eqs s u)) (t26 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p25 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/10000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.2.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g0 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b153 (eqs s u)))).1 t0).1.2.1.1.1.2.2))))))) trivial) trivial 157 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 38 (by decide +kernel) (by decide +kernel))))
theorem d164 (s u : ℕ → ℝ) : prog.defR s u 164 := (defR_ite (k := 146) (c := .gt) (a := 158) (b := 38) (x := 163) (y := 38) wf (by decide +kernel) (by decide +kernel) (d158 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 22653632190552171722127379478594749214113237041152) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r27 (eqs s u)) (t25 (eqs s u)) (t26 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p25 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b158 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/10000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b158 (eqs s u)))).1 t0).1.1.2.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g0 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b158 (eqs s u)))).1 t0).1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b158 (eqs s u)))).1 t0).1.1.2.1.1.1.2.2))))))) trivial) trivial 163 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 38 (by decide +kernel) (by decide +kernel))))
theorem d169 (s u : ℕ → ℝ) : prog.defR s u 169 := (defR_ite (k := 151) (c := .gt) (a := 164) (b := 38) (x := 168) (y := 38) wf (by decide +kernel) (by decide +kernel) (d164 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 701520785918833400737768719703815849998344108376064) (K := []) (N := [27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (mul_of (r27 (eqs s u)) (t25 (eqs s u)) (t26 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (p25 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (3/10000:ℝ)) ((g18 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.2.2)))) (show (0:ℝ) < (c0 s u) from (add_pos_of_nonneg_of_pos (le_trans (le_refl (0:ℝ)) ((g0 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n38 (eqs s u)) rfl).trans (says_pos (b164 (eqs s u)))).1 t0).1.1.1.2.1.1.1.2.2))))))) trivial) trivial 168 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 38 (by decide +kernel) (by decide +kernel))))
theorem d205 (s u : ℕ → ℝ) : prog.defR s u 205 := (defR_ite (k := 187) (c := .gt) (a := 204) (b := 38) (x := 169) (y := 38) wf (by decide +kernel) (by decide +kernel) (dU s u 204 (by decide +kernel) (by decide +kernel)) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t0 => (d169 s u)) (fun t0 => (dU s u 38 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 31 := dV h 31 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 188) (c := .gt) (a := 205) (b := 38) (x := 31) (y := 0) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 207 := dV h 207 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 190) (c := .gt) (a := 205) (b := 38) (x := 207) (y := 1) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 216 := dV h 216 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 199) (c := .gt) (a := 205) (b := 38) (x := 216) (y := 2) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 212 := dV h 212 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 200) (c := .gt) (a := 205) (b := 38) (x := 212) (y := 3) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 214 := dV h 214 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 201) (c := .gt) (a := 205) (b := 38) (x := 214) (y := 4) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 222 := dV h 222 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 205) (c := .gt) (a := 205) (b := 38) (x := 222) (y := 5) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 38 := dV h 38 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 206) (c := .gt) (a := 205) (b := 38) (x := 38) (y := 37) wf (by decide +kernel) (by decide +kernel) (d205 s u) (dU s u 38 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 37 (by decide +kernel) (by decide +kernel)))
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
