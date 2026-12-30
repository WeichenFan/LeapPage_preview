import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract archard_wear, SHA-256 5716589b3edd8f68dee5f09939b91ecfb75f04fa8e81d66a2e24ab2da783b7dd. `s j` are the states, `u k` the inputs:
(s 0) h
(s 1) T
(s 2) worn_out
(s 3) F_fric
(s 4) P_fric
(s 5) invalid
(u 0) A_pad
(u 1) H_hard
(u 2) K_wear
(u 3) beta_T
(u 4) T_ref
(u 5) h_max
(u 6) mu
(u 7) C_th
(u 8) G_th
(u 9) Ta
(u 10) dt
(u 11) Fn
(u 12) v
-/

/-- speed -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (abs (u 12))
/-- K_eff -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 2) * ((1:ℝ) + ((u 3) * ((s 1) - (u 4)))))
/-- wear_rate -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((((c1 s u) * (u 11)) * (c0 s u)) / ((u 1) * (u 0)))
/-- P_heat -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((u 6) * (u 11)) * (c0 s u))
/-- Q_cool -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((u 8) * ((s 1) - (u 9)))
/-- next.h -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 10) * (c2 s u)))
/-- next.T -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 10) * (((c3 s u) - (c4 s u)) / (u 7))))
/-- next.F_fric -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((-(u 6)) * (u 11)) * (sel ((0:ℝ) < (u 12)) (1:ℝ) (sel ((u 12) < (0:ℝ)) (-1:ℝ) (0:ℝ))))
/-- next.P_fric -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.worn_out -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (sel ((u 5) ≤ (c5 s u)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/10:ℝ)) ∧ ((200:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1000:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1000000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (100000000000:ℝ)) ∧ ((1/1000000000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/10:ℝ)) ∧ ((0:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/50:ℝ)) ∧ ((250:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (400:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/1000000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/20:ℝ)) ∧ ((0:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (2:ℝ)) ∧ ((1/10:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1000000:ℝ)) ∧ ((0:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (1000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((200:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (400:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (10:ℝ)) ∧ ((0:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (1000000:ℝ)) ∧ ((-100:ℝ) ≤ (u 12)) ∧ ((u 12) ≤ (100:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (0:ℝ)) ∧ ((1/10:ℝ) ≤ ((1:ℝ) + ((u 3) * ((s 1) - (u 4))))) ∧ (((u 10) * (u 8)) ≤ (u 7))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c5 s u), (c6 s u), (c9 s u), (c7 s u), (c8 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨6, 13, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 1 10,
    .bin .mul 9 20,
    .bin .add 19 21,
    .bin .mul 8 22,
    .bin .mul 17 23,
    .una .abs 18,
    .bin .mul 24 25,
    .bin .mul 6 7,
    .una .rcp 27,
    .bin .mul 26 28,
    .bin .mul 16 29,
    .bin .add 0 30,
    .una .neg 12,
    .lit 0x0000000000000000 (0) 1,
    .una .neg 0,
    .ite .gt 34 33 19 33,
    .bin .sub 19 35,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 0 37,
    .ite .gt 38 33 33 36,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 40 1,
    .ite .gt 41 33 19 33,
    .bin .sub 19 42,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 1 44,
    .ite .gt 45 33 33 43,
    .ite .gt 39 33 46 33,
    .una .neg 2,
    .ite .gt 48 33 19 33,
    .bin .sub 19 49,
    .bin .sub 2 19,
    .ite .gt 51 33 33 50,
    .ite .gt 47 33 52 33,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 54 6,
    .ite .gt 55 33 19 33,
    .bin .sub 19 56,
    .bin .sub 6 19,
    .ite .gt 58 33 33 57,
    .ite .gt 53 33 59 33,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 61 7,
    .ite .gt 62 33 19 33,
    .bin .sub 19 63,
    .lit 0x42374876e8000000 (100000000000) 1,
    .bin .sub 7 65,
    .ite .gt 66 33 33 64,
    .ite .gt 60 33 67 33,
    .lit 0x3e112e0be826d695 (1) 1000000000,
    .bin .sub 69 8,
    .ite .gt 70 33 19 33,
    .bin .sub 19 71,
    .bin .sub 8 37,
    .ite .gt 73 33 33 72,
    .ite .gt 68 33 74 33,
    .una .neg 9,
    .ite .gt 76 33 19 33,
    .bin .sub 19 77,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 9 79,
    .ite .gt 80 33 33 78,
    .ite .gt 75 33 81 33,
    .lit 0x406f400000000000 (250) 1,
    .bin .sub 83 10,
    .ite .gt 84 33 19 33,
    .bin .sub 19 85,
    .lit 0x4079000000000000 (400) 1,
    .bin .sub 10 87,
    .ite .gt 88 33 33 86,
    .ite .gt 82 33 89 33,
    .bin .sub 54 11,
    .ite .gt 91 33 19 33,
    .bin .sub 19 92,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 11 94,
    .ite .gt 95 33 33 93,
    .ite .gt 90 33 96 33,
    .ite .gt 32 33 19 33,
    .bin .sub 19 98,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 12 100,
    .ite .gt 101 33 33 99,
    .ite .gt 97 33 102 33,
    .bin .sub 37 13,
    .ite .gt 104 33 19 33,
    .bin .sub 19 105,
    .bin .sub 13 61,
    .ite .gt 107 33 33 106,
    .ite .gt 103 33 108 33,
    .una .neg 14,
    .ite .gt 110 33 19 33,
    .bin .sub 19 111,
    .bin .sub 14 44,
    .ite .gt 113 33 33 112,
    .ite .gt 109 33 114 33,
    .bin .sub 40 15,
    .ite .gt 116 33 19 33,
    .bin .sub 19 117,
    .bin .sub 15 87,
    .ite .gt 119 33 33 118,
    .ite .gt 115 33 120 33,
    .bin .sub 54 16,
    .ite .gt 122 33 19 33,
    .bin .sub 19 123,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 16 125,
    .ite .gt 126 33 33 124,
    .ite .gt 121 33 127 33,
    .una .neg 17,
    .ite .gt 129 33 19 33,
    .bin .sub 19 130,
    .bin .sub 17 61,
    .ite .gt 132 33 33 131,
    .ite .gt 128 33 133 33,
    .lit 0x4059000000000000 (100) 1,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 136 18,
    .ite .gt 137 33 19 33,
    .bin .sub 19 138,
    .bin .sub 18 135,
    .ite .gt 140 33 33 139,
    .ite .gt 134 33 141 33,
    .bin .sub 37 22,
    .ite .gt 143 33 33 142,
    .bin .mul 14 16,
    .bin .sub 145 13,
    .ite .gt 146 33 33 144,
    .una .abs 0,
    .una .abs 1,
    .bin .add 148 149,
    .una .abs 2,
    .bin .add 150 151,
    .una .abs 5,
    .bin .add 152 153,
    .una .abs 6,
    .bin .add 154 155,
    .una .abs 7,
    .bin .add 156 157,
    .una .abs 8,
    .bin .add 158 159,
    .una .abs 9,
    .bin .add 160 161,
    .una .abs 10,
    .bin .add 162 163,
    .una .abs 11,
    .bin .add 164 165,
    .una .abs 12,
    .bin .add 166 167,
    .una .abs 13,
    .bin .add 168 169,
    .una .abs 14,
    .bin .add 170 171,
    .una .abs 15,
    .bin .add 172 173,
    .una .abs 16,
    .bin .add 174 175,
    .una .abs 17,
    .bin .add 176 177,
    .bin .add 25 178,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 180 179,
    .ite .gt 181 33 19 33,
    .una .neg 5,
    .ite .gt 183 33 33 182,
    .ite .gt 5 33 33 184,
    .ite .gt 185 33 147 33,
    .ite .gt 186 33 31 0,
    .bin .mul 12 17,
    .bin .mul 25 188,
    .bin .sub 1 15,
    .bin .mul 14 190,
    .bin .sub 189 191,
    .una .rcp 13,
    .bin .mul 192 193,
    .bin .mul 16 194,
    .bin .add 1 195,
    .ite .gt 186 33 196 1,
    .bin .sub 11 31,
    .ite .gt 198 33 2 19,
    .ite .gt 186 33 199 2,
    .bin .mul 17 32,
    .lit 0xbff0000000000000 (-1) 1,
    .ite .lt 18 33 202 33,
    .ite .gt 18 33 19 203,
    .bin .mul 201 204,
    .ite .gt 186 33 205 3,
    .ite .gt 186 33 189 4,
    .ite .gt 186 33 33 19,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936],
  [187, 197, 200, 206, 207, 208], [⟨.ge, 0, 33⟩, ⟨.le, 0, 209⟩, ⟨.ge, 1, 40⟩, ⟨.le, 1, 44⟩, ⟨.ge, 2, 33⟩, ⟨.le, 2, 19⟩, ⟨.ge, 5, 33⟩, ⟨.le, 5, 33⟩, ⟨.ge, 6, 210⟩, ⟨.le, 6, 19⟩, ⟨.ge, 7, 61⟩, ⟨.le, 7, 65⟩, ⟨.ge, 8, 211⟩, ⟨.le, 8, 209⟩, ⟨.ge, 9, 33⟩, ⟨.le, 9, 212⟩, ⟨.ge, 10, 83⟩, ⟨.le, 10, 87⟩, ⟨.ge, 11, 210⟩, ⟨.le, 11, 213⟩, ⟨.ge, 12, 33⟩, ⟨.le, 12, 100⟩, ⟨.ge, 13, 209⟩, ⟨.le, 13, 61⟩, ⟨.ge, 14, 33⟩, ⟨.le, 14, 44⟩, ⟨.ge, 15, 40⟩, ⟨.le, 15, 87⟩, ⟨.ge, 16, 210⟩, ⟨.le, 16, 125⟩, ⟨.ge, 17, 33⟩, ⟨.le, 17, 61⟩, ⟨.ge, 18, 136⟩, ⟨.le, 18, 135⟩]⟩

def B0 : List Node := [.lit 0x3ff0000000000000 (1) 1, .bin .sub 1 10, .bin .mul 9 20, .bin .add 19 21, .bin .mul 8 22, .bin .mul 17 23, .una .abs 18, .bin .mul 24 25, .bin .mul 6 7, .una .rcp 27, .bin .mul 26 28, .bin .mul 16 29, .bin .add 0 30, .una .neg 12, .lit 0x0000000000000000 (0) 1, .una .neg 0, .ite .gt 34 33 19 33, .bin .sub 19 35, .lit 0x3fb999999999999a (1) 10, .bin .sub 0 37, .ite .gt 38 33 33 36, .lit 0x4069000000000000 (200) 1, .bin .sub 40 1, .ite .gt 41 33 19 33, .bin .sub 19 42]
def B1 : List Node := [.lit 0x408f400000000000 (1000) 1, .bin .sub 1 44, .ite .gt 45 33 33 43, .ite .gt 39 33 46 33, .una .neg 2, .ite .gt 48 33 19 33, .bin .sub 19 49, .bin .sub 2 19, .ite .gt 51 33 33 50, .ite .gt 47 33 52 33, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 54 6, .ite .gt 55 33 19 33, .bin .sub 19 56, .bin .sub 6 19, .ite .gt 58 33 33 57, .ite .gt 53 33 59 33, .lit 0x412e848000000000 (1000000) 1, .bin .sub 61 7, .ite .gt 62 33 19 33, .bin .sub 19 63, .lit 0x42374876e8000000 (100000000000) 1, .bin .sub 7 65, .ite .gt 66 33 33 64, .ite .gt 60 33 67 33]
def B2 : List Node := [.lit 0x3e112e0be826d695 (1) 1000000000, .bin .sub 69 8, .ite .gt 70 33 19 33, .bin .sub 19 71, .bin .sub 8 37, .ite .gt 73 33 33 72, .ite .gt 68 33 74 33, .una .neg 9, .ite .gt 76 33 19 33, .bin .sub 19 77, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 9 79, .ite .gt 80 33 33 78, .ite .gt 75 33 81 33, .lit 0x406f400000000000 (250) 1, .bin .sub 83 10, .ite .gt 84 33 19 33, .bin .sub 19 85, .lit 0x4079000000000000 (400) 1, .bin .sub 10 87, .ite .gt 88 33 33 86, .ite .gt 82 33 89 33, .bin .sub 54 11, .ite .gt 91 33 19 33, .bin .sub 19 92]
def B3 : List Node := [.lit 0x3fa999999999999a (1) 20, .bin .sub 11 94, .ite .gt 95 33 33 93, .ite .gt 90 33 96 33, .ite .gt 32 33 19 33, .bin .sub 19 98, .lit 0x4000000000000000 (2) 1, .bin .sub 12 100, .ite .gt 101 33 33 99, .ite .gt 97 33 102 33, .bin .sub 37 13, .ite .gt 104 33 19 33, .bin .sub 19 105, .bin .sub 13 61, .ite .gt 107 33 33 106, .ite .gt 103 33 108 33, .una .neg 14, .ite .gt 110 33 19 33, .bin .sub 19 111, .bin .sub 14 44, .ite .gt 113 33 33 112, .ite .gt 109 33 114 33, .bin .sub 40 15, .ite .gt 116 33 19 33, .bin .sub 19 117]
def B4 : List Node := [.bin .sub 15 87, .ite .gt 119 33 33 118, .ite .gt 115 33 120 33, .bin .sub 54 16, .ite .gt 122 33 19 33, .bin .sub 19 123, .lit 0x4024000000000000 (10) 1, .bin .sub 16 125, .ite .gt 126 33 33 124, .ite .gt 121 33 127 33, .una .neg 17, .ite .gt 129 33 19 33, .bin .sub 19 130, .bin .sub 17 61, .ite .gt 132 33 33 131, .ite .gt 128 33 133 33, .lit 0x4059000000000000 (100) 1, .lit 0xc059000000000000 (-100) 1, .bin .sub 136 18, .ite .gt 137 33 19 33, .bin .sub 19 138, .bin .sub 18 135, .ite .gt 140 33 33 139, .ite .gt 134 33 141 33, .bin .sub 37 22]
def B5 : List Node := [.ite .gt 143 33 33 142, .bin .mul 14 16, .bin .sub 145 13, .ite .gt 146 33 33 144, .una .abs 0, .una .abs 1, .bin .add 148 149, .una .abs 2, .bin .add 150 151, .una .abs 5, .bin .add 152 153, .una .abs 6, .bin .add 154 155, .una .abs 7, .bin .add 156 157, .una .abs 8, .bin .add 158 159, .una .abs 9, .bin .add 160 161, .una .abs 10, .bin .add 162 163, .una .abs 11, .bin .add 164 165, .una .abs 12, .bin .add 166 167]
def B6 : List Node := [.una .abs 13, .bin .add 168 169, .una .abs 14, .bin .add 170 171, .una .abs 15, .bin .add 172 173, .una .abs 16, .bin .add 174 175, .una .abs 17, .bin .add 176 177, .bin .add 25 178, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 180 179, .ite .gt 181 33 19 33, .una .neg 5, .ite .gt 183 33 33 182, .ite .gt 5 33 33 184, .ite .gt 185 33 147 33, .ite .gt 186 33 31 0, .bin .mul 12 17, .bin .mul 25 188, .bin .sub 1 15, .bin .mul 14 190, .bin .sub 189 191, .una .rcp 13]
def B7 : List Node := [.bin .mul 192 193, .bin .mul 16 194, .bin .add 1 195, .ite .gt 186 33 196 1, .bin .sub 11 31, .ite .gt 198 33 2 19, .ite .gt 186 33 199 2, .bin .mul 17 32, .lit 0xbff0000000000000 (-1) 1, .ite .lt 18 33 202 33, .ite .gt 18 33 19 203, .bin .mul 201 204, .ite .gt 186 33 205 3, .ite .gt 186 33 189 4, .ite .gt 186 33 33 19, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936]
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
  input : ∀ k < 13, f (6 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 19 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = f 1 - f 10 ∧ f 21 = f 9 * f 20 ∧ f 22 = f 19 + f 21 ∧ f 23 = f 8 * f 22 ∧ f 24 = f 17 * f 23 ∧ f 25 = |f 18| ∧ f 26 = f 24 * f 25 ∧ f 27 = f 6 * f 7 ∧ f 28 = (f 27)⁻¹ ∧ f 29 = f 26 * f 28 ∧ f 30 = f 16 * f 29 ∧ f 31 = f 0 + f 30 ∧ f 32 = -f 12 ∧ f 33 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 34 = -f 0 ∧ f 35 = sel (f 33 < f 34) (f 19) (f 33) ∧ f 36 = f 19 - f 35 ∧ f 37 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 38 = f 0 - f 37 ∧ f 39 = sel (f 33 < f 38) (f 33) (f 36) ∧ f 40 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 41 = f 40 - f 1 ∧ f 42 = sel (f 33 < f 41) (f 19) (f 33) ∧ f 43 = f 19 - f 42 ∧ True := (k0 E).1
theorem r19 (E : Eqs s u f) : f 19 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r20 (E : Eqs s u f) : f 20 = f 1 - f 10 := (S0 E).2.1
theorem r21 (E : Eqs s u f) : f 21 = f 9 * f 20 := (S0 E).2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 19 + f 21 := (S0 E).2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 8 * f 22 := (S0 E).2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 17 * f 23 := (S0 E).2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = |f 18| := (S0 E).2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 24 * f 25 := (S0 E).2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 6 * f 7 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (f 27)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 26 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 16 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 0 + f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = -f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = -f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 33 < f 34) (f 19) (f 33) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 19 - f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 0 - f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 33 < f 38) (f 33) (f 36) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 40 - f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 33 < f 41) (f 19) (f 33) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 19 - f 42 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 44 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = f 1 - f 44 ∧ f 46 = sel (f 33 < f 45) (f 33) (f 43) ∧ f 47 = sel (f 33 < f 39) (f 46) (f 33) ∧ f 48 = -f 2 ∧ f 49 = sel (f 33 < f 48) (f 19) (f 33) ∧ f 50 = f 19 - f 49 ∧ f 51 = f 2 - f 19 ∧ f 52 = sel (f 33 < f 51) (f 33) (f 50) ∧ f 53 = sel (f 33 < f 47) (f 52) (f 33) ∧ f 54 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 55 = f 54 - f 6 ∧ f 56 = sel (f 33 < f 55) (f 19) (f 33) ∧ f 57 = f 19 - f 56 ∧ f 58 = f 6 - f 19 ∧ f 59 = sel (f 33 < f 58) (f 33) (f 57) ∧ f 60 = sel (f 33 < f 53) (f 59) (f 33) ∧ f 61 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 62 = f 61 - f 7 ∧ f 63 = sel (f 33 < f 62) (f 19) (f 33) ∧ f 64 = f 19 - f 63 ∧ f 65 = (((100000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 66 = f 7 - f 65 ∧ f 67 = sel (f 33 < f 66) (f 33) (f 64) ∧ f 68 = sel (f 33 < f 60) (f 67) (f 33) ∧ True := (k1 E).1
theorem r44 (E : Eqs s u f) : f 44 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 1 - f 44 := (S1 E).2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 33 < f 45) (f 33) (f 43) := (S1 E).2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 33 < f 39) (f 46) (f 33) := (S1 E).2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = -f 2 := (S1 E).2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 33 < f 48) (f 19) (f 33) := (S1 E).2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 19 - f 49 := (S1 E).2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 2 - f 19 := (S1 E).2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 33 < f 51) (f 33) (f 50) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 33 < f 47) (f 52) (f 33) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 54 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 33 < f 55) (f 19) (f 33) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 19 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 6 - f 19 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 33 < f 58) (f 33) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 33 < f 53) (f 59) (f 33) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 61 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 33 < f 62) (f 19) (f 33) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 19 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = (((100000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 7 - f 65 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 33 < f 66) (f 33) (f 64) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 33 < f 60) (f 67) (f 33) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 69 = (((1) : ℤ) : ℝ) / ((1000000000 : ℕ) : ℝ) ∧ f 70 = f 69 - f 8 ∧ f 71 = sel (f 33 < f 70) (f 19) (f 33) ∧ f 72 = f 19 - f 71 ∧ f 73 = f 8 - f 37 ∧ f 74 = sel (f 33 < f 73) (f 33) (f 72) ∧ f 75 = sel (f 33 < f 68) (f 74) (f 33) ∧ f 76 = -f 9 ∧ f 77 = sel (f 33 < f 76) (f 19) (f 33) ∧ f 78 = f 19 - f 77 ∧ f 79 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 80 = f 9 - f 79 ∧ f 81 = sel (f 33 < f 80) (f 33) (f 78) ∧ f 82 = sel (f 33 < f 75) (f 81) (f 33) ∧ f 83 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = f 83 - f 10 ∧ f 85 = sel (f 33 < f 84) (f 19) (f 33) ∧ f 86 = f 19 - f 85 ∧ f 87 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 88 = f 10 - f 87 ∧ f 89 = sel (f 33 < f 88) (f 33) (f 86) ∧ f 90 = sel (f 33 < f 82) (f 89) (f 33) ∧ f 91 = f 54 - f 11 ∧ f 92 = sel (f 33 < f 91) (f 19) (f 33) ∧ f 93 = f 19 - f 92 ∧ True := (k2 E).1
theorem r69 (E : Eqs s u f) : f 69 = (((1) : ℤ) : ℝ) / ((1000000000 : ℕ) : ℝ) := (S2 E).1
theorem r70 (E : Eqs s u f) : f 70 = f 69 - f 8 := (S2 E).2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 33 < f 70) (f 19) (f 33) := (S2 E).2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 19 - f 71 := (S2 E).2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 8 - f 37 := (S2 E).2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 33 < f 73) (f 33) (f 72) := (S2 E).2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 33 < f 68) (f 74) (f 33) := (S2 E).2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = -f 9 := (S2 E).2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 33 < f 76) (f 19) (f 33) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 19 - f 77 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 9 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 33 < f 80) (f 33) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 33 < f 75) (f 81) (f 33) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 83 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 33 < f 84) (f 19) (f 33) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 19 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 10 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 33 < f 88) (f 33) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 33 < f 82) (f 89) (f 33) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 54 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 33 < f 91) (f 19) (f 33) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 19 - f 92 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 94 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 95 = f 11 - f 94 ∧ f 96 = sel (f 33 < f 95) (f 33) (f 93) ∧ f 97 = sel (f 33 < f 90) (f 96) (f 33) ∧ f 98 = sel (f 33 < f 32) (f 19) (f 33) ∧ f 99 = f 19 - f 98 ∧ f 100 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 101 = f 12 - f 100 ∧ f 102 = sel (f 33 < f 101) (f 33) (f 99) ∧ f 103 = sel (f 33 < f 97) (f 102) (f 33) ∧ f 104 = f 37 - f 13 ∧ f 105 = sel (f 33 < f 104) (f 19) (f 33) ∧ f 106 = f 19 - f 105 ∧ f 107 = f 13 - f 61 ∧ f 108 = sel (f 33 < f 107) (f 33) (f 106) ∧ f 109 = sel (f 33 < f 103) (f 108) (f 33) ∧ f 110 = -f 14 ∧ f 111 = sel (f 33 < f 110) (f 19) (f 33) ∧ f 112 = f 19 - f 111 ∧ f 113 = f 14 - f 44 ∧ f 114 = sel (f 33 < f 113) (f 33) (f 112) ∧ f 115 = sel (f 33 < f 109) (f 114) (f 33) ∧ f 116 = f 40 - f 15 ∧ f 117 = sel (f 33 < f 116) (f 19) (f 33) ∧ f 118 = f 19 - f 117 ∧ True := (k3 E).1
theorem r94 (E : Eqs s u f) : f 94 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S3 E).1
theorem r95 (E : Eqs s u f) : f 95 = f 11 - f 94 := (S3 E).2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 33 < f 95) (f 33) (f 93) := (S3 E).2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 33 < f 90) (f 96) (f 33) := (S3 E).2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 33 < f 32) (f 19) (f 33) := (S3 E).2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 19 - f 98 := (S3 E).2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 12 - f 100 := (S3 E).2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 33 < f 101) (f 33) (f 99) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 33 < f 97) (f 102) (f 33) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 37 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 33 < f 104) (f 19) (f 33) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 19 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 13 - f 61 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 33 < f 107) (f 33) (f 106) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 33 < f 103) (f 108) (f 33) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = -f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 33 < f 110) (f 19) (f 33) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 19 - f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 14 - f 44 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 33 < f 113) (f 33) (f 112) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 33 < f 109) (f 114) (f 33) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 40 - f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 33 < f 116) (f 19) (f 33) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 19 - f 117 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 119 = f 15 - f 87 ∧ f 120 = sel (f 33 < f 119) (f 33) (f 118) ∧ f 121 = sel (f 33 < f 115) (f 120) (f 33) ∧ f 122 = f 54 - f 16 ∧ f 123 = sel (f 33 < f 122) (f 19) (f 33) ∧ f 124 = f 19 - f 123 ∧ f 125 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 126 = f 16 - f 125 ∧ f 127 = sel (f 33 < f 126) (f 33) (f 124) ∧ f 128 = sel (f 33 < f 121) (f 127) (f 33) ∧ f 129 = -f 17 ∧ f 130 = sel (f 33 < f 129) (f 19) (f 33) ∧ f 131 = f 19 - f 130 ∧ f 132 = f 17 - f 61 ∧ f 133 = sel (f 33 < f 132) (f 33) (f 131) ∧ f 134 = sel (f 33 < f 128) (f 133) (f 33) ∧ f 135 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 136 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 137 = f 136 - f 18 ∧ f 138 = sel (f 33 < f 137) (f 19) (f 33) ∧ f 139 = f 19 - f 138 ∧ f 140 = f 18 - f 135 ∧ f 141 = sel (f 33 < f 140) (f 33) (f 139) ∧ f 142 = sel (f 33 < f 134) (f 141) (f 33) ∧ f 143 = f 37 - f 22 ∧ True := (k4 E).1
theorem r119 (E : Eqs s u f) : f 119 = f 15 - f 87 := (S4 E).1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 33 < f 119) (f 33) (f 118) := (S4 E).2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 33 < f 115) (f 120) (f 33) := (S4 E).2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 54 - f 16 := (S4 E).2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 33 < f 122) (f 19) (f 33) := (S4 E).2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 19 - f 123 := (S4 E).2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 16 - f 125 := (S4 E).2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 33 < f 126) (f 33) (f 124) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 33 < f 121) (f 127) (f 33) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = -f 17 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 33 < f 129) (f 19) (f 33) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 19 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 17 - f 61 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 33 < f 132) (f 33) (f 131) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 33 < f 128) (f 133) (f 33) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 136 - f 18 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 33 < f 137) (f 19) (f 33) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 19 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 18 - f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 33 < f 140) (f 33) (f 139) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 33 < f 134) (f 141) (f 33) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 37 - f 22 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 144 = sel (f 33 < f 143) (f 33) (f 142) ∧ f 145 = f 14 * f 16 ∧ f 146 = f 145 - f 13 ∧ f 147 = sel (f 33 < f 146) (f 33) (f 144) ∧ f 148 = |f 0| ∧ f 149 = |f 1| ∧ f 150 = f 148 + f 149 ∧ f 151 = |f 2| ∧ f 152 = f 150 + f 151 ∧ f 153 = |f 5| ∧ f 154 = f 152 + f 153 ∧ f 155 = |f 6| ∧ f 156 = f 154 + f 155 ∧ f 157 = |f 7| ∧ f 158 = f 156 + f 157 ∧ f 159 = |f 8| ∧ f 160 = f 158 + f 159 ∧ f 161 = |f 9| ∧ f 162 = f 160 + f 161 ∧ f 163 = |f 10| ∧ f 164 = f 162 + f 163 ∧ f 165 = |f 11| ∧ f 166 = f 164 + f 165 ∧ f 167 = |f 12| ∧ f 168 = f 166 + f 167 ∧ True := (k5 E).1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 33 < f 143) (f 33) (f 142) := (S5 E).1
theorem r145 (E : Eqs s u f) : f 145 = f 14 * f 16 := (S5 E).2.1
theorem r146 (E : Eqs s u f) : f 146 = f 145 - f 13 := (S5 E).2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 33 < f 146) (f 33) (f 144) := (S5 E).2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = |f 0| := (S5 E).2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = |f 1| := (S5 E).2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 148 + f 149 := (S5 E).2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = |f 2| := (S5 E).2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 150 + f 151 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = |f 5| := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 152 + f 153 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = |f 6| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 154 + f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = |f 7| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 156 + f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = |f 8| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 158 + f 159 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = |f 9| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 160 + f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = |f 10| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 162 + f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = |f 11| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 164 + f 165 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = |f 12| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 166 + f 167 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 169 = |f 13| ∧ f 170 = f 168 + f 169 ∧ f 171 = |f 14| ∧ f 172 = f 170 + f 171 ∧ f 173 = |f 15| ∧ f 174 = f 172 + f 173 ∧ f 175 = |f 16| ∧ f 176 = f 174 + f 175 ∧ f 177 = |f 17| ∧ f 178 = f 176 + f 177 ∧ f 179 = f 25 + f 178 ∧ f 180 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 181 = f 180 - f 179 ∧ f 182 = sel (f 33 < f 181) (f 19) (f 33) ∧ f 183 = -f 5 ∧ f 184 = sel (f 33 < f 183) (f 33) (f 182) ∧ f 185 = sel (f 33 < f 5) (f 33) (f 184) ∧ f 186 = sel (f 33 < f 185) (f 147) (f 33) ∧ f 187 = sel (f 33 < f 186) (f 31) (f 0) ∧ f 188 = f 12 * f 17 ∧ f 189 = f 25 * f 188 ∧ f 190 = f 1 - f 15 ∧ f 191 = f 14 * f 190 ∧ f 192 = f 189 - f 191 ∧ f 193 = (f 13)⁻¹ ∧ True := (k6 E).1
theorem r169 (E : Eqs s u f) : f 169 = |f 13| := (S6 E).1
theorem r170 (E : Eqs s u f) : f 170 = f 168 + f 169 := (S6 E).2.1
theorem r171 (E : Eqs s u f) : f 171 = |f 14| := (S6 E).2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 170 + f 171 := (S6 E).2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = |f 15| := (S6 E).2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 172 + f 173 := (S6 E).2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = |f 16| := (S6 E).2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 174 + f 175 := (S6 E).2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = |f 17| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 176 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 25 + f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 180 - f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 33 < f 181) (f 19) (f 33) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = -f 5 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 33 < f 183) (f 33) (f 182) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 33 < f 5) (f 33) (f 184) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 33 < f 185) (f 147) (f 33) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = sel (f 33 < f 186) (f 31) (f 0) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 12 * f 17 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 25 * f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 1 - f 15 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 14 * f 190 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = f 189 - f 191 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = (f 13)⁻¹ := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 194 = f 192 * f 193 ∧ f 195 = f 16 * f 194 ∧ f 196 = f 1 + f 195 ∧ f 197 = sel (f 33 < f 186) (f 196) (f 1) ∧ f 198 = f 11 - f 31 ∧ f 199 = sel (f 33 < f 198) (f 2) (f 19) ∧ f 200 = sel (f 33 < f 186) (f 199) (f 2) ∧ f 201 = f 17 * f 32 ∧ f 202 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 203 = sel (f 18 < f 33) (f 202) (f 33) ∧ f 204 = sel (f 33 < f 18) (f 19) (f 203) ∧ f 205 = f 201 * f 204 ∧ f 206 = sel (f 33 < f 186) (f 205) (f 3) ∧ f 207 = sel (f 33 < f 186) (f 189) (f 4) ∧ f 208 = sel (f 33 < f 186) (f 33) (f 19) ∧ f 209 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 210 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 211 = (((4835703278458517) : ℤ) : ℝ) / ((4835703278458516698824704 : ℕ) : ℝ) ∧ f 212 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 213 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ True := a7 E
theorem r194 (E : Eqs s u f) : f 194 = f 192 * f 193 := (S7 E).1
theorem r195 (E : Eqs s u f) : f 195 = f 16 * f 194 := (S7 E).2.1
theorem r196 (E : Eqs s u f) : f 196 = f 1 + f 195 := (S7 E).2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 33 < f 186) (f 196) (f 1) := (S7 E).2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 11 - f 31 := (S7 E).2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 33 < f 198) (f 2) (f 19) := (S7 E).2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 33 < f 186) (f 199) (f 2) := (S7 E).2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 17 * f 32 := (S7 E).2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 18 < f 33) (f 202) (f 33) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 33 < f 18) (f 19) (f 203) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 201 * f 204 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 33 < f 186) (f 205) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = sel (f 33 < f 186) (f 189) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = sel (f 33 < f 186) (f 33) (f 19) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = (((4835703278458517) : ℤ) : ℝ) / ((4835703278458516698824704 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l13 (E : Eqs s u f) : f 13 = (u 7) := E.input 7 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 8) := E.input 8 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 9) := E.input 9 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (u 10) := E.input 10 (by decide)
theorem l17 (E : Eqs s u f) : f 17 = (u 11) := E.input 11 (by decide)
theorem l18 (E : Eqs s u f) : f 18 = (u 12) := E.input 12 (by decide)
theorem n19 (E : Eqs s u f) : f 19 = (1:ℝ) := lit_of (r19 E) (by norm_num)
theorem n33 (E : Eqs s u f) : f 33 = (0:ℝ) := lit_of (r33 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (1/10:ℝ) := lit_of (r37 E) (by norm_num)
theorem n40 (E : Eqs s u f) : f 40 = (200:ℝ) := lit_of (r40 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (1000:ℝ) := lit_of (r44 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (1/1000000:ℝ) := lit_of (r54 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1000000:ℝ) := lit_of (r61 E) (by norm_num)
theorem n65 (E : Eqs s u f) : f 65 = (100000000000:ℝ) := lit_of (r65 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (1/1000000000:ℝ) := lit_of (r69 E) (by norm_num)
theorem n79 (E : Eqs s u f) : f 79 = (1/50:ℝ) := lit_of (r79 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (250:ℝ) := lit_of (r83 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (400:ℝ) := lit_of (r87 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (1/20:ℝ) := lit_of (r94 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (2:ℝ) := lit_of (r100 E) (by norm_num)
theorem n125 (E : Eqs s u f) : f 125 = (10:ℝ) := lit_of (r125 E) (by norm_num)
theorem n135 (E : Eqs s u f) : f 135 = (100:ℝ) := lit_of (r135 E) (by norm_num)
theorem n136 (E : Eqs s u f) : f 136 = (-100:ℝ) := lit_of (r136 E) (by norm_num)
theorem n180 (E : Eqs s u f) : f 180 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r180 E) (by norm_num)
theorem n202 (E : Eqs s u f) : f 202 = (-1:ℝ) := lit_of (r202 E) (by norm_num)
theorem n209 (E : Eqs s u f) : f 209 = (3602879701896397/36028797018963968:ℝ) := lit_of (r209 E) (by norm_num)
theorem n210 (E : Eqs s u f) : f 210 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r210 E) (by norm_num)
theorem n211 (E : Eqs s u f) : f 211 = (4835703278458517/4835703278458516698824704:ℝ) := lit_of (r211 E) (by norm_num)
theorem n212 (E : Eqs s u f) : f 212 = (5764607523034235/288230376151711744:ℝ) := lit_of (r212 E) (by norm_num)
theorem n213 (E : Eqs s u f) : f 213 = (3602879701896397/72057594037927936:ℝ) := lit_of (r213 E) (by norm_num)
def P35 (f : ℕ → ℝ) : Prop := (f 33 < f 34)
theorem b35 (E : Eqs s u f) : Says (f 35) (P35 f) := says_if (r35 E) (n19 E) (n33 E) Iff.rfl
def P36 (f : ℕ → ℝ) : Prop := ¬P35 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_not (r36 E) (n19 E) (b35 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 38) ∧ P36 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n33 E) (b36 E)
def P42 (f : ℕ → ℝ) : Prop := (f 33 < f 41)
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_if (r42 E) (n19 E) (n33 E) Iff.rfl
def P43 (f : ℕ → ℝ) : Prop := ¬P42 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_not (r43 E) (n19 E) (b42 E)
def P46 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 45) ∧ P43 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_and_not (r46 E) Iff.rfl (n33 E) (b43 E)
def P47 (f : ℕ → ℝ) : Prop := P39 f ∧ P46 f
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_and (r47 E) ((gt_zero (n33 E) rfl).trans (says_pos (b39 E))) (b46 E) (n33 E)
def P49 (f : ℕ → ℝ) : Prop := (f 33 < f 48)
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_if (r49 E) (n19 E) (n33 E) Iff.rfl
def P50 (f : ℕ → ℝ) : Prop := ¬P49 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_not (r50 E) (n19 E) (b49 E)
def P52 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 51) ∧ P50 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_and_not (r52 E) Iff.rfl (n33 E) (b50 E)
def P53 (f : ℕ → ℝ) : Prop := P47 f ∧ P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_and (r53 E) ((gt_zero (n33 E) rfl).trans (says_pos (b47 E))) (b52 E) (n33 E)
def P56 (f : ℕ → ℝ) : Prop := (f 33 < f 55)
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_if (r56 E) (n19 E) (n33 E) Iff.rfl
def P57 (f : ℕ → ℝ) : Prop := ¬P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_not (r57 E) (n19 E) (b56 E)
def P59 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 58) ∧ P57 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and_not (r59 E) Iff.rfl (n33 E) (b57 E)
def P60 (f : ℕ → ℝ) : Prop := P53 f ∧ P59 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_and (r60 E) ((gt_zero (n33 E) rfl).trans (says_pos (b53 E))) (b59 E) (n33 E)
def P63 (f : ℕ → ℝ) : Prop := (f 33 < f 62)
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_if (r63 E) (n19 E) (n33 E) Iff.rfl
def P64 (f : ℕ → ℝ) : Prop := ¬P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_not (r64 E) (n19 E) (b63 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 66) ∧ P64 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n33 E) (b64 E)
def P68 (f : ℕ → ℝ) : Prop := P60 f ∧ P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and (r68 E) ((gt_zero (n33 E) rfl).trans (says_pos (b60 E))) (b67 E) (n33 E)
def P71 (f : ℕ → ℝ) : Prop := (f 33 < f 70)
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_if (r71 E) (n19 E) (n33 E) Iff.rfl
def P72 (f : ℕ → ℝ) : Prop := ¬P71 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_not (r72 E) (n19 E) (b71 E)
def P74 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 73) ∧ P72 f
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_and_not (r74 E) Iff.rfl (n33 E) (b72 E)
def P75 (f : ℕ → ℝ) : Prop := P68 f ∧ P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and (r75 E) ((gt_zero (n33 E) rfl).trans (says_pos (b68 E))) (b74 E) (n33 E)
def P77 (f : ℕ → ℝ) : Prop := (f 33 < f 76)
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_if (r77 E) (n19 E) (n33 E) Iff.rfl
def P78 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_not (r78 E) (n19 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 80) ∧ P78 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n33 E) (b78 E)
def P82 (f : ℕ → ℝ) : Prop := P75 f ∧ P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and (r82 E) ((gt_zero (n33 E) rfl).trans (says_pos (b75 E))) (b81 E) (n33 E)
def P85 (f : ℕ → ℝ) : Prop := (f 33 < f 84)
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_if (r85 E) (n19 E) (n33 E) Iff.rfl
def P86 (f : ℕ → ℝ) : Prop := ¬P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_not (r86 E) (n19 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 88) ∧ P86 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n33 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := P82 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n33 E) rfl).trans (says_pos (b82 E))) (b89 E) (n33 E)
def P92 (f : ℕ → ℝ) : Prop := (f 33 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n19 E) (n33 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n19 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 95) ∧ P93 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and_not (r96 E) Iff.rfl (n33 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := P90 f ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and (r97 E) ((gt_zero (n33 E) rfl).trans (says_pos (b90 E))) (b96 E) (n33 E)
def P98 (f : ℕ → ℝ) : Prop := (f 33 < f 32)
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_if (r98 E) (n19 E) (n33 E) Iff.rfl
def P99 (f : ℕ → ℝ) : Prop := ¬P98 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_not (r99 E) (n19 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 101) ∧ P99 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n33 E) (b99 E)
def P103 (f : ℕ → ℝ) : Prop := P97 f ∧ P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and (r103 E) ((gt_zero (n33 E) rfl).trans (says_pos (b97 E))) (b102 E) (n33 E)
def P105 (f : ℕ → ℝ) : Prop := (f 33 < f 104)
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_if (r105 E) (n19 E) (n33 E) Iff.rfl
def P106 (f : ℕ → ℝ) : Prop := ¬P105 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_not (r106 E) (n19 E) (b105 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 107) ∧ P106 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n33 E) (b106 E)
def P109 (f : ℕ → ℝ) : Prop := P103 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n33 E) rfl).trans (says_pos (b103 E))) (b108 E) (n33 E)
def P111 (f : ℕ → ℝ) : Prop := (f 33 < f 110)
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_if (r111 E) (n19 E) (n33 E) Iff.rfl
def P112 (f : ℕ → ℝ) : Prop := ¬P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_not (r112 E) (n19 E) (b111 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 113) ∧ P112 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n33 E) (b112 E)
def P115 (f : ℕ → ℝ) : Prop := P109 f ∧ P114 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n33 E) rfl).trans (says_pos (b109 E))) (b114 E) (n33 E)
def P117 (f : ℕ → ℝ) : Prop := (f 33 < f 116)
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_if (r117 E) (n19 E) (n33 E) Iff.rfl
def P118 (f : ℕ → ℝ) : Prop := ¬P117 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_not (r118 E) (n19 E) (b117 E)
def P120 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 119) ∧ P118 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and_not (r120 E) Iff.rfl (n33 E) (b118 E)
def P121 (f : ℕ → ℝ) : Prop := P115 f ∧ P120 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and (r121 E) ((gt_zero (n33 E) rfl).trans (says_pos (b115 E))) (b120 E) (n33 E)
def P123 (f : ℕ → ℝ) : Prop := (f 33 < f 122)
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_if (r123 E) (n19 E) (n33 E) Iff.rfl
def P124 (f : ℕ → ℝ) : Prop := ¬P123 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_not (r124 E) (n19 E) (b123 E)
def P127 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 126) ∧ P124 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and_not (r127 E) Iff.rfl (n33 E) (b124 E)
def P128 (f : ℕ → ℝ) : Prop := P121 f ∧ P127 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and (r128 E) ((gt_zero (n33 E) rfl).trans (says_pos (b121 E))) (b127 E) (n33 E)
def P130 (f : ℕ → ℝ) : Prop := (f 33 < f 129)
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_if (r130 E) (n19 E) (n33 E) Iff.rfl
def P131 (f : ℕ → ℝ) : Prop := ¬P130 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_not (r131 E) (n19 E) (b130 E)
def P133 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 132) ∧ P131 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and_not (r133 E) Iff.rfl (n33 E) (b131 E)
def P134 (f : ℕ → ℝ) : Prop := P128 f ∧ P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and (r134 E) ((gt_zero (n33 E) rfl).trans (says_pos (b128 E))) (b133 E) (n33 E)
def P138 (f : ℕ → ℝ) : Prop := (f 33 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n19 E) (n33 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n19 E) (b138 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 140) ∧ P139 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n33 E) (b139 E)
def P142 (f : ℕ → ℝ) : Prop := P134 f ∧ P141 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and (r142 E) ((gt_zero (n33 E) rfl).trans (says_pos (b134 E))) (b141 E) (n33 E)
def P144 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 143) ∧ P142 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and_not (r144 E) Iff.rfl (n33 E) (b142 E)
def P147 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 146) ∧ P144 f
theorem b147 (E : Eqs s u f) : Says (f 147) (P147 f) := says_and_not (r147 E) Iff.rfl (n33 E) (b144 E)
def P182 (f : ℕ → ℝ) : Prop := (f 33 < f 181)
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_if (r182 E) (n19 E) (n33 E) Iff.rfl
def P184 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 183) ∧ P182 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_and_not (r184 E) Iff.rfl (n33 E) (b182 E)
def P185 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 5) ∧ P184 f
theorem b185 (E : Eqs s u f) : Says (f 185) (P185 f) := says_and_not (r185 E) Iff.rfl (n33 E) (b184 E)
def P186 (f : ℕ → ℝ) : Prop := P185 f ∧ P147 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_and (r186 E) ((gt_zero (n33 E) rfl).trans (says_pos (b185 E))) (b147 E) (n33 E)
def P208 (f : ℕ → ℝ) : Prop := ¬P186 f
theorem b208 (E : Eqs s u f) : Says (f 208) (P208 f) := says_unless (r208 E) (n33 E) (n19 E) ((gt_zero (n33 E) rfl).trans (says_pos (b186 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 33 < f 34) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r34 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 33 < f 38) ↔ ((s 0) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r38 E) (l0 E) (n37 E))))
theorem g2 (E : Eqs s u f) : ¬(f 33 < f 41) ↔ ((200:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r41 E) (n40 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 33 < f 45) ↔ ((s 1) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r45 E) (l1 E) (n44 E))))
theorem g4 (E : Eqs s u f) : ¬(f 33 < f 48) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r48 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 33 < f 51) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r51 E) (l2 E) (n19 E))))
theorem g6 (E : Eqs s u f) : ¬(f 33 < f 55) ↔ ((1/1000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r55 E) (n54 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 33 < f 58) ↔ ((u 0) ≤ (1:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r58 E) (l6 E) (n19 E))))
theorem g8 (E : Eqs s u f) : ¬(f 33 < f 62) ↔ ((1000000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r62 E) (n61 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 33 < f 66) ↔ ((u 1) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r66 E) (l7 E) (n65 E))))
theorem g10 (E : Eqs s u f) : ¬(f 33 < f 70) ↔ ((1/1000000000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r70 E) (n69 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 33 < f 73) ↔ ((u 2) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r73 E) (l8 E) (n37 E))))
theorem g12 (E : Eqs s u f) : ¬(f 33 < f 76) ↔ ((0:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r76 E) (l9 E)).trans (e0 (u 3)))))
theorem g13 (E : Eqs s u f) : ¬(f 33 < f 80) ↔ ((u 3) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r80 E) (l9 E) (n79 E))))
theorem g14 (E : Eqs s u f) : ¬(f 33 < f 84) ↔ ((250:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r84 E) (n83 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 33 < f 88) ↔ ((u 4) ≤ (400:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r88 E) (l10 E) (n87 E))))
theorem g16 (E : Eqs s u f) : ¬(f 33 < f 91) ↔ ((1/1000000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r91 E) (n54 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 33 < f 95) ↔ ((u 5) ≤ (1/20:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r95 E) (l11 E) (n94 E))))
noncomputable def p32 (s u : ℕ → ℝ) : ℝ := (-(u 6))
theorem t32 (E : Eqs s u f) : f 32 = (p32 s u) := (neg_of (r32 E) (l12 E))
theorem g18 (E : Eqs s u f) : ¬(f 33 < f 32) ↔ ((0:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((t32 E).trans (e0 (u 6)))))
theorem g19 (E : Eqs s u f) : ¬(f 33 < f 101) ↔ ((u 6) ≤ (2:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r101 E) (l12 E) (n100 E))))
theorem g20 (E : Eqs s u f) : ¬(f 33 < f 104) ↔ ((1/10:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r104 E) (n37 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 33 < f 107) ↔ ((u 7) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r107 E) (l13 E) (n61 E))))
theorem g22 (E : Eqs s u f) : ¬(f 33 < f 110) ↔ ((0:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r110 E) (l14 E)).trans (e0 (u 8)))))
theorem g23 (E : Eqs s u f) : ¬(f 33 < f 113) ↔ ((u 8) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r113 E) (l14 E) (n44 E))))
theorem g24 (E : Eqs s u f) : ¬(f 33 < f 116) ↔ ((200:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r116 E) (n40 E) (l15 E))))
theorem g25 (E : Eqs s u f) : ¬(f 33 < f 119) ↔ ((u 9) ≤ (400:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r119 E) (l15 E) (n87 E))))
theorem g26 (E : Eqs s u f) : ¬(f 33 < f 122) ↔ ((1/1000000:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r122 E) (n54 E) (l16 E))))
theorem g27 (E : Eqs s u f) : ¬(f 33 < f 126) ↔ ((u 10) ≤ (10:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r126 E) (l16 E) (n125 E))))
theorem g28 (E : Eqs s u f) : ¬(f 33 < f 129) ↔ ((0:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r129 E) (l17 E)).trans (e0 (u 11)))))
theorem g29 (E : Eqs s u f) : ¬(f 33 < f 132) ↔ ((u 11) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r132 E) (l17 E) (n61 E))))
theorem g30 (E : Eqs s u f) : ¬(f 33 < f 137) ↔ ((-100:ℝ) ≤ (u 12)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r137 E) (n136 E) (l18 E))))
theorem g31 (E : Eqs s u f) : ¬(f 33 < f 140) ↔ ((u 12) ≤ (100:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r140 E) (l18 E) (n135 E))))
theorem g32 (E : Eqs s u f) : ¬(f 33 < f 183) ↔ ((0:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r183 E) (l5 E)).trans (e0 (s 5)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 33 < f 5) ↔ ((s 5) ≤ (0:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((l5 E).trans (e1 (s 5)))))
noncomputable def p22 (s u : ℕ → ℝ) : ℝ := ((1:ℝ) + ((u 3) * ((s 1) - (u 4))))
theorem t22 (E : Eqs s u f) : f 22 = (p22 s u) := (add_of (r22 E) (n19 E) (mul_of (r21 E) (l9 E) (sub_of (r20 E) (l1 E) (l10 E))))
theorem g34 (E : Eqs s u f) : ¬(f 33 < f 143) ↔ ((1/10:ℝ) ≤ ((1:ℝ) + ((u 3) * ((s 1) - (u 4))))) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r143 E) (n37 E) (t22 E))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 33 < f 146) ↔ (((u 10) * (u 8)) ≤ (u 7)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((sub_of (r146 E) (mul_of (r145 E) (l14 E) (l16 E)) (l13 E)).trans (e2 (u 8) (u 10) (u 7)))))
theorem m25 (E : Eqs s u f) (h : Valid s u) : f 25 ≤ (100:ℝ) := abs_le_of (r25 E) (l18 E) h.1.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m148 (E : Eqs s u f) (h : Valid s u) : f 148 ≤ (1/10:ℝ) := abs_le_of (r148 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m149 (E : Eqs s u f) (h : Valid s u) : f 149 ≤ (1000:ℝ) := abs_le_of (r149 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m150 (E : Eqs s u f) (h : Valid s u) : f 150 ≤ (10001/10:ℝ) := add_bound (r150 E) (m148 E h) (m149 E h) (by norm_num)
theorem m151 (E : Eqs s u f) (h : Valid s u) : f 151 ≤ (1:ℝ) := abs_le_of (r151 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m152 (E : Eqs s u f) (h : Valid s u) : f 152 ≤ (10011/10:ℝ) := add_bound (r152 E) (m150 E h) (m151 E h) (by norm_num)
theorem m153 (E : Eqs s u f) (h : Valid s u) : f 153 ≤ (0:ℝ) := abs_le_of (r153 E) (l5 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m154 (E : Eqs s u f) (h : Valid s u) : f 154 ≤ (10011/10:ℝ) := add_bound (r154 E) (m152 E h) (m153 E h) (by norm_num)
theorem m155 (E : Eqs s u f) (h : Valid s u) : f 155 ≤ (1:ℝ) := abs_le_of (r155 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m156 (E : Eqs s u f) (h : Valid s u) : f 156 ≤ (10021/10:ℝ) := add_bound (r156 E) (m154 E h) (m155 E h) (by norm_num)
theorem m157 (E : Eqs s u f) (h : Valid s u) : f 157 ≤ (100000000000:ℝ) := abs_le_of (r157 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m158 (E : Eqs s u f) (h : Valid s u) : f 158 ≤ (1000000010021/10:ℝ) := add_bound (r158 E) (m156 E h) (m157 E h) (by norm_num)
theorem m159 (E : Eqs s u f) (h : Valid s u) : f 159 ≤ (1/10:ℝ) := abs_le_of (r159 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m160 (E : Eqs s u f) (h : Valid s u) : f 160 ≤ (500000005011/5:ℝ) := add_bound (r160 E) (m158 E h) (m159 E h) (by norm_num)
theorem m161 (E : Eqs s u f) (h : Valid s u) : f 161 ≤ (1/50:ℝ) := abs_le_of (r161 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m162 (E : Eqs s u f) (h : Valid s u) : f 162 ≤ (5000000050111/50:ℝ) := add_bound (r162 E) (m160 E h) (m161 E h) (by norm_num)
theorem m163 (E : Eqs s u f) (h : Valid s u) : f 163 ≤ (400:ℝ) := abs_le_of (r163 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m164 (E : Eqs s u f) (h : Valid s u) : f 164 ≤ (5000000070111/50:ℝ) := add_bound (r164 E) (m162 E h) (m163 E h) (by norm_num)
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (1/20:ℝ) := abs_le_of (r165 E) (l11 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (10000000140227/100:ℝ) := add_bound (r166 E) (m164 E h) (m165 E h) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (2:ℝ) := abs_le_of (r167 E) (l12 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (10000000140427/100:ℝ) := add_bound (r168 E) (m166 E h) (m167 E h) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (1000000:ℝ) := abs_le_of (r169 E) (l13 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (10000100140427/100:ℝ) := add_bound (r170 E) (m168 E h) (m169 E h) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (1000:ℝ) := abs_le_of (r171 E) (l14 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (10000100240427/100:ℝ) := add_bound (r172 E) (m170 E h) (m171 E h) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (400:ℝ) := abs_le_of (r173 E) (l15 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (10000100280427/100:ℝ) := add_bound (r174 E) (m172 E h) (m173 E h) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (10:ℝ) := abs_le_of (r175 E) (l16 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (10000100281427/100:ℝ) := add_bound (r176 E) (m174 E h) (m175 E h) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (1000000:ℝ) := abs_le_of (r177 E) (l17 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (10000200281427/100:ℝ) := add_bound (r178 E) (m176 E h) (m177 E h) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (10000200291427/100:ℝ) := add_bound (r179 E) (m25 E h) (m178 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P186 f) : Valid s u := by
  have q0 := q.1
  have q1 := q.2
  have q2 := q0.1
  have q3 := q0.2
  have q4 := q3.1
  have q5 := q3.2
  have q6 := q1.1
  have q7 := q1.2
  have q8 := q7.1
  have q9 := q7.2
  have q10 := q9.1
  have q11 := q9.2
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
  have q42 := q39.1
  have q43 := q39.2
  have q44 := q37.1
  have q45 := q37.2
  have q46 := q35.1
  have q47 := q35.2
  have q48 := q33.1
  have q49 := q33.2
  have q50 := q31.1
  have q51 := q31.2
  have q52 := q29.1
  have q53 := q29.2
  have q54 := q27.1
  have q55 := q27.2
  have q56 := q25.1
  have q57 := q25.2
  have q58 := q23.1
  have q59 := q23.2
  have q60 := q21.1
  have q61 := q21.2
  have q62 := q19.1
  have q63 := q19.2
  have q64 := q17.1
  have q65 := q17.2
  have q66 := q15.1
  have q67 := q15.2
  have q68 := q13.1
  have q69 := q13.2
  have q70 := q11.1
  have q71 := q11.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q41) (And.intro ((g1 E).1 q40) (And.intro ((g2 E).1 q43) (And.intro ((g3 E).1 q42) (And.intro ((g4 E).1 q45) (And.intro ((g5 E).1 q44) (And.intro ((g6 E).1 q47) ((g7 E).1 q46)))))))) (And.intro (And.intro ((g8 E).1 q49) (And.intro ((g9 E).1 q48) (And.intro ((g10 E).1 q51) (And.intro ((g11 E).1 q50) (And.intro ((g12 E).1 q53) (And.intro ((g13 E).1 q52) (And.intro ((g14 E).1 q55) ((g15 E).1 q54)))))))) (And.intro (And.intro ((g16 E).1 q57) (And.intro ((g17 E).1 q56) (And.intro ((g18 E).1 q59) (And.intro ((g19 E).1 q58) (And.intro ((g20 E).1 q61) (And.intro ((g21 E).1 q60) (And.intro ((g22 E).1 q63) ((g23 E).1 q62)))))))) (And.intro ((g24 E).1 q65) (And.intro ((g25 E).1 q64) (And.intro ((g26 E).1 q67) (And.intro ((g27 E).1 q66) (And.intro ((g28 E).1 q69) (And.intro ((g29 E).1 q68) (And.intro ((g30 E).1 q71) ((g31 E).1 q70))))))))))) (And.intro ((g32 E).1 q4) (And.intro ((g33 E).1 q2) (And.intro ((g34 E).1 q8) ((g35 E).1 q6)))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P186 f := by
  have v39 : P39 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v46 : P46 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v47 : P47 f := And.intro v39 v46
  have v52 : P52 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v53 : P53 f := And.intro v47 v52
  have v59 : P59 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v60 : P60 f := And.intro v53 v59
  have v67 : P67 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v68 : P68 f := And.intro v60 v67
  have v74 : P74 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v75 : P75 f := And.intro v68 v74
  have v81 : P81 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v82 : P82 f := And.intro v75 v81
  have v89 : P89 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v90 : P90 f := And.intro v82 v89
  have v96 : P96 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v97 : P97 f := And.intro v90 v96
  have v102 : P102 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v103 : P103 f := And.intro v97 v102
  have v108 : P108 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v109 : P109 f := And.intro v103 v108
  have v114 : P114 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v115 : P115 f := And.intro v109 v114
  have v120 : P120 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v121 : P121 f := And.intro v115 v120
  have v127 : P127 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v128 : P128 f := And.intro v121 v127
  have v133 : P133 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2.1) ((g28 E).2 h.1.2.2.2.2.2.2.2.1)
  have v134 : P134 f := And.intro v128 v133
  have v141 : P141 f := And.intro ((g31 E).2 h.1.2.2.2.2.2.2.2.2.2.2) ((g30 E).2 h.1.2.2.2.2.2.2.2.2.2.1)
  have v142 : P142 f := And.intro v134 v141
  have v144 : P144 f := And.intro ((g34 E).2 h.2.2.2.1) v142
  have v147 : P147 f := And.intro ((g35 E).2 h.2.2.2.2) v144
  have v184 : P184 f := And.intro ((g32 E).2 h.2.1) ((gt_zero (n33 E) rfl).2 (fits (r181 E) (n180 E) (m179 E h) (by norm_num)))
  have v185 : P185 f := And.intro ((g33 E).2 h.2.2.1) v184
  have v186 : P186 f := And.intro v185 v147
  exact v186
theorem valid (E : Eqs s u f) : f 33 < f 186 ↔ Valid s u :=
  ((gt_zero (n33 E) rfl).trans (says_pos (b186 E))).trans ⟨back E, forth E⟩
theorem t23 (E : Eqs s u f) : f 23 = (c1 s u) := (mul_of (r23 E) (l8 E) (t22 E))
theorem t25 (E : Eqs s u f) : f 25 = (c0 s u) := (abs_of (r25 E) (l18 E))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : (((x0 * x1) * x2) * ((x3 * x4)⁻¹)) = (((x1 * x0) * x2) / (x4 * x3)) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c2 s u) := ((mul_of (r29 E) (mul_of (r26 E) (mul_of (r24 E) (l17 E) (t23 E)) (t25 E)) (rcp_of (r28 E) (mul_of (r27 E) (l6 E) (l7 E)))).trans (e3 (u 11) (c1 s u) (c0 s u) (u 0) (u 1)))
theorem t31 (E : Eqs s u f) : f 31 = (c5 s u) := (add_of (r31 E) (l0 E) (mul_of (r30 E) (l16 E) (t29 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 187 = (c5 s u) := (pick_yes (r187 E) (valid E) h).trans (t31 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 187 = (s 0) := (pick_no (r187 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 5 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 x2 : ℝ) : (x0 * (x1 * x2)) = ((x1 * x2) * x0) := by field_identity
theorem t189 (E : Eqs s u f) : f 189 = (c3 s u) := ((mul_of (r189 E) (t25 E) (mul_of (r188 E) (l12 E) (l17 E))).trans (e4 (c0 s u) (u 6) (u 11)))
theorem t191 (E : Eqs s u f) : f 191 = (c4 s u) := (mul_of (r191 E) (l14 E) (sub_of (r190 E) (l1 E) (l15 E)))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2 - x3) * (x4⁻¹)))) = (x0 + (x1 * ((x2 - x3) / x4))) := by field_identity
theorem t196 (E : Eqs s u f) : f 196 = (c6 s u) := ((add_of (r196 E) (l1 E) (mul_of (r195 E) (l16 E) (mul_of (r194 E) (sub_of (r192 E) (t189 E) (t191 E)) (rcp_of (r193 E) (l13 E))))).trans (e5 (s 1) (u 10) (c3 s u) (c4 s u) (u 7)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 197 = (c6 s u) := (pick_yes (r197 E) (valid E) h).trans (t196 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 197 = (s 1) := (pick_no (r197 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 5 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t199 (E : Eqs s u f) : f 199 = (c9 s u) := (unless_of (r199 E) ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r198 E) (l11 E) (t31 E)))) (l2 E) (n19 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 200 = (c9 s u) := (pick_yes (r200 E) (valid E) h).trans (t199 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 200 = (s 2) := (pick_no (r200 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 5 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t204 (E : Eqs s u f) : f 204 = (sel ((0:ℝ) < (u 12)) (1:ℝ) (sel ((u 12) < (0:ℝ)) (-1:ℝ) (0:ℝ))) := (sign_sel (r204 E) (r203 E) (n33 E) (n19 E) (n202 E) (l18 E))
theorem e6 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) * x2) = (((-x1) * x0) * x2) := by field_identity
theorem t205 (E : Eqs s u f) : f 205 = (c7 s u) := ((mul_of (r205 E) (mul_of (r201 E) (l17 E) (t32 E)) (t204 E)).trans (e6 (u 11) (u 6) (sel ((0:ℝ) < (u 12)) (1:ℝ) (sel ((u 12) < (0:ℝ)) (-1:ℝ) (0:ℝ)))))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 206 = (c7 s u) := (pick_yes (r206 E) (valid E) h).trans (t205 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 206 = (s 3) := (pick_no (r206 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 5 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 207 = (c8 s u) := (pick_yes (r207 E) (valid E) h).trans (t189 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 207 = (s 4) := (pick_no (r207 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 5 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 208 = (0:ℝ) := (pick_yes (r208 E) (valid E) h).trans (n33 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 208 = (1:ℝ) := (pick_no (r208 E) (valid E) h).trans (n19 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 5 then 1 else s 5 := (w5 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 26324871399094820236456176798443352694611986145661993512448032768 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1405678469868154823551477093959566798055921222344677613109248 k = true → prog.defR s u k := closed_sound (C := 1405678469868154823551477093959566798055921222344677613109248) (K := []) (N := [13, 27]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10:ℝ)) h.1.2.2.1.2.2.2.2.1))) (And.intro (ne_of (mul_of (r27 (eqs s u)) (l6 (eqs s u)) (l7 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.1.2.2.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1000000:ℝ)) h.1.2.1.1)))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 31 := dV h 31 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 168) (c := .gt) (a := 186) (b := 33) (x := 31) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 186 (by decide +kernel) (by decide +kernel)) (dU s u 33 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 196 := dV h 196 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 178) (c := .gt) (a := 186) (b := 33) (x := 196) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 186 (by decide +kernel) (by decide +kernel)) (dU s u 33 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 199 := dV h 199 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 181) (c := .gt) (a := 186) (b := 33) (x := 199) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 186 (by decide +kernel) (by decide +kernel)) (dU s u 33 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 206 (by decide +kernel) (by decide +kernel))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 207 (by decide +kernel) (by decide +kernel))
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := (dU s u 208 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 6 13 5 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 5 then 1 else s j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 6 13 5 Valid next := judged

#print axioms verdict
