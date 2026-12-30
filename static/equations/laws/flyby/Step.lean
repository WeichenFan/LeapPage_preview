import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract flyby, SHA-256 cee3175aae47a304cc1ab83709b292277df58f86a026bcde830db4eb1193026a. `s j` are the states, `u k` the inputs:
(s 0) v[0]
(s 1) v[1]
(s 2) v[2]
(s 3) p[0]
(s 4) p[1]
(s 5) p[2]
(s 6) cos_turn
(s 7) gain
(s 8) invalid
(u 0) n[0]
(u 1) n[1]
(u 2) n[2]
(u 3) r
(u 4) GM
(u 5) f
-/

/-- w[0] -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((s 0) - (s 3))
/-- w[1] -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((s 1) - (s 4))
/-- w[2] -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 2) - (s 5))
/-- u2 -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((c0 s u) ^ 2) + ((c1 s u) ^ 2)) + ((c2 s u) ^ 2))
/-- a -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 3) * (c3 s u)) / (u 4))
/-- e -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((1:ℝ) + (c4 s u))
/-- c -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((1:ℝ) - ((2:ℝ) / ((c5 s u) ^ 2)))
/-- s -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((2:ℝ) * (Real.sqrt ((c4 s u) * ((c4 s u) + (2:ℝ))))) / ((c5 s u) ^ 2))
/-- turned[0] -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (((c6 s u) * (c0 s u)) + ((c7 s u) * (((u 1) * (c2 s u)) - ((u 2) * (c1 s u)))))
/-- turned[1] -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((c6 s u) * (c1 s u)) + ((c7 s u) * (((u 2) * (c0 s u)) - ((u 0) * (c2 s u)))))
/-- turned[2] -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((c6 s u) * (c2 s u)) + ((c7 s u) * (((u 0) * (c1 s u)) - ((u 1) * (c0 s u)))))
/-- next.v[0] -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 0) + (((1:ℝ) - (u 5)) * ((c8 s u) - (c0 s u))))
/-- next.v[1] -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 1) + (((1:ℝ) - (u 5)) * ((c9 s u) - (c1 s u))))
/-- next.v[2] -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 2) + (((1:ℝ) - (u 5)) * ((c10 s u) - (c2 s u))))
/-- next.p[0] -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 3) - ((u 5) * ((c8 s u) - (c0 s u))))
/-- next.p[1] -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := ((s 4) - ((u 5) * ((c9 s u) - (c1 s u))))
/-- next.p[2] -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((s 5) - ((u 5) * ((c10 s u) - (c2 s u))))
/-- next.cos_turn -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (c6 s u)
/-- next.gain -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := ((((((c11 s u) ^ 2) - ((s 0) ^ 2)) + (((c12 s u) ^ 2) - ((s 1) ^ 2))) + (((c13 s u) ^ 2) - ((s 2) ^ 2))) / (2:ℝ))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-10000000:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (10000000:ℝ)) ∧ ((-10000000:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (10000000:ℝ)) ∧ ((-10000000:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (10000000:ℝ)) ∧ ((-10000000:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (10000000:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((-10000000:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (10000000:ℝ)) ∧ ((-10000000:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (10000000:ℝ)) ∧ ((-2:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (2:ℝ)) ∧ ((-2:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (2:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((-2:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (2:ℝ)) ∧ ((1:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (10000000000000000:ℝ)) ∧ ((1:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (10000000000000000000000000:ℝ)) ∧ ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 8)) ∧ ((s 8) ≤ (0:ℝ)) ∧ ((u 5) < (1:ℝ)) ∧ (((1/1000:ℝ) ^ 2) ≤ (c3 s u)) ∧ ((abs (((((u 0) ^ 2) + ((u 1) ^ 2)) + ((u 2) ^ 2)) - (1:ℝ))) ≤ (1/1000000000000:ℝ)) ∧ ((((((c0 s u) * (u 0)) + ((c1 s u) * (u 1))) + ((c2 s u) * (u 2))) ^ 2) ≤ ((1/1000000000000000000000000:ℝ) * (c3 s u)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c11 s u), (c12 s u), (c13 s u), (c14 s u), (c15 s u), (c16 s u), (c17 s u), (c18 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨9, 6, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 15 14,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 0 3,
    .bin .mul 18 18,
    .bin .sub 1 4,
    .bin .mul 20 20,
    .bin .add 19 21,
    .bin .sub 2 5,
    .bin .mul 23 23,
    .bin .add 22 24,
    .bin .mul 12 25,
    .una .rcp 13,
    .bin .mul 26 27,
    .bin .add 15 28,
    .bin .mul 29 29,
    .una .rcp 30,
    .bin .mul 17 31,
    .bin .sub 15 32,
    .bin .mul 18 33,
    .bin .add 17 28,
    .bin .mul 28 35,
    .una .sqrt 36,
    .bin .mul 17 37,
    .bin .mul 31 38,
    .bin .mul 10 23,
    .bin .mul 11 20,
    .bin .sub 40 41,
    .bin .mul 39 42,
    .bin .add 34 43,
    .bin .sub 44 18,
    .bin .mul 16 45,
    .bin .add 0 46,
    .lit 0x416312d000000000 (10000000) 1,
    .lit 0xc16312d000000000 (-10000000) 1,
    .bin .sub 49 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 50 51 15 51,
    .bin .sub 15 52,
    .bin .sub 0 48,
    .ite .gt 54 51 51 53,
    .bin .sub 49 1,
    .ite .gt 56 51 51 55,
    .bin .sub 1 48,
    .ite .gt 58 51 51 57,
    .bin .sub 49 2,
    .ite .gt 60 51 51 59,
    .bin .sub 2 48,
    .ite .gt 62 51 51 61,
    .bin .sub 49 3,
    .ite .gt 64 51 51 63,
    .bin .sub 3 48,
    .ite .gt 66 51 51 65,
    .bin .sub 49 4,
    .ite .gt 68 51 51 67,
    .bin .sub 4 48,
    .ite .gt 70 51 51 69,
    .bin .sub 49 5,
    .ite .gt 72 51 51 71,
    .bin .sub 5 48,
    .ite .gt 74 51 51 73,
    .lit 0xc000000000000000 (-2) 1,
    .bin .sub 76 9,
    .ite .gt 77 51 51 75,
    .bin .sub 9 17,
    .ite .gt 79 51 51 78,
    .bin .sub 76 10,
    .ite .gt 81 51 51 80,
    .bin .sub 10 17,
    .ite .gt 83 51 51 82,
    .bin .sub 76 11,
    .ite .gt 85 51 51 84,
    .bin .sub 11 17,
    .ite .gt 87 51 51 86,
    .bin .sub 15 12,
    .ite .gt 89 51 51 88,
    .lit 0x4341c37937e08000 (10000000000000000) 1,
    .bin .sub 12 91,
    .ite .gt 92 51 51 90,
    .bin .sub 15 13,
    .ite .gt 94 51 51 93,
    .lit 0x45208b2a2c280291 (10000000000000000000000000) 1,
    .bin .sub 13 96,
    .ite .gt 97 51 51 95,
    .una .neg 14,
    .ite .gt 99 51 51 98,
    .bin .sub 14 15,
    .ite .gt 101 51 51 100,
    .ite .gt 16 51 102 51,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 104 25,
    .ite .gt 105 51 51 103,
    .bin .mul 9 9,
    .bin .mul 10 10,
    .bin .add 107 108,
    .bin .mul 11 11,
    .bin .add 109 110,
    .bin .sub 111 15,
    .una .abs 112,
    .lit 0x3d719799812dea11 (1) 1000000000000,
    .bin .sub 113 114,
    .ite .gt 115 51 51 106,
    .bin .mul 9 18,
    .bin .mul 10 20,
    .bin .add 117 118,
    .bin .mul 11 23,
    .bin .add 119 120,
    .bin .mul 121 121,
    .lit 0x3af357c299a88ea7 (1) 1000000000000000000000000,
    .bin .mul 25 123,
    .bin .sub 122 124,
    .ite .gt 125 51 51 116,
    .una .abs 0,
    .una .abs 1,
    .bin .add 127 128,
    .una .abs 2,
    .bin .add 129 130,
    .una .abs 3,
    .bin .add 131 132,
    .una .abs 4,
    .bin .add 133 134,
    .una .abs 5,
    .bin .add 135 136,
    .una .abs 8,
    .bin .add 137 138,
    .una .abs 9,
    .bin .add 139 140,
    .una .abs 10,
    .bin .add 141 142,
    .una .abs 11,
    .bin .add 143 144,
    .una .abs 12,
    .bin .add 145 146,
    .una .abs 13,
    .bin .add 147 148,
    .una .abs 14,
    .bin .add 149 150,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 152 151,
    .ite .gt 153 51 15 51,
    .una .neg 8,
    .ite .gt 155 51 51 154,
    .ite .gt 8 51 51 156,
    .ite .gt 157 51 126 51,
    .ite .gt 158 51 47 0,
    .bin .mul 20 33,
    .bin .mul 11 18,
    .bin .mul 9 23,
    .bin .sub 161 162,
    .bin .mul 39 163,
    .bin .add 160 164,
    .bin .sub 165 20,
    .bin .mul 16 166,
    .bin .add 1 167,
    .ite .gt 158 51 168 1,
    .bin .mul 23 33,
    .bin .mul 9 20,
    .bin .mul 10 18,
    .bin .sub 171 172,
    .bin .mul 39 173,
    .bin .add 170 174,
    .bin .sub 175 23,
    .bin .mul 16 176,
    .bin .add 2 177,
    .ite .gt 158 51 178 2,
    .bin .mul 14 45,
    .bin .sub 3 180,
    .ite .gt 158 51 181 3,
    .bin .mul 14 166,
    .bin .sub 4 183,
    .ite .gt 158 51 184 4,
    .bin .mul 14 176,
    .bin .sub 5 186,
    .ite .gt 158 51 187 5,
    .ite .gt 158 51 33 6,
    .bin .mul 47 47,
    .bin .mul 0 0,
    .bin .sub 190 191,
    .bin .mul 168 168,
    .bin .mul 1 1,
    .bin .sub 193 194,
    .bin .add 192 195,
    .bin .mul 178 178,
    .bin .mul 2 2,
    .bin .sub 197 198,
    .bin .add 196 199,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 200 201,
    .ite .gt 158 51 202 7,
    .ite .gt 158 51 51 15,
    .lit 0x45208b2a2c280291 (10000000000000000905969664) 1],
  [159, 169, 179, 182, 185, 188, 189, 203, 204], [⟨.ge, 0, 49⟩, ⟨.le, 0, 48⟩, ⟨.ge, 1, 49⟩, ⟨.le, 1, 48⟩, ⟨.ge, 2, 49⟩, ⟨.le, 2, 48⟩, ⟨.ge, 3, 49⟩, ⟨.le, 3, 48⟩, ⟨.ge, 4, 49⟩, ⟨.le, 4, 48⟩, ⟨.ge, 5, 49⟩, ⟨.le, 5, 48⟩, ⟨.ge, 8, 51⟩, ⟨.le, 8, 51⟩, ⟨.ge, 9, 76⟩, ⟨.le, 9, 17⟩, ⟨.ge, 10, 76⟩, ⟨.le, 10, 17⟩, ⟨.ge, 11, 76⟩, ⟨.le, 11, 17⟩, ⟨.ge, 12, 15⟩, ⟨.le, 12, 91⟩, ⟨.ge, 13, 15⟩, ⟨.le, 13, 205⟩, ⟨.ge, 14, 51⟩, ⟨.le, 14, 15⟩]⟩

def B0 : List Node := [.lit 0x3ff0000000000000 (1) 1, .bin .sub 15 14, .lit 0x4000000000000000 (2) 1, .bin .sub 0 3, .bin .mul 18 18, .bin .sub 1 4, .bin .mul 20 20, .bin .add 19 21, .bin .sub 2 5, .bin .mul 23 23, .bin .add 22 24, .bin .mul 12 25, .una .rcp 13, .bin .mul 26 27, .bin .add 15 28, .bin .mul 29 29, .una .rcp 30, .bin .mul 17 31, .bin .sub 15 32, .bin .mul 18 33, .bin .add 17 28, .bin .mul 28 35, .una .sqrt 36, .bin .mul 17 37, .bin .mul 31 38]
def B1 : List Node := [.bin .mul 10 23, .bin .mul 11 20, .bin .sub 40 41, .bin .mul 39 42, .bin .add 34 43, .bin .sub 44 18, .bin .mul 16 45, .bin .add 0 46, .lit 0x416312d000000000 (10000000) 1, .lit 0xc16312d000000000 (-10000000) 1, .bin .sub 49 0, .lit 0x0000000000000000 (0) 1, .ite .gt 50 51 15 51, .bin .sub 15 52, .bin .sub 0 48, .ite .gt 54 51 51 53, .bin .sub 49 1, .ite .gt 56 51 51 55, .bin .sub 1 48, .ite .gt 58 51 51 57, .bin .sub 49 2, .ite .gt 60 51 51 59, .bin .sub 2 48, .ite .gt 62 51 51 61, .bin .sub 49 3]
def B2 : List Node := [.ite .gt 64 51 51 63, .bin .sub 3 48, .ite .gt 66 51 51 65, .bin .sub 49 4, .ite .gt 68 51 51 67, .bin .sub 4 48, .ite .gt 70 51 51 69, .bin .sub 49 5, .ite .gt 72 51 51 71, .bin .sub 5 48, .ite .gt 74 51 51 73, .lit 0xc000000000000000 (-2) 1, .bin .sub 76 9, .ite .gt 77 51 51 75, .bin .sub 9 17, .ite .gt 79 51 51 78, .bin .sub 76 10, .ite .gt 81 51 51 80, .bin .sub 10 17, .ite .gt 83 51 51 82, .bin .sub 76 11, .ite .gt 85 51 51 84, .bin .sub 11 17, .ite .gt 87 51 51 86, .bin .sub 15 12]
def B3 : List Node := [.ite .gt 89 51 51 88, .lit 0x4341c37937e08000 (10000000000000000) 1, .bin .sub 12 91, .ite .gt 92 51 51 90, .bin .sub 15 13, .ite .gt 94 51 51 93, .lit 0x45208b2a2c280291 (10000000000000000000000000) 1, .bin .sub 13 96, .ite .gt 97 51 51 95, .una .neg 14, .ite .gt 99 51 51 98, .bin .sub 14 15, .ite .gt 101 51 51 100, .ite .gt 16 51 102 51, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 104 25, .ite .gt 105 51 51 103, .bin .mul 9 9, .bin .mul 10 10, .bin .add 107 108, .bin .mul 11 11, .bin .add 109 110, .bin .sub 111 15, .una .abs 112, .lit 0x3d719799812dea11 (1) 1000000000000]
def B4 : List Node := [.bin .sub 113 114, .ite .gt 115 51 51 106, .bin .mul 9 18, .bin .mul 10 20, .bin .add 117 118, .bin .mul 11 23, .bin .add 119 120, .bin .mul 121 121, .lit 0x3af357c299a88ea7 (1) 1000000000000000000000000, .bin .mul 25 123, .bin .sub 122 124, .ite .gt 125 51 51 116, .una .abs 0, .una .abs 1, .bin .add 127 128, .una .abs 2, .bin .add 129 130, .una .abs 3, .bin .add 131 132, .una .abs 4, .bin .add 133 134, .una .abs 5, .bin .add 135 136, .una .abs 8, .bin .add 137 138]
def B5 : List Node := [.una .abs 9, .bin .add 139 140, .una .abs 10, .bin .add 141 142, .una .abs 11, .bin .add 143 144, .una .abs 12, .bin .add 145 146, .una .abs 13, .bin .add 147 148, .una .abs 14, .bin .add 149 150, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 152 151, .ite .gt 153 51 15 51, .una .neg 8, .ite .gt 155 51 51 154, .ite .gt 8 51 51 156, .ite .gt 157 51 126 51, .ite .gt 158 51 47 0, .bin .mul 20 33, .bin .mul 11 18, .bin .mul 9 23, .bin .sub 161 162, .bin .mul 39 163]
def B6 : List Node := [.bin .add 160 164, .bin .sub 165 20, .bin .mul 16 166, .bin .add 1 167, .ite .gt 158 51 168 1, .bin .mul 23 33, .bin .mul 9 20, .bin .mul 10 18, .bin .sub 171 172, .bin .mul 39 173, .bin .add 170 174, .bin .sub 175 23, .bin .mul 16 176, .bin .add 2 177, .ite .gt 158 51 178 2, .bin .mul 14 45, .bin .sub 3 180, .ite .gt 158 51 181 3, .bin .mul 14 166, .bin .sub 4 183, .ite .gt 158 51 184 4, .bin .mul 14 176, .bin .sub 5 186, .ite .gt 158 51 187 5, .ite .gt 158 51 33 6]
def B7 : List Node := [.bin .mul 47 47, .bin .mul 0 0, .bin .sub 190 191, .bin .mul 168 168, .bin .mul 1 1, .bin .sub 193 194, .bin .add 192 195, .bin .mul 178 178, .bin .mul 2 2, .bin .sub 197 198, .bin .add 196 199, .lit 0x3fe0000000000000 (1) 2, .bin .mul 200 201, .ite .gt 158 51 202 7, .ite .gt 158 51 51 15, .lit 0x45208b2a2c280291 (10000000000000000905969664) 1]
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
  state : ∀ k < 9, f k = s k
  input : ∀ k < 6, f (9 + k) = u k
  rows : Rows f T0 15
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 15 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 15 ∧ Rows f T1 40 := rows_append B0 T1 15 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 40 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 40 ∧ Rows f T2 65 := rows_append B1 T2 40 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 65 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 65 ∧ Rows f T3 90 := rows_append B2 T3 65 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 90 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 90 ∧ Rows f T4 115 := rows_append B3 T4 90 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 115 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 115 ∧ Rows f T5 140 := rows_append B4 T5 115 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 140 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 140 ∧ Rows f T6 165 := rows_append B5 T6 140 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 165 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 165 ∧ Rows f T7 190 := rows_append B6 T7 165 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 190 := (k6 E).2
theorem S0 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 16 = f 15 - f 14 ∧ f 17 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 18 = f 0 - f 3 ∧ f 19 = f 18 * f 18 ∧ f 20 = f 1 - f 4 ∧ f 21 = f 20 * f 20 ∧ f 22 = f 19 + f 21 ∧ f 23 = f 2 - f 5 ∧ f 24 = f 23 * f 23 ∧ f 25 = f 22 + f 24 ∧ f 26 = f 12 * f 25 ∧ f 27 = (f 13)⁻¹ ∧ f 28 = f 26 * f 27 ∧ f 29 = f 15 + f 28 ∧ f 30 = f 29 * f 29 ∧ f 31 = (f 30)⁻¹ ∧ f 32 = f 17 * f 31 ∧ f 33 = f 15 - f 32 ∧ f 34 = f 18 * f 33 ∧ f 35 = f 17 + f 28 ∧ f 36 = f 28 * f 35 ∧ f 37 = √(f 36) ∧ f 38 = f 17 * f 37 ∧ f 39 = f 31 * f 38 ∧ True := (k0 E).1
theorem r15 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 15 - f 14 := (S0 E).2.1
theorem r17 (E : Eqs s u f) : f 17 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 0 - f 3 := (S0 E).2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 18 * f 18 := (S0 E).2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 1 - f 4 := (S0 E).2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 20 * f 20 := (S0 E).2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 19 + f 21 := (S0 E).2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 2 - f 5 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 23 * f 23 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 22 + f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 12 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (f 13)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 26 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 15 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 29 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (f 30)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 17 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 15 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 18 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 17 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 28 * f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = √(f 36) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 17 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 31 * f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 40 = f 10 * f 23 ∧ f 41 = f 11 * f 20 ∧ f 42 = f 40 - f 41 ∧ f 43 = f 39 * f 42 ∧ f 44 = f 34 + f 43 ∧ f 45 = f 44 - f 18 ∧ f 46 = f 16 * f 45 ∧ f 47 = f 0 + f 46 ∧ f 48 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 49 = (((-10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = f 49 - f 0 ∧ f 51 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 52 = sel (f 51 < f 50) (f 15) (f 51) ∧ f 53 = f 15 - f 52 ∧ f 54 = f 0 - f 48 ∧ f 55 = sel (f 51 < f 54) (f 51) (f 53) ∧ f 56 = f 49 - f 1 ∧ f 57 = sel (f 51 < f 56) (f 51) (f 55) ∧ f 58 = f 1 - f 48 ∧ f 59 = sel (f 51 < f 58) (f 51) (f 57) ∧ f 60 = f 49 - f 2 ∧ f 61 = sel (f 51 < f 60) (f 51) (f 59) ∧ f 62 = f 2 - f 48 ∧ f 63 = sel (f 51 < f 62) (f 51) (f 61) ∧ f 64 = f 49 - f 3 ∧ True := (k1 E).1
theorem r40 (E : Eqs s u f) : f 40 = f 10 * f 23 := (S1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 11 * f 20 := (S1 E).2.1
theorem r42 (E : Eqs s u f) : f 42 = f 40 - f 41 := (S1 E).2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 39 * f 42 := (S1 E).2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 34 + f 43 := (S1 E).2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 44 - f 18 := (S1 E).2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 16 * f 45 := (S1 E).2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 0 + f 46 := (S1 E).2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = (((10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((-10000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 49 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 51 < f 50) (f 15) (f 51) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 15 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 0 - f 48 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 51 < f 54) (f 51) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 49 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 51 < f 56) (f 51) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 1 - f 48 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 51 < f 58) (f 51) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 49 - f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 51 < f 60) (f 51) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 2 - f 48 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 51 < f 62) (f 51) (f 61) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 49 - f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 65 = sel (f 51 < f 64) (f 51) (f 63) ∧ f 66 = f 3 - f 48 ∧ f 67 = sel (f 51 < f 66) (f 51) (f 65) ∧ f 68 = f 49 - f 4 ∧ f 69 = sel (f 51 < f 68) (f 51) (f 67) ∧ f 70 = f 4 - f 48 ∧ f 71 = sel (f 51 < f 70) (f 51) (f 69) ∧ f 72 = f 49 - f 5 ∧ f 73 = sel (f 51 < f 72) (f 51) (f 71) ∧ f 74 = f 5 - f 48 ∧ f 75 = sel (f 51 < f 74) (f 51) (f 73) ∧ f 76 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = f 76 - f 9 ∧ f 78 = sel (f 51 < f 77) (f 51) (f 75) ∧ f 79 = f 9 - f 17 ∧ f 80 = sel (f 51 < f 79) (f 51) (f 78) ∧ f 81 = f 76 - f 10 ∧ f 82 = sel (f 51 < f 81) (f 51) (f 80) ∧ f 83 = f 10 - f 17 ∧ f 84 = sel (f 51 < f 83) (f 51) (f 82) ∧ f 85 = f 76 - f 11 ∧ f 86 = sel (f 51 < f 85) (f 51) (f 84) ∧ f 87 = f 11 - f 17 ∧ f 88 = sel (f 51 < f 87) (f 51) (f 86) ∧ f 89 = f 15 - f 12 ∧ True := (k2 E).1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 51 < f 64) (f 51) (f 63) := (S2 E).1
theorem r66 (E : Eqs s u f) : f 66 = f 3 - f 48 := (S2 E).2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 51 < f 66) (f 51) (f 65) := (S2 E).2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 49 - f 4 := (S2 E).2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 51 < f 68) (f 51) (f 67) := (S2 E).2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 4 - f 48 := (S2 E).2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 51 < f 70) (f 51) (f 69) := (S2 E).2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 49 - f 5 := (S2 E).2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 51 < f 72) (f 51) (f 71) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 5 - f 48 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 51 < f 74) (f 51) (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((-2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 76 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 51 < f 77) (f 51) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 9 - f 17 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 51 < f 79) (f 51) (f 78) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 76 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 51 < f 81) (f 51) (f 80) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 10 - f 17 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 51 < f 83) (f 51) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 76 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 51 < f 85) (f 51) (f 84) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 11 - f 17 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 51 < f 87) (f 51) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 15 - f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 90 = sel (f 51 < f 89) (f 51) (f 88) ∧ f 91 = (((10000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 92 = f 12 - f 91 ∧ f 93 = sel (f 51 < f 92) (f 51) (f 90) ∧ f 94 = f 15 - f 13 ∧ f 95 = sel (f 51 < f 94) (f 51) (f 93) ∧ f 96 = (((10000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 97 = f 13 - f 96 ∧ f 98 = sel (f 51 < f 97) (f 51) (f 95) ∧ f 99 = -f 14 ∧ f 100 = sel (f 51 < f 99) (f 51) (f 98) ∧ f 101 = f 14 - f 15 ∧ f 102 = sel (f 51 < f 101) (f 51) (f 100) ∧ f 103 = sel (f 51 < f 16) (f 102) (f 51) ∧ f 104 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 105 = f 104 - f 25 ∧ f 106 = sel (f 51 < f 105) (f 51) (f 103) ∧ f 107 = f 9 * f 9 ∧ f 108 = f 10 * f 10 ∧ f 109 = f 107 + f 108 ∧ f 110 = f 11 * f 11 ∧ f 111 = f 109 + f 110 ∧ f 112 = f 111 - f 15 ∧ f 113 = |f 112| ∧ f 114 = (((1) : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) ∧ True := (k3 E).1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 51 < f 89) (f 51) (f 88) := (S3 E).1
theorem r91 (E : Eqs s u f) : f 91 = (((10000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.1
theorem r92 (E : Eqs s u f) : f 92 = f 12 - f 91 := (S3 E).2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 51 < f 92) (f 51) (f 90) := (S3 E).2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 15 - f 13 := (S3 E).2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 51 < f 94) (f 51) (f 93) := (S3 E).2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((10000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 13 - f 96 := (S3 E).2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 51 < f 97) (f 51) (f 95) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = -f 14 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 51 < f 99) (f 51) (f 98) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 14 - f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 51 < f 101) (f 51) (f 100) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 51 < f 16) (f 102) (f 51) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 104 - f 25 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 51 < f 105) (f 51) (f 103) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 9 * f 9 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 10 * f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 107 + f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 11 * f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 109 + f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 111 - f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = |f 112| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = (((1) : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 115 = f 113 - f 114 ∧ f 116 = sel (f 51 < f 115) (f 51) (f 106) ∧ f 117 = f 9 * f 18 ∧ f 118 = f 10 * f 20 ∧ f 119 = f 117 + f 118 ∧ f 120 = f 11 * f 23 ∧ f 121 = f 119 + f 120 ∧ f 122 = f 121 * f 121 ∧ f 123 = (((1) : ℤ) : ℝ) / ((1000000000000000000000000 : ℕ) : ℝ) ∧ f 124 = f 25 * f 123 ∧ f 125 = f 122 - f 124 ∧ f 126 = sel (f 51 < f 125) (f 51) (f 116) ∧ f 127 = |f 0| ∧ f 128 = |f 1| ∧ f 129 = f 127 + f 128 ∧ f 130 = |f 2| ∧ f 131 = f 129 + f 130 ∧ f 132 = |f 3| ∧ f 133 = f 131 + f 132 ∧ f 134 = |f 4| ∧ f 135 = f 133 + f 134 ∧ f 136 = |f 5| ∧ f 137 = f 135 + f 136 ∧ f 138 = |f 8| ∧ f 139 = f 137 + f 138 ∧ True := (k4 E).1
theorem r115 (E : Eqs s u f) : f 115 = f 113 - f 114 := (S4 E).1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 51 < f 115) (f 51) (f 106) := (S4 E).2.1
theorem r117 (E : Eqs s u f) : f 117 = f 9 * f 18 := (S4 E).2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 10 * f 20 := (S4 E).2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 117 + f 118 := (S4 E).2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 11 * f 23 := (S4 E).2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 119 + f 120 := (S4 E).2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 121 * f 121 := (S4 E).2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = (((1) : ℤ) : ℝ) / ((1000000000000000000000000 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 25 * f 123 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 122 - f 124 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 51 < f 125) (f 51) (f 116) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = |f 0| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = |f 1| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 127 + f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = |f 2| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 129 + f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = |f 3| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 131 + f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = |f 4| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 133 + f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = |f 5| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 135 + f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = |f 8| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 137 + f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 140 = |f 9| ∧ f 141 = f 139 + f 140 ∧ f 142 = |f 10| ∧ f 143 = f 141 + f 142 ∧ f 144 = |f 11| ∧ f 145 = f 143 + f 144 ∧ f 146 = |f 12| ∧ f 147 = f 145 + f 146 ∧ f 148 = |f 13| ∧ f 149 = f 147 + f 148 ∧ f 150 = |f 14| ∧ f 151 = f 149 + f 150 ∧ f 152 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 153 = f 152 - f 151 ∧ f 154 = sel (f 51 < f 153) (f 15) (f 51) ∧ f 155 = -f 8 ∧ f 156 = sel (f 51 < f 155) (f 51) (f 154) ∧ f 157 = sel (f 51 < f 8) (f 51) (f 156) ∧ f 158 = sel (f 51 < f 157) (f 126) (f 51) ∧ f 159 = sel (f 51 < f 158) (f 47) (f 0) ∧ f 160 = f 20 * f 33 ∧ f 161 = f 11 * f 18 ∧ f 162 = f 9 * f 23 ∧ f 163 = f 161 - f 162 ∧ f 164 = f 39 * f 163 ∧ True := (k5 E).1
theorem r140 (E : Eqs s u f) : f 140 = |f 9| := (S5 E).1
theorem r141 (E : Eqs s u f) : f 141 = f 139 + f 140 := (S5 E).2.1
theorem r142 (E : Eqs s u f) : f 142 = |f 10| := (S5 E).2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 141 + f 142 := (S5 E).2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = |f 11| := (S5 E).2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 143 + f 144 := (S5 E).2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = |f 12| := (S5 E).2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 145 + f 146 := (S5 E).2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = |f 13| := (S5 E).2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 147 + f 148 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = |f 14| := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 149 + f 150 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 152 - f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 51 < f 153) (f 15) (f 51) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = -f 8 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 51 < f 155) (f 51) (f 154) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 51 < f 8) (f 51) (f 156) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 51 < f 157) (f 126) (f 51) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 51 < f 158) (f 47) (f 0) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 20 * f 33 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 11 * f 18 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 9 * f 23 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 161 - f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 39 * f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 165 = f 160 + f 164 ∧ f 166 = f 165 - f 20 ∧ f 167 = f 16 * f 166 ∧ f 168 = f 1 + f 167 ∧ f 169 = sel (f 51 < f 158) (f 168) (f 1) ∧ f 170 = f 23 * f 33 ∧ f 171 = f 9 * f 20 ∧ f 172 = f 10 * f 18 ∧ f 173 = f 171 - f 172 ∧ f 174 = f 39 * f 173 ∧ f 175 = f 170 + f 174 ∧ f 176 = f 175 - f 23 ∧ f 177 = f 16 * f 176 ∧ f 178 = f 2 + f 177 ∧ f 179 = sel (f 51 < f 158) (f 178) (f 2) ∧ f 180 = f 14 * f 45 ∧ f 181 = f 3 - f 180 ∧ f 182 = sel (f 51 < f 158) (f 181) (f 3) ∧ f 183 = f 14 * f 166 ∧ f 184 = f 4 - f 183 ∧ f 185 = sel (f 51 < f 158) (f 184) (f 4) ∧ f 186 = f 14 * f 176 ∧ f 187 = f 5 - f 186 ∧ f 188 = sel (f 51 < f 158) (f 187) (f 5) ∧ f 189 = sel (f 51 < f 158) (f 33) (f 6) ∧ True := (k6 E).1
theorem r165 (E : Eqs s u f) : f 165 = f 160 + f 164 := (S6 E).1
theorem r166 (E : Eqs s u f) : f 166 = f 165 - f 20 := (S6 E).2.1
theorem r167 (E : Eqs s u f) : f 167 = f 16 * f 166 := (S6 E).2.2.1
theorem r168 (E : Eqs s u f) : f 168 = f 1 + f 167 := (S6 E).2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = sel (f 51 < f 158) (f 168) (f 1) := (S6 E).2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 23 * f 33 := (S6 E).2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 9 * f 20 := (S6 E).2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 10 * f 18 := (S6 E).2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 171 - f 172 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 39 * f 173 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 170 + f 174 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 175 - f 23 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 16 * f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 2 + f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 51 < f 158) (f 178) (f 2) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 14 * f 45 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 3 - f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 51 < f 158) (f 181) (f 3) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 14 * f 166 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 4 - f 183 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 51 < f 158) (f 184) (f 4) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 14 * f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 5 - f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 51 < f 158) (f 187) (f 5) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 51 < f 158) (f 33) (f 6) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 190 = f 47 * f 47 ∧ f 191 = f 0 * f 0 ∧ f 192 = f 190 - f 191 ∧ f 193 = f 168 * f 168 ∧ f 194 = f 1 * f 1 ∧ f 195 = f 193 - f 194 ∧ f 196 = f 192 + f 195 ∧ f 197 = f 178 * f 178 ∧ f 198 = f 2 * f 2 ∧ f 199 = f 197 - f 198 ∧ f 200 = f 196 + f 199 ∧ f 201 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 202 = f 200 * f 201 ∧ f 203 = sel (f 51 < f 158) (f 202) (f 7) ∧ f 204 = sel (f 51 < f 158) (f 51) (f 15) ∧ f 205 = (((10000000000000000905969664) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := a7 E
theorem r190 (E : Eqs s u f) : f 190 = f 47 * f 47 := (S7 E).1
theorem r191 (E : Eqs s u f) : f 191 = f 0 * f 0 := (S7 E).2.1
theorem r192 (E : Eqs s u f) : f 192 = f 190 - f 191 := (S7 E).2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 168 * f 168 := (S7 E).2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 1 * f 1 := (S7 E).2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = f 193 - f 194 := (S7 E).2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 192 + f 195 := (S7 E).2.2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = f 178 * f 178 := (S7 E).2.2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 2 * f 2 := (S7 E).2.2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 197 - f 198 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = f 196 + f 199 := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = f 200 * f 201 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 51 < f 158) (f 202) (f 7) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 51 < f 158) (f 51) (f 15) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = (((10000000000000000905969664) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (s 7) := E.state 7 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (s 8) := E.state 8 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 0) := E.input 0 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 1) := E.input 1 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 2) := E.input 2 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 3) := E.input 3 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 4) := E.input 4 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 5) := E.input 5 (by decide)
theorem n15 (E : Eqs s u f) : f 15 = (1:ℝ) := lit_of (r15 E) (by norm_num)
theorem n17 (E : Eqs s u f) : f 17 = (2:ℝ) := lit_of (r17 E) (by norm_num)
theorem n48 (E : Eqs s u f) : f 48 = (10000000:ℝ) := lit_of (r48 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (-10000000:ℝ) := lit_of (r49 E) (by norm_num)
theorem n51 (E : Eqs s u f) : f 51 = (0:ℝ) := lit_of (r51 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (-2:ℝ) := lit_of (r76 E) (by norm_num)
theorem n91 (E : Eqs s u f) : f 91 = (10000000000000000:ℝ) := lit_of (r91 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (10000000000000000000000000:ℝ) := lit_of (r96 E) (by norm_num)
theorem n104 (E : Eqs s u f) : f 104 = (1/1000000:ℝ) := lit_of (r104 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (1/1000000000000:ℝ) := lit_of (r114 E) (by norm_num)
theorem n123 (E : Eqs s u f) : f 123 = (1/1000000000000000000000000:ℝ) := lit_of (r123 E) (by norm_num)
theorem n152 (E : Eqs s u f) : f 152 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r152 E) (by norm_num)
theorem n201 (E : Eqs s u f) : f 201 = (1/2:ℝ) := lit_of (r201 E) (by norm_num)
theorem n205 (E : Eqs s u f) : f 205 = (10000000000000000905969664:ℝ) := lit_of (r205 E) (by norm_num)
def P52 (f : ℕ → ℝ) : Prop := (f 51 < f 50)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n15 E) (n51 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n15 E) (b52 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 54) ∧ P53 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n51 E) (b53 E)
def P57 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 56) ∧ P55 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n51 E) (b55 E)
def P59 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 58) ∧ P57 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and_not (r59 E) Iff.rfl (n51 E) (b57 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 60) ∧ P59 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n51 E) (b59 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 62) ∧ P61 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n51 E) (b61 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 64) ∧ P63 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n51 E) (b63 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 66) ∧ P65 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n51 E) (b65 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 68) ∧ P67 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n51 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 70) ∧ P69 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and_not (r71 E) Iff.rfl (n51 E) (b69 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n51 E) (b71 E)
def P75 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 74) ∧ P73 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n51 E) (b73 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n51 E) (b75 E)
def P80 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 79) ∧ P78 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and_not (r80 E) Iff.rfl (n51 E) (b78 E)
def P82 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 81) ∧ P80 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and_not (r82 E) Iff.rfl (n51 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 83) ∧ P82 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n51 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 85) ∧ P84 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and_not (r86 E) Iff.rfl (n51 E) (b84 E)
def P88 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 87) ∧ P86 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and_not (r88 E) Iff.rfl (n51 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 89) ∧ P88 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and_not (r90 E) Iff.rfl (n51 E) (b88 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 92) ∧ P90 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n51 E) (b90 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 94) ∧ P93 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n51 E) (b93 E)
def P98 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 97) ∧ P95 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and_not (r98 E) Iff.rfl (n51 E) (b95 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 99) ∧ P98 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n51 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 101) ∧ P100 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n51 E) (b100 E)
def P103 (f : ℕ → ℝ) : Prop := (f 51 < f 16) ∧ P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and (r103 E) Iff.rfl (b102 E) (n51 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 105) ∧ P103 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n51 E) (b103 E)
def P116 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 115) ∧ P106 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and_not (r116 E) Iff.rfl (n51 E) (b106 E)
def P126 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 125) ∧ P116 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and_not (r126 E) Iff.rfl (n51 E) (b116 E)
def P154 (f : ℕ → ℝ) : Prop := (f 51 < f 153)
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_if (r154 E) (n15 E) (n51 E) Iff.rfl
def P156 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 155) ∧ P154 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_and_not (r156 E) Iff.rfl (n51 E) (b154 E)
def P157 (f : ℕ → ℝ) : Prop := ¬(f 51 < f 8) ∧ P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_and_not (r157 E) Iff.rfl (n51 E) (b156 E)
def P158 (f : ℕ → ℝ) : Prop := P157 f ∧ P126 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and (r158 E) ((gt_zero (n51 E) rfl).trans (says_pos (b157 E))) (b126 E) (n51 E)
def P204 (f : ℕ → ℝ) : Prop := ¬P158 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_unless (r204 E) (n51 E) (n15 E) ((gt_zero (n51 E) rfl).trans (says_pos (b158 E)))
theorem g0 (E : Eqs s u f) : ¬(f 51 < f 50) ↔ ((-10000000:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r50 E) (n49 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 51 < f 54) ↔ ((s 0) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r54 E) (l0 E) (n48 E))))
theorem g2 (E : Eqs s u f) : ¬(f 51 < f 56) ↔ ((-10000000:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r56 E) (n49 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 51 < f 58) ↔ ((s 1) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r58 E) (l1 E) (n48 E))))
theorem g4 (E : Eqs s u f) : ¬(f 51 < f 60) ↔ ((-10000000:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r60 E) (n49 E) (l2 E))))
theorem g5 (E : Eqs s u f) : ¬(f 51 < f 62) ↔ ((s 2) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r62 E) (l2 E) (n48 E))))
theorem g6 (E : Eqs s u f) : ¬(f 51 < f 64) ↔ ((-10000000:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r64 E) (n49 E) (l3 E))))
theorem g7 (E : Eqs s u f) : ¬(f 51 < f 66) ↔ ((s 3) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r66 E) (l3 E) (n48 E))))
theorem g8 (E : Eqs s u f) : ¬(f 51 < f 68) ↔ ((-10000000:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r68 E) (n49 E) (l4 E))))
theorem g9 (E : Eqs s u f) : ¬(f 51 < f 70) ↔ ((s 4) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r70 E) (l4 E) (n48 E))))
theorem g10 (E : Eqs s u f) : ¬(f 51 < f 72) ↔ ((-10000000:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r72 E) (n49 E) (l5 E))))
theorem g11 (E : Eqs s u f) : ¬(f 51 < f 74) ↔ ((s 5) ≤ (10000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r74 E) (l5 E) (n48 E))))
theorem g12 (E : Eqs s u f) : ¬(f 51 < f 77) ↔ ((-2:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r77 E) (n76 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 51 < f 79) ↔ ((u 0) ≤ (2:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r79 E) (l9 E) (n17 E))))
theorem g14 (E : Eqs s u f) : ¬(f 51 < f 81) ↔ ((-2:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r81 E) (n76 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 51 < f 83) ↔ ((u 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r83 E) (l10 E) (n17 E))))
theorem g16 (E : Eqs s u f) : ¬(f 51 < f 85) ↔ ((-2:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r85 E) (n76 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 51 < f 87) ↔ ((u 2) ≤ (2:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r87 E) (l11 E) (n17 E))))
theorem g18 (E : Eqs s u f) : ¬(f 51 < f 89) ↔ ((1:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r89 E) (n15 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 51 < f 92) ↔ ((u 3) ≤ (10000000000000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r92 E) (l12 E) (n91 E))))
theorem g20 (E : Eqs s u f) : ¬(f 51 < f 94) ↔ ((1:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r94 E) (n15 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 51 < f 97) ↔ ((u 4) ≤ (10000000000000000000000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r97 E) (l13 E) (n96 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g22 (E : Eqs s u f) : ¬(f 51 < f 99) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r99 E) (l14 E)).trans (e0 (u 5)))))
theorem g23 (E : Eqs s u f) : ¬(f 51 < f 101) ↔ ((u 5) ≤ (1:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r101 E) (l14 E) (n15 E))))
theorem g24 (E : Eqs s u f) : ¬(f 51 < f 155) ↔ ((0:ℝ) ≤ (s 8)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((neg_of (r155 E) (l8 E)).trans (e0 (s 8)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 51 < f 8) ↔ ((s 8) ≤ (0:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((l8 E).trans (e1 (s 8)))))
noncomputable def p16 (s u : ℕ → ℝ) : ℝ := ((1:ℝ) - (u 5))
theorem t16 (E : Eqs s u f) : f 16 = (p16 s u) := (sub_of (r16 E) (n15 E) (l14 E))
theorem g26 (E : Eqs s u f) : (f 51 < f 16) ↔ ((u 5) < (1:ℝ)) := ((gt_zero (n51 E) rfl).trans (lt_iff (t16 E)))
theorem t18 (E : Eqs s u f) : f 18 = (c0 s u) := (sub_of (r18 E) (l0 E) (l3 E))
theorem t20 (E : Eqs s u f) : f 20 = (c1 s u) := (sub_of (r20 E) (l1 E) (l4 E))
theorem t23 (E : Eqs s u f) : f 23 = (c2 s u) := (sub_of (r23 E) (l2 E) (l5 E))
theorem e2 (x0 x1 x2 : ℝ) : (((x0 * x0) + (x1 * x1)) + (x2 * x2)) = (((x0 ^ 2) + (x1 ^ 2)) + (x2 ^ 2)) := by field_identity
theorem t25 (E : Eqs s u f) : f 25 = (c3 s u) := ((add_of (r25 E) (add_of (r22 E) (mul_of (r19 E) (t18 E) (t18 E)) (mul_of (r21 E) (t20 E) (t20 E))) (mul_of (r24 E) (t23 E) (t23 E))).trans (e2 (c0 s u) (c1 s u) (c2 s u)))
theorem e3 (x0 : ℝ) : ((1/1000000:ℝ) - x0) = (((1/1000:ℝ) ^ 2) - x0) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 51 < f 105) ↔ (((1/1000:ℝ) ^ 2) ≤ (c3 s u)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r105 E) (n104 E) (t25 E)).trans (e3 (c3 s u)))))
theorem e4 (x0 x1 x2 : ℝ) : ((((x0 * x0) + (x1 * x1)) + (x2 * x2)) - (1:ℝ)) = ((((x0 ^ 2) + (x1 ^ 2)) + (x2 ^ 2)) - (1:ℝ)) := by field_identity
theorem t113 (E : Eqs s u f) : f 113 = (abs (((((u 0) ^ 2) + ((u 1) ^ 2)) + ((u 2) ^ 2)) - (1:ℝ))) := (abs_of (r113 E) ((sub_of (r112 E) (add_of (r111 E) (add_of (r109 E) (mul_of (r107 E) (l9 E) (l9 E)) (mul_of (r108 E) (l10 E) (l10 E))) (mul_of (r110 E) (l11 E) (l11 E))) (n15 E)).trans (e4 (u 0) (u 1) (u 2))))
theorem g28 (E : Eqs s u f) : ¬(f 51 < f 115) ↔ ((abs (((((u 0) ^ 2) + ((u 1) ^ 2)) + ((u 2) ^ 2)) - (1:ℝ))) ≤ (1/1000000000000:ℝ)) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff (sub_of (r115 E) (t113 E) (n114 E))))
noncomputable def p121 (s u : ℕ → ℝ) : ℝ := ((((u 0) * (c0 s u)) + ((u 1) * (c1 s u))) + ((u 2) * (c2 s u)))
theorem t121 (E : Eqs s u f) : f 121 = (p121 s u) := (add_of (r121 E) (add_of (r119 E) (mul_of (r117 E) (l9 E) (t18 E)) (mul_of (r118 E) (l10 E) (t20 E))) (mul_of (r120 E) (l11 E) (t23 E)))
theorem e5 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : (((((x0 * x1) + (x2 * x3)) + (x4 * x5)) * (((x0 * x1) + (x2 * x3)) + (x4 * x5))) - (x6 * (1/1000000000000000000000000:ℝ))) = (((((x1 * x0) + (x3 * x2)) + (x5 * x4)) ^ 2) - ((1/1000000000000000000000000:ℝ) * x6)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 51 < f 125) ↔ ((((((c0 s u) * (u 0)) + ((c1 s u) * (u 1))) + ((c2 s u) * (u 2))) ^ 2) ≤ ((1/1000000000000000000000000:ℝ) * (c3 s u))) := ((not_congr (gt_zero (n51 E) rfl)).trans (le_iff ((sub_of (r125 E) (mul_of (r122 E) (t121 E) (t121 E)) (mul_of (r124 E) (t25 E) (n123 E))).trans (e5 (u 0) (c0 s u) (u 1) (c1 s u) (u 2) (c2 s u) (c3 s u)))))
theorem m127 (E : Eqs s u f) (h : Valid s u) : f 127 ≤ (10000000:ℝ) := abs_le_of (r127 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m128 (E : Eqs s u f) (h : Valid s u) : f 128 ≤ (10000000:ℝ) := abs_le_of (r128 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m129 (E : Eqs s u f) (h : Valid s u) : f 129 ≤ (20000000:ℝ) := add_bound (r129 E) (m127 E h) (m128 E h) (by norm_num)
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (10000000:ℝ) := abs_le_of (r130 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m131 (E : Eqs s u f) (h : Valid s u) : f 131 ≤ (30000000:ℝ) := add_bound (r131 E) (m129 E h) (m130 E h) (by norm_num)
theorem m132 (E : Eqs s u f) (h : Valid s u) : f 132 ≤ (10000000:ℝ) := abs_le_of (r132 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m133 (E : Eqs s u f) (h : Valid s u) : f 133 ≤ (40000000:ℝ) := add_bound (r133 E) (m131 E h) (m132 E h) (by norm_num)
theorem m134 (E : Eqs s u f) (h : Valid s u) : f 134 ≤ (10000000:ℝ) := abs_le_of (r134 E) (l4 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m135 (E : Eqs s u f) (h : Valid s u) : f 135 ≤ (50000000:ℝ) := add_bound (r135 E) (m133 E h) (m134 E h) (by norm_num)
theorem m136 (E : Eqs s u f) (h : Valid s u) : f 136 ≤ (10000000:ℝ) := abs_le_of (r136 E) (l5 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m137 (E : Eqs s u f) (h : Valid s u) : f 137 ≤ (60000000:ℝ) := add_bound (r137 E) (m135 E h) (m136 E h) (by norm_num)
theorem m138 (E : Eqs s u f) (h : Valid s u) : f 138 ≤ (0:ℝ) := abs_le_of (r138 E) (l8 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m139 (E : Eqs s u f) (h : Valid s u) : f 139 ≤ (60000000:ℝ) := add_bound (r139 E) (m137 E h) (m138 E h) (by norm_num)
theorem m140 (E : Eqs s u f) (h : Valid s u) : f 140 ≤ (2:ℝ) := abs_le_of (r140 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m141 (E : Eqs s u f) (h : Valid s u) : f 141 ≤ (60000002:ℝ) := add_bound (r141 E) (m139 E h) (m140 E h) (by norm_num)
theorem m142 (E : Eqs s u f) (h : Valid s u) : f 142 ≤ (2:ℝ) := abs_le_of (r142 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m143 (E : Eqs s u f) (h : Valid s u) : f 143 ≤ (60000004:ℝ) := add_bound (r143 E) (m141 E h) (m142 E h) (by norm_num)
theorem m144 (E : Eqs s u f) (h : Valid s u) : f 144 ≤ (2:ℝ) := abs_le_of (r144 E) (l11 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m145 (E : Eqs s u f) (h : Valid s u) : f 145 ≤ (60000006:ℝ) := add_bound (r145 E) (m143 E h) (m144 E h) (by norm_num)
theorem m146 (E : Eqs s u f) (h : Valid s u) : f 146 ≤ (10000000000000000:ℝ) := abs_le_of (r146 E) (l12 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m147 (E : Eqs s u f) (h : Valid s u) : f 147 ≤ (10000000060000006:ℝ) := add_bound (r147 E) (m145 E h) (m146 E h) (by norm_num)
theorem m148 (E : Eqs s u f) (h : Valid s u) : f 148 ≤ (10000000000000000000000000:ℝ) := abs_le_of (r148 E) (l13 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m149 (E : Eqs s u f) (h : Valid s u) : f 149 ≤ (10000000010000000060000006:ℝ) := add_bound (r149 E) (m147 E h) (m148 E h) (by norm_num)
theorem m150 (E : Eqs s u f) (h : Valid s u) : f 150 ≤ (1:ℝ) := abs_le_of (r150 E) (l14 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m151 (E : Eqs s u f) (h : Valid s u) : f 151 ≤ (10000000010000000060000007:ℝ) := add_bound (r151 E) (m149 E h) (m150 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P158 f) : Valid s u := by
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
  have q12 := q11.1
  have q13 := q11.2
  have q14 := q13.1
  have q15 := q13.2
  have q16 := q15.1
  have q17 := q15.2
  have q18 := q17.1
  have q19 := q17.2
  have q20 := q19.1
  have q21 := q19.2
  have q22 := q21.1
  have q23 := q21.2
  have q24 := q23.1
  have q25 := q23.2
  have q26 := q25.1
  have q27 := q25.2
  have q28 := q27.1
  have q29 := q27.2
  have q30 := q29.1
  have q31 := q29.2
  have q32 := q31.1
  have q33 := q31.2
  have q34 := q33.1
  have q35 := q33.2
  have q36 := q35.1
  have q37 := q35.2
  have q38 := q37.1
  have q39 := q37.2
  have q40 := q39.1
  have q41 := q39.2
  have q42 := q41.1
  have q43 := q41.2
  have q44 := q43.1
  have q45 := q43.2
  have q46 := q45.1
  have q47 := q45.2
  have q48 := q47.1
  have q49 := q47.2
  have q50 := q49.1
  have q51 := q49.2
  have q52 := q51.1
  have q53 := q51.2
  have q54 := q53.1
  have q55 := q53.2
  have q56 := q55.1
  have q57 := q55.2
  have q58 := q57.1
  have q59 := q57.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q59) (And.intro ((g1 E).1 q58) (And.intro ((g2 E).1 q56) (And.intro ((g3 E).1 q54) (And.intro ((g4 E).1 q52) (And.intro ((g5 E).1 q50) (And.intro ((g6 E).1 q48) ((g7 E).1 q46)))))))) (And.intro (And.intro ((g8 E).1 q44) (And.intro ((g9 E).1 q42) (And.intro ((g10 E).1 q40) (And.intro ((g11 E).1 q38) (And.intro ((g12 E).1 q36) (And.intro ((g13 E).1 q34) (And.intro ((g14 E).1 q32) ((g15 E).1 q30)))))))) (And.intro ((g16 E).1 q28) (And.intro ((g17 E).1 q26) (And.intro ((g18 E).1 q24) (And.intro ((g19 E).1 q22) (And.intro ((g20 E).1 q20) (And.intro ((g21 E).1 q18) (And.intro ((g22 E).1 q16) ((g23 E).1 q14)))))))))) (And.intro ((g24 E).1 q4) (And.intro ((g25 E).1 q2) (And.intro ((g26 E).1 q12) (And.intro ((g27 E).1 q10) (And.intro ((g28 E).1 q8) ((g29 E).1 q6)))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P158 f := by
  have v55 : P55 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v57 : P57 f := And.intro ((g2 E).2 h.1.1.2.2.1) v55
  have v59 : P59 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v57
  have v61 : P61 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v59
  have v63 : P63 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v61
  have v65 : P65 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v63
  have v67 : P67 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v65
  have v69 : P69 f := And.intro ((g8 E).2 h.1.2.1.1) v67
  have v71 : P71 f := And.intro ((g9 E).2 h.1.2.1.2.1) v69
  have v73 : P73 f := And.intro ((g10 E).2 h.1.2.1.2.2.1) v71
  have v75 : P75 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) v73
  have v78 : P78 f := And.intro ((g12 E).2 h.1.2.1.2.2.2.2.1) v75
  have v80 : P80 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) v78
  have v82 : P82 f := And.intro ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1) v80
  have v84 : P84 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) v82
  have v86 : P86 f := And.intro ((g16 E).2 h.1.2.2.1) v84
  have v88 : P88 f := And.intro ((g17 E).2 h.1.2.2.2.1) v86
  have v90 : P90 f := And.intro ((g18 E).2 h.1.2.2.2.2.1) v88
  have v93 : P93 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) v90
  have v95 : P95 f := And.intro ((g20 E).2 h.1.2.2.2.2.2.2.1) v93
  have v98 : P98 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2.1) v95
  have v100 : P100 f := And.intro ((g22 E).2 h.1.2.2.2.2.2.2.2.2.1) v98
  have v102 : P102 f := And.intro ((g23 E).2 h.1.2.2.2.2.2.2.2.2.2) v100
  have v103 : P103 f := And.intro ((g26 E).2 h.2.2.2.1) v102
  have v106 : P106 f := And.intro ((g27 E).2 h.2.2.2.2.1) v103
  have v116 : P116 f := And.intro ((g28 E).2 h.2.2.2.2.2.1) v106
  have v126 : P126 f := And.intro ((g29 E).2 h.2.2.2.2.2.2) v116
  have v156 : P156 f := And.intro ((g24 E).2 h.2.1) ((gt_zero (n51 E) rfl).2 (fits (r153 E) (n152 E) (m151 E h) (by norm_num)))
  have v157 : P157 f := And.intro ((g25 E).2 h.2.2.1) v156
  have v158 : P158 f := And.intro v157 v126
  exact v158
theorem valid (E : Eqs s u f) : f 51 < f 158 ↔ Valid s u :=
  ((gt_zero (n51 E) rfl).trans (says_pos (b158 E))).trans ⟨back E, forth E⟩
theorem e6 (x0 x1 x2 : ℝ) : ((x0 * x1) * (x2⁻¹)) = ((x0 * x1) / x2) := by field_identity
theorem t28 (E : Eqs s u f) : f 28 = (c4 s u) := ((mul_of (r28 E) (mul_of (r26 E) (l12 E) (t25 E)) (rcp_of (r27 E) (l13 E))).trans (e6 (u 3) (c3 s u) (u 4)))
theorem t29 (E : Eqs s u f) : f 29 = (c5 s u) := (add_of (r29 E) (n15 E) (t28 E))
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := (((c5 s u) * (c5 s u))⁻¹)
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (rcp_of (r31 E) (mul_of (r30 E) (t29 E) (t29 E)))
theorem e7 (x0 : ℝ) : ((1:ℝ) - ((2:ℝ) * ((x0 * x0)⁻¹))) = ((1:ℝ) - ((2:ℝ) / (x0 ^ 2))) := by field_identity
theorem t33 (E : Eqs s u f) : f 33 = (c6 s u) := ((sub_of (r33 E) (n15 E) (mul_of (r32 E) (n17 E) (t31 E))).trans (e7 (c5 s u)))
theorem e8 (x0 : ℝ) : (x0 * ((2:ℝ) + x0)) = (x0 * (x0 + (2:ℝ))) := by field_identity
theorem t37 (E : Eqs s u f) : f 37 = (Real.sqrt ((c4 s u) * ((c4 s u) + (2:ℝ)))) := (sqrt_of (r37 E) ((mul_of (r36 E) (t28 E) (add_of (r35 E) (n17 E) (t28 E))).trans (e8 (c4 s u))))
theorem e9 (x0 x1 : ℝ) : (((x0 * x0)⁻¹) * ((2:ℝ) * x1)) = (((2:ℝ) * x1) / (x0 ^ 2)) := by field_identity
theorem t39 (E : Eqs s u f) : f 39 = (c7 s u) := ((mul_of (r39 E) (t31 E) (mul_of (r38 E) (n17 E) (t37 E))).trans (e9 (c5 s u) (Real.sqrt ((c4 s u) * ((c4 s u) + (2:ℝ))))))
theorem e10 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((x0 * x1) + (x2 * ((x3 * x4) - (x5 * x6)))) = ((x1 * x0) + (x2 * ((x3 * x4) - (x5 * x6)))) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c8 s u) := ((add_of (r44 E) (mul_of (r34 E) (t18 E) (t33 E)) (mul_of (r43 E) (t39 E) (sub_of (r42 E) (mul_of (r40 E) (l10 E) (t23 E)) (mul_of (r41 E) (l11 E) (t20 E))))).trans (e10 (c0 s u) (c6 s u) (c7 s u) (u 1) (c2 s u) (u 2) (c1 s u)))
noncomputable def p45 (s u : ℕ → ℝ) : ℝ := ((c8 s u) - (c0 s u))
theorem t45 (E : Eqs s u f) : f 45 = (p45 s u) := (sub_of (r45 E) (t44 E) (t18 E))
theorem t47 (E : Eqs s u f) : f 47 = (c11 s u) := (add_of (r47 E) (l0 E) (mul_of (r46 E) (t16 E) (t45 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 159 = (c11 s u) := (pick_yes (r159 E) (valid E) h).trans (t47 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 159 = (s 0) := (pick_no (r159 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 8 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t165 (E : Eqs s u f) : f 165 = (c9 s u) := ((add_of (r165 E) (mul_of (r160 E) (t20 E) (t33 E)) (mul_of (r164 E) (t39 E) (sub_of (r163 E) (mul_of (r161 E) (l11 E) (t18 E)) (mul_of (r162 E) (l9 E) (t23 E))))).trans (e10 (c1 s u) (c6 s u) (c7 s u) (u 2) (c0 s u) (u 0) (c2 s u)))
noncomputable def p166 (s u : ℕ → ℝ) : ℝ := ((c9 s u) - (c1 s u))
theorem t166 (E : Eqs s u f) : f 166 = (p166 s u) := (sub_of (r166 E) (t165 E) (t20 E))
theorem t168 (E : Eqs s u f) : f 168 = (c12 s u) := (add_of (r168 E) (l1 E) (mul_of (r167 E) (t16 E) (t166 E)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 169 = (c12 s u) := (pick_yes (r169 E) (valid E) h).trans (t168 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 169 = (s 1) := (pick_no (r169 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 8 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t175 (E : Eqs s u f) : f 175 = (c10 s u) := ((add_of (r175 E) (mul_of (r170 E) (t23 E) (t33 E)) (mul_of (r174 E) (t39 E) (sub_of (r173 E) (mul_of (r171 E) (l9 E) (t20 E)) (mul_of (r172 E) (l10 E) (t18 E))))).trans (e10 (c2 s u) (c6 s u) (c7 s u) (u 0) (c1 s u) (u 1) (c0 s u)))
noncomputable def p176 (s u : ℕ → ℝ) : ℝ := ((c10 s u) - (c2 s u))
theorem t176 (E : Eqs s u f) : f 176 = (p176 s u) := (sub_of (r176 E) (t175 E) (t23 E))
theorem t178 (E : Eqs s u f) : f 178 = (c13 s u) := (add_of (r178 E) (l2 E) (mul_of (r177 E) (t16 E) (t176 E)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 179 = (c13 s u) := (pick_yes (r179 E) (valid E) h).trans (t178 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 179 = (s 2) := (pick_no (r179 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 8 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t181 (E : Eqs s u f) : f 181 = (c14 s u) := (sub_of (r181 E) (l3 E) (mul_of (r180 E) (l14 E) (t45 E)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 182 = (c14 s u) := (pick_yes (r182 E) (valid E) h).trans (t181 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 182 = (s 3) := (pick_no (r182 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 8 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t184 (E : Eqs s u f) : f 184 = (c15 s u) := (sub_of (r184 E) (l4 E) (mul_of (r183 E) (l14 E) (t166 E)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 185 = (c15 s u) := (pick_yes (r185 E) (valid E) h).trans (t184 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 185 = (s 4) := (pick_no (r185 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 8 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t187 (E : Eqs s u f) : f 187 = (c16 s u) := (sub_of (r187 E) (l5 E) (mul_of (r186 E) (l14 E) (t176 E)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 188 = (c16 s u) := (pick_yes (r188 E) (valid E) h).trans (t187 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 188 = (s 5) := (pick_no (r188 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 8 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 189 = (c17 s u) := (pick_yes (r189 E) (valid E) h).trans (t33 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 189 = (s 6) := (pick_no (r189 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 8 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e11 (x0 x1 x2 x3 x4 x5 : ℝ) : (((((x0 * x0) - (x1 * x1)) + ((x2 * x2) - (x3 * x3))) + ((x4 * x4) - (x5 * x5))) * (1/2:ℝ)) = (((((x0 ^ 2) - (x1 ^ 2)) + ((x2 ^ 2) - (x3 ^ 2))) + ((x4 ^ 2) - (x5 ^ 2))) / (2:ℝ)) := by field_identity
theorem t202 (E : Eqs s u f) : f 202 = (c18 s u) := ((mul_of (r202 E) (add_of (r200 E) (add_of (r196 E) (sub_of (r192 E) (mul_of (r190 E) (t47 E) (t47 E)) (mul_of (r191 E) (l0 E) (l0 E))) (sub_of (r195 E) (mul_of (r193 E) (t168 E) (t168 E)) (mul_of (r194 E) (l1 E) (l1 E)))) (sub_of (r199 E) (mul_of (r197 E) (t178 E) (t178 E)) (mul_of (r198 E) (l2 E) (l2 E)))) (n201 E)).trans (e11 (c11 s u) (s 0) (c12 s u) (s 1) (c13 s u) (s 2)))
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 203 = (c18 s u) := (pick_yes (r203 E) (valid E) h).trans (t202 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 203 = (s 7) := (pick_no (r203 E) (valid E) h).trans (l7 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 8 then 1 else s 7 := (w7 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y8 (E : Eqs s u f) (h : Valid s u) : f 204 = (0:ℝ) := (pick_yes (r204 E) (valid E) h).trans (n51 E)
theorem w8 (E : Eqs s u f) (h : ¬Valid s u) : f 204 = (1:ℝ) := (pick_no (r204 E) (valid E) h).trans (n15 E)
theorem Y8 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 8 = next s u 8 := y8 (eqs s u) h
theorem W8 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 8 = if 8 = 8 then 1 else s 8 := (w8 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 80776883702796780655937978520229834467508180510384109826048000 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 12854271460659545256798394251507468077255949485836527556591616 k = true → prog.defR s u k := closed_sound (C := 12854271460659545256798394251507468077255949485836527556591616) (K := []) (N := [13, 30]) (R := [36]) wf (by decide +kernel) trivial (And.intro (ne_of (l13 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.2.2.1))) (And.intro (ne_of (mul_of (r30 (eqs s u)) (t29 (eqs s u)) (t29 (eqs s u))) (LT.lt.ne' (mul_pos (show (0:ℝ) < (c5 s u) from (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (show (0:ℝ) < (c4 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ) < (1/1000:ℝ)) 2) h.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.2.2.1))))) (show (0:ℝ) < (c5 s u) from (add_pos (by norm_num : (0:ℝ) < (1:ℝ)) (show (0:ℝ) < (c4 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ) < (1/1000:ℝ)) 2) h.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.2.2.1)))))))) trivial)) (And.intro (nn_of (mul_of (r36 (eqs s u)) (t28 (eqs s u)) (add_of (r35 (eqs s u)) (n17 (eqs s u)) (t28 (eqs s u)))) (le_of_lt (mul_pos (show (0:ℝ) < (c4 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ) < (1/1000:ℝ)) 2) h.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.2.2.1))) (add_pos (by norm_num : (0:ℝ) < (2:ℝ)) (show (0:ℝ) < (c4 s u) from (div_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.1) (lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ) < (1/1000:ℝ)) 2) h.2.2.2.2.1)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.2.2.2.2.1))))))) trivial)
theorem V0 (h : Valid s u) : prog.defR s u 47 := dV h 47 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 144) (c := .gt) (a := 158) (b := 51) (x := 47) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 168 := dV h 168 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 154) (c := .gt) (a := 158) (b := 51) (x := 168) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 178 := dV h 178 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 164) (c := .gt) (a := 158) (b := 51) (x := 178) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 181 := dV h 181 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 167) (c := .gt) (a := 158) (b := 51) (x := 181) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 184 := dV h 184 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 170) (c := .gt) (a := 158) (b := 51) (x := 184) (y := 4) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 187 := dV h 187 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 173) (c := .gt) (a := 158) (b := 51) (x := 187) (y := 5) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 33 := dV h 33 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 174) (c := .gt) (a := 158) (b := 51) (x := 33) (y := 6) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 202 := dV h 202 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 188) (c := .gt) (a := 158) (b := 51) (x := 202) (y := 7) wf (by decide +kernel) (by decide +kernel) (dU s u 158 (by decide +kernel) (by decide +kernel)) (dU s u 51 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 7) (by decide)))
theorem D8 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 8 0) := (dU s u 204 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 9 6 8 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h)) (Y8 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 8 then 1 else s j) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h)) (W8 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 9) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u)) (D8 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 9 6 8 Valid next := judged

#print axioms verdict
