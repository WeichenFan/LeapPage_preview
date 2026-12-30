import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract erlang_delay_line, SHA-256 7722079d20b06450dc656d34171b2539234e6503f2c2c7eee302984b0aab918c. `s j` are the states, `u k` the inputs:
(s 0) x[0]
(s 1) x[1]
(s 2) x[2]
(s 3) x[3]
(s 4) x[4]
(s 5) x[5]
(s 6) x[6]
(s 7) x[7]
(s 8) triggered
(s 9) y_out
(s 10) invalid
(u 0) tau_d
(u 1) K_dc
(u 2) V_trig
(u 3) dt
(u 4) u_in
-/

/-- stage_rate[0] -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((u 4) - (s 0))) / (u 0))
/-- stage_rate[1] -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((s 0) - (s 1))) / (u 0))
/-- stage_rate[2] -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((s 1) - (s 2))) / (u 0))
/-- stage_rate[3] -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((s 2) - (s 3))) / (u 0))
/-- stage_rate[4] -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((s 3) - (s 4))) / (u 0))
/-- stage_rate[5] -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((s 4) - (s 5))) / (u 0))
/-- stage_rate[6] -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((s 5) - (s 6))) / (u 0))
/-- stage_rate[7] -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((8:ℝ) * ((s 6) - (s 7))) / (u 0))
/-- next.x[0] -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 3) * (c0 s u)))
/-- next.x[1] -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 3) * (c1 s u)))
/-- next.x[2] -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 3) * (c2 s u)))
/-- next.x[3] -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := ((s 3) + ((u 3) * (c3 s u)))
/-- next.x[4] -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := ((s 4) + ((u 3) * (c4 s u)))
/-- next.x[5] -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := ((s 5) + ((u 3) * (c5 s u)))
/-- next.x[6] -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := ((s 6) + ((u 3) * (c6 s u)))
/-- next.x[7] -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := ((s 7) + ((u 3) * (c7 s u)))
/-- next.y_out -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := ((u 1) * (c15 s u))
/-- next.triggered -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (sel ((u 2) ≤ (abs (c16 s u))) (1:ℝ) (s 8))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-100:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (100:ℝ)) ∧ ((-100:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (100:ℝ)) ∧ ((-100:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (100:ℝ)) ∧ ((-100:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (100:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((-100:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (100:ℝ)) ∧ ((-100:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (100:ℝ)) ∧ ((-100:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (100:ℝ)) ∧ ((-100:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (100:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 8)) ∧ ((s 8) ≤ (1:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (10:ℝ)) ∧ ((-100:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (100:ℝ)) ∧ ((1/100:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (100:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((1/10000000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1:ℝ)) ∧ ((-100:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (100:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 10)) ∧ ((s 10) ≤ (0:ℝ)) ∧ (((8:ℝ) * (u 3)) ≤ (u 0))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c8 s u), (c9 s u), (c10 s u), (c11 s u), (c12 s u), (c13 s u), (c14 s u), (c15 s u), (c17 s u), (c16 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨11, 5, [
    .lit 0x4020000000000000 (8) 1,
    .bin .sub 15 0,
    .bin .mul 16 17,
    .una .rcp 11,
    .bin .mul 18 19,
    .bin .mul 14 20,
    .bin .add 0 21,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 25 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 26 27 23 27,
    .bin .sub 23 28,
    .bin .sub 0 24,
    .ite .gt 30 27 27 29,
    .bin .sub 25 1,
    .ite .gt 32 27 23 27,
    .bin .sub 23 33,
    .bin .sub 1 24,
    .ite .gt 35 27 27 34,
    .ite .gt 31 27 36 27,
    .bin .sub 25 2,
    .ite .gt 38 27 23 27,
    .bin .sub 23 39,
    .bin .sub 2 24,
    .ite .gt 41 27 27 40,
    .ite .gt 37 27 42 27,
    .bin .sub 25 3,
    .ite .gt 44 27 23 27,
    .bin .sub 23 45,
    .bin .sub 3 24,
    .ite .gt 47 27 27 46,
    .ite .gt 43 27 48 27,
    .bin .sub 25 4,
    .ite .gt 50 27 23 27,
    .bin .sub 23 51,
    .bin .sub 4 24,
    .ite .gt 53 27 27 52,
    .ite .gt 49 27 54 27,
    .bin .sub 25 5,
    .ite .gt 56 27 23 27,
    .bin .sub 23 57,
    .bin .sub 5 24,
    .ite .gt 59 27 27 58,
    .ite .gt 55 27 60 27,
    .bin .sub 25 6,
    .ite .gt 62 27 23 27,
    .bin .sub 23 63,
    .bin .sub 6 24,
    .ite .gt 65 27 27 64,
    .ite .gt 61 27 66 27,
    .bin .sub 25 7,
    .ite .gt 68 27 23 27,
    .bin .sub 23 69,
    .bin .sub 7 24,
    .ite .gt 71 27 27 70,
    .ite .gt 67 27 72 27,
    .una .neg 8,
    .ite .gt 74 27 23 27,
    .bin .sub 23 75,
    .bin .sub 8 23,
    .ite .gt 77 27 27 76,
    .ite .gt 73 27 78 27,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 80 11,
    .ite .gt 81 27 23 27,
    .bin .sub 23 82,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 11 84,
    .ite .gt 85 27 27 83,
    .ite .gt 79 27 86 27,
    .bin .sub 25 12,
    .ite .gt 88 27 23 27,
    .bin .sub 23 89,
    .bin .sub 12 24,
    .ite .gt 91 27 27 90,
    .ite .gt 87 27 92 27,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 94 13,
    .ite .gt 95 27 23 27,
    .bin .sub 23 96,
    .bin .sub 13 24,
    .ite .gt 98 27 27 97,
    .ite .gt 93 27 99 27,
    .lit 0x3e7ad7f29abcaf48 (1) 10000000,
    .bin .sub 101 14,
    .ite .gt 102 27 23 27,
    .bin .sub 23 103,
    .bin .sub 14 23,
    .ite .gt 105 27 27 104,
    .ite .gt 100 27 106 27,
    .bin .sub 25 15,
    .ite .gt 108 27 23 27,
    .bin .sub 23 109,
    .bin .sub 15 24,
    .ite .gt 111 27 27 110,
    .ite .gt 107 27 112 27,
    .bin .mul 14 16,
    .bin .sub 114 11,
    .ite .gt 115 27 27 113,
    .una .abs 0,
    .una .abs 1,
    .bin .add 117 118,
    .una .abs 2,
    .bin .add 119 120,
    .una .abs 3,
    .bin .add 121 122,
    .una .abs 4,
    .bin .add 123 124,
    .una .abs 5,
    .bin .add 125 126,
    .una .abs 6,
    .bin .add 127 128,
    .una .abs 7,
    .bin .add 129 130,
    .una .abs 8,
    .bin .add 131 132,
    .una .abs 10,
    .bin .add 133 134,
    .una .abs 11,
    .bin .add 135 136,
    .una .abs 12,
    .bin .add 137 138,
    .una .abs 13,
    .bin .add 139 140,
    .una .abs 14,
    .bin .add 141 142,
    .una .abs 15,
    .bin .add 143 144,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 146 145,
    .ite .gt 147 27 23 27,
    .una .neg 10,
    .ite .gt 149 27 27 148,
    .ite .gt 10 27 27 150,
    .ite .gt 151 27 116 27,
    .ite .gt 152 27 22 0,
    .bin .sub 0 1,
    .bin .mul 16 154,
    .bin .mul 19 155,
    .bin .mul 14 156,
    .bin .add 1 157,
    .ite .gt 152 27 158 1,
    .bin .sub 1 2,
    .bin .mul 16 160,
    .bin .mul 19 161,
    .bin .mul 14 162,
    .bin .add 2 163,
    .ite .gt 152 27 164 2,
    .bin .sub 2 3,
    .bin .mul 16 166,
    .bin .mul 19 167,
    .bin .mul 14 168,
    .bin .add 3 169,
    .ite .gt 152 27 170 3,
    .bin .sub 3 4,
    .bin .mul 16 172,
    .bin .mul 19 173,
    .bin .mul 14 174,
    .bin .add 4 175,
    .ite .gt 152 27 176 4,
    .bin .sub 4 5,
    .bin .mul 16 178,
    .bin .mul 19 179,
    .bin .mul 14 180,
    .bin .add 5 181,
    .ite .gt 152 27 182 5,
    .bin .sub 5 6,
    .bin .mul 16 184,
    .bin .mul 19 185,
    .bin .mul 14 186,
    .bin .add 6 187,
    .ite .gt 152 27 188 6,
    .bin .sub 6 7,
    .bin .mul 16 190,
    .bin .mul 19 191,
    .bin .mul 14 192,
    .bin .add 7 193,
    .ite .gt 152 27 194 7,
    .bin .mul 12 194,
    .una .abs 196,
    .bin .sub 13 197,
    .ite .gt 198 27 8 23,
    .ite .gt 152 27 199 8,
    .ite .gt 152 27 196 9,
    .ite .gt 152 27 27 23,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392],
  [153, 159, 165, 171, 177, 183, 189, 195, 200, 201, 202], [⟨.ge, 0, 25⟩, ⟨.le, 0, 24⟩, ⟨.ge, 1, 25⟩, ⟨.le, 1, 24⟩, ⟨.ge, 2, 25⟩, ⟨.le, 2, 24⟩, ⟨.ge, 3, 25⟩, ⟨.le, 3, 24⟩, ⟨.ge, 4, 25⟩, ⟨.le, 4, 24⟩, ⟨.ge, 5, 25⟩, ⟨.le, 5, 24⟩, ⟨.ge, 6, 25⟩, ⟨.le, 6, 24⟩, ⟨.ge, 7, 25⟩, ⟨.le, 7, 24⟩, ⟨.ge, 8, 27⟩, ⟨.le, 8, 23⟩, ⟨.ge, 10, 27⟩, ⟨.le, 10, 27⟩, ⟨.ge, 11, 203⟩, ⟨.le, 11, 84⟩, ⟨.ge, 12, 25⟩, ⟨.le, 12, 24⟩, ⟨.ge, 13, 204⟩, ⟨.le, 13, 24⟩, ⟨.ge, 14, 205⟩, ⟨.le, 14, 23⟩, ⟨.ge, 15, 25⟩, ⟨.le, 15, 24⟩]⟩

def B0 : List Node := [.lit 0x4020000000000000 (8) 1, .bin .sub 15 0, .bin .mul 16 17, .una .rcp 11, .bin .mul 18 19, .bin .mul 14 20, .bin .add 0 21, .lit 0x3ff0000000000000 (1) 1, .lit 0x4059000000000000 (100) 1, .lit 0xc059000000000000 (-100) 1, .bin .sub 25 0, .lit 0x0000000000000000 (0) 1, .ite .gt 26 27 23 27, .bin .sub 23 28, .bin .sub 0 24, .ite .gt 30 27 27 29, .bin .sub 25 1, .ite .gt 32 27 23 27, .bin .sub 23 33, .bin .sub 1 24, .ite .gt 35 27 27 34, .ite .gt 31 27 36 27, .bin .sub 25 2, .ite .gt 38 27 23 27, .bin .sub 23 39]
def B1 : List Node := [.bin .sub 2 24, .ite .gt 41 27 27 40, .ite .gt 37 27 42 27, .bin .sub 25 3, .ite .gt 44 27 23 27, .bin .sub 23 45, .bin .sub 3 24, .ite .gt 47 27 27 46, .ite .gt 43 27 48 27, .bin .sub 25 4, .ite .gt 50 27 23 27, .bin .sub 23 51, .bin .sub 4 24, .ite .gt 53 27 27 52, .ite .gt 49 27 54 27, .bin .sub 25 5, .ite .gt 56 27 23 27, .bin .sub 23 57, .bin .sub 5 24, .ite .gt 59 27 27 58, .ite .gt 55 27 60 27, .bin .sub 25 6, .ite .gt 62 27 23 27, .bin .sub 23 63, .bin .sub 6 24]
def B2 : List Node := [.ite .gt 65 27 27 64, .ite .gt 61 27 66 27, .bin .sub 25 7, .ite .gt 68 27 23 27, .bin .sub 23 69, .bin .sub 7 24, .ite .gt 71 27 27 70, .ite .gt 67 27 72 27, .una .neg 8, .ite .gt 74 27 23 27, .bin .sub 23 75, .bin .sub 8 23, .ite .gt 77 27 27 76, .ite .gt 73 27 78 27, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 80 11, .ite .gt 81 27 23 27, .bin .sub 23 82, .lit 0x4024000000000000 (10) 1, .bin .sub 11 84, .ite .gt 85 27 27 83, .ite .gt 79 27 86 27, .bin .sub 25 12, .ite .gt 88 27 23 27, .bin .sub 23 89]
def B3 : List Node := [.bin .sub 12 24, .ite .gt 91 27 27 90, .ite .gt 87 27 92 27, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 94 13, .ite .gt 95 27 23 27, .bin .sub 23 96, .bin .sub 13 24, .ite .gt 98 27 27 97, .ite .gt 93 27 99 27, .lit 0x3e7ad7f29abcaf48 (1) 10000000, .bin .sub 101 14, .ite .gt 102 27 23 27, .bin .sub 23 103, .bin .sub 14 23, .ite .gt 105 27 27 104, .ite .gt 100 27 106 27, .bin .sub 25 15, .ite .gt 108 27 23 27, .bin .sub 23 109, .bin .sub 15 24, .ite .gt 111 27 27 110, .ite .gt 107 27 112 27, .bin .mul 14 16, .bin .sub 114 11]
def B4 : List Node := [.ite .gt 115 27 27 113, .una .abs 0, .una .abs 1, .bin .add 117 118, .una .abs 2, .bin .add 119 120, .una .abs 3, .bin .add 121 122, .una .abs 4, .bin .add 123 124, .una .abs 5, .bin .add 125 126, .una .abs 6, .bin .add 127 128, .una .abs 7, .bin .add 129 130, .una .abs 8, .bin .add 131 132, .una .abs 10, .bin .add 133 134, .una .abs 11, .bin .add 135 136, .una .abs 12, .bin .add 137 138, .una .abs 13]
def B5 : List Node := [.bin .add 139 140, .una .abs 14, .bin .add 141 142, .una .abs 15, .bin .add 143 144, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 146 145, .ite .gt 147 27 23 27, .una .neg 10, .ite .gt 149 27 27 148, .ite .gt 10 27 27 150, .ite .gt 151 27 116 27, .ite .gt 152 27 22 0, .bin .sub 0 1, .bin .mul 16 154, .bin .mul 19 155, .bin .mul 14 156, .bin .add 1 157, .ite .gt 152 27 158 1, .bin .sub 1 2, .bin .mul 16 160, .bin .mul 19 161, .bin .mul 14 162, .bin .add 2 163, .ite .gt 152 27 164 2]
def B6 : List Node := [.bin .sub 2 3, .bin .mul 16 166, .bin .mul 19 167, .bin .mul 14 168, .bin .add 3 169, .ite .gt 152 27 170 3, .bin .sub 3 4, .bin .mul 16 172, .bin .mul 19 173, .bin .mul 14 174, .bin .add 4 175, .ite .gt 152 27 176 4, .bin .sub 4 5, .bin .mul 16 178, .bin .mul 19 179, .bin .mul 14 180, .bin .add 5 181, .ite .gt 152 27 182 5, .bin .sub 5 6, .bin .mul 16 184, .bin .mul 19 185, .bin .mul 14 186, .bin .add 6 187, .ite .gt 152 27 188 6, .bin .sub 6 7]
def B7 : List Node := [.bin .mul 16 190, .bin .mul 19 191, .bin .mul 14 192, .bin .add 7 193, .ite .gt 152 27 194 7, .bin .mul 12 194, .una .abs 196, .bin .sub 13 197, .ite .gt 198 27 8 23, .ite .gt 152 27 199 8, .ite .gt 152 27 196 9, .ite .gt 152 27 27 23, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392]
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
  state : ∀ k < 11, f k = s k
  input : ∀ k < 5, f (11 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 16 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 17 = f 15 - f 0 ∧ f 18 = f 16 * f 17 ∧ f 19 = (f 11)⁻¹ ∧ f 20 = f 18 * f 19 ∧ f 21 = f 14 * f 20 ∧ f 22 = f 0 + f 21 ∧ f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 24 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 25 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = f 25 - f 0 ∧ f 27 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 28 = sel (f 27 < f 26) (f 23) (f 27) ∧ f 29 = f 23 - f 28 ∧ f 30 = f 0 - f 24 ∧ f 31 = sel (f 27 < f 30) (f 27) (f 29) ∧ f 32 = f 25 - f 1 ∧ f 33 = sel (f 27 < f 32) (f 23) (f 27) ∧ f 34 = f 23 - f 33 ∧ f 35 = f 1 - f 24 ∧ f 36 = sel (f 27 < f 35) (f 27) (f 34) ∧ f 37 = sel (f 27 < f 31) (f 36) (f 27) ∧ f 38 = f 25 - f 2 ∧ f 39 = sel (f 27 < f 38) (f 23) (f 27) ∧ f 40 = f 23 - f 39 ∧ True := (k0 E).1
theorem r16 (E : Eqs s u f) : f 16 = (((8) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r17 (E : Eqs s u f) : f 17 = f 15 - f 0 := (S0 E).2.1
theorem r18 (E : Eqs s u f) : f 18 = f 16 * f 17 := (S0 E).2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (f 11)⁻¹ := (S0 E).2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 18 * f 19 := (S0 E).2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 14 * f 20 := (S0 E).2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 0 + f 21 := (S0 E).2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 27 < f 26) (f 23) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 23 - f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 0 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 27 < f 30) (f 27) (f 29) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 25 - f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 27 < f 32) (f 23) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 23 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 1 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 27 < f 35) (f 27) (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 27 < f 31) (f 36) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 25 - f 2 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 27 < f 38) (f 23) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 23 - f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 41 = f 2 - f 24 ∧ f 42 = sel (f 27 < f 41) (f 27) (f 40) ∧ f 43 = sel (f 27 < f 37) (f 42) (f 27) ∧ f 44 = f 25 - f 3 ∧ f 45 = sel (f 27 < f 44) (f 23) (f 27) ∧ f 46 = f 23 - f 45 ∧ f 47 = f 3 - f 24 ∧ f 48 = sel (f 27 < f 47) (f 27) (f 46) ∧ f 49 = sel (f 27 < f 43) (f 48) (f 27) ∧ f 50 = f 25 - f 4 ∧ f 51 = sel (f 27 < f 50) (f 23) (f 27) ∧ f 52 = f 23 - f 51 ∧ f 53 = f 4 - f 24 ∧ f 54 = sel (f 27 < f 53) (f 27) (f 52) ∧ f 55 = sel (f 27 < f 49) (f 54) (f 27) ∧ f 56 = f 25 - f 5 ∧ f 57 = sel (f 27 < f 56) (f 23) (f 27) ∧ f 58 = f 23 - f 57 ∧ f 59 = f 5 - f 24 ∧ f 60 = sel (f 27 < f 59) (f 27) (f 58) ∧ f 61 = sel (f 27 < f 55) (f 60) (f 27) ∧ f 62 = f 25 - f 6 ∧ f 63 = sel (f 27 < f 62) (f 23) (f 27) ∧ f 64 = f 23 - f 63 ∧ f 65 = f 6 - f 24 ∧ True := (k1 E).1
theorem r41 (E : Eqs s u f) : f 41 = f 2 - f 24 := (S1 E).1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 27 < f 41) (f 27) (f 40) := (S1 E).2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 27 < f 37) (f 42) (f 27) := (S1 E).2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 25 - f 3 := (S1 E).2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 27 < f 44) (f 23) (f 27) := (S1 E).2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 23 - f 45 := (S1 E).2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 3 - f 24 := (S1 E).2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 27 < f 47) (f 27) (f 46) := (S1 E).2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 27 < f 43) (f 48) (f 27) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 25 - f 4 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 27 < f 50) (f 23) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 23 - f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 4 - f 24 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 27 < f 53) (f 27) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 27 < f 49) (f 54) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 25 - f 5 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 27 < f 56) (f 23) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 23 - f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 5 - f 24 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 27 < f 59) (f 27) (f 58) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 27 < f 55) (f 60) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 25 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 27 < f 62) (f 23) (f 27) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 23 - f 63 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 6 - f 24 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 66 = sel (f 27 < f 65) (f 27) (f 64) ∧ f 67 = sel (f 27 < f 61) (f 66) (f 27) ∧ f 68 = f 25 - f 7 ∧ f 69 = sel (f 27 < f 68) (f 23) (f 27) ∧ f 70 = f 23 - f 69 ∧ f 71 = f 7 - f 24 ∧ f 72 = sel (f 27 < f 71) (f 27) (f 70) ∧ f 73 = sel (f 27 < f 67) (f 72) (f 27) ∧ f 74 = -f 8 ∧ f 75 = sel (f 27 < f 74) (f 23) (f 27) ∧ f 76 = f 23 - f 75 ∧ f 77 = f 8 - f 23 ∧ f 78 = sel (f 27 < f 77) (f 27) (f 76) ∧ f 79 = sel (f 27 < f 73) (f 78) (f 27) ∧ f 80 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 81 = f 80 - f 11 ∧ f 82 = sel (f 27 < f 81) (f 23) (f 27) ∧ f 83 = f 23 - f 82 ∧ f 84 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 85 = f 11 - f 84 ∧ f 86 = sel (f 27 < f 85) (f 27) (f 83) ∧ f 87 = sel (f 27 < f 79) (f 86) (f 27) ∧ f 88 = f 25 - f 12 ∧ f 89 = sel (f 27 < f 88) (f 23) (f 27) ∧ f 90 = f 23 - f 89 ∧ True := (k2 E).1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 27 < f 65) (f 27) (f 64) := (S2 E).1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 27 < f 61) (f 66) (f 27) := (S2 E).2.1
theorem r68 (E : Eqs s u f) : f 68 = f 25 - f 7 := (S2 E).2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 27 < f 68) (f 23) (f 27) := (S2 E).2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 23 - f 69 := (S2 E).2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 7 - f 24 := (S2 E).2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 27 < f 71) (f 27) (f 70) := (S2 E).2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 27 < f 67) (f 72) (f 27) := (S2 E).2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = -f 8 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 27 < f 74) (f 23) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 23 - f 75 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 8 - f 23 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 27 < f 77) (f 27) (f 76) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 27 < f 73) (f 78) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 80 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 27 < f 81) (f 23) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 23 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 11 - f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 27 < f 85) (f 27) (f 83) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 27 < f 79) (f 86) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 25 - f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 27 < f 88) (f 23) (f 27) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 23 - f 89 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 91 = f 12 - f 24 ∧ f 92 = sel (f 27 < f 91) (f 27) (f 90) ∧ f 93 = sel (f 27 < f 87) (f 92) (f 27) ∧ f 94 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 95 = f 94 - f 13 ∧ f 96 = sel (f 27 < f 95) (f 23) (f 27) ∧ f 97 = f 23 - f 96 ∧ f 98 = f 13 - f 24 ∧ f 99 = sel (f 27 < f 98) (f 27) (f 97) ∧ f 100 = sel (f 27 < f 93) (f 99) (f 27) ∧ f 101 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ∧ f 102 = f 101 - f 14 ∧ f 103 = sel (f 27 < f 102) (f 23) (f 27) ∧ f 104 = f 23 - f 103 ∧ f 105 = f 14 - f 23 ∧ f 106 = sel (f 27 < f 105) (f 27) (f 104) ∧ f 107 = sel (f 27 < f 100) (f 106) (f 27) ∧ f 108 = f 25 - f 15 ∧ f 109 = sel (f 27 < f 108) (f 23) (f 27) ∧ f 110 = f 23 - f 109 ∧ f 111 = f 15 - f 24 ∧ f 112 = sel (f 27 < f 111) (f 27) (f 110) ∧ f 113 = sel (f 27 < f 107) (f 112) (f 27) ∧ f 114 = f 14 * f 16 ∧ f 115 = f 114 - f 11 ∧ True := (k3 E).1
theorem r91 (E : Eqs s u f) : f 91 = f 12 - f 24 := (S3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 27 < f 91) (f 27) (f 90) := (S3 E).2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 27 < f 87) (f 92) (f 27) := (S3 E).2.2.1
theorem r94 (E : Eqs s u f) : f 94 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S3 E).2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 94 - f 13 := (S3 E).2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 27 < f 95) (f 23) (f 27) := (S3 E).2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 23 - f 96 := (S3 E).2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 13 - f 24 := (S3 E).2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 27 < f 98) (f 27) (f 97) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 27 < f 93) (f 99) (f 27) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 101 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 27 < f 102) (f 23) (f 27) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 23 - f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 14 - f 23 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 27 < f 105) (f 27) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 27 < f 100) (f 106) (f 27) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 25 - f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 27 < f 108) (f 23) (f 27) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 23 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 15 - f 24 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 27 < f 111) (f 27) (f 110) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 27 < f 107) (f 112) (f 27) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 14 * f 16 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 114 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 116 = sel (f 27 < f 115) (f 27) (f 113) ∧ f 117 = |f 0| ∧ f 118 = |f 1| ∧ f 119 = f 117 + f 118 ∧ f 120 = |f 2| ∧ f 121 = f 119 + f 120 ∧ f 122 = |f 3| ∧ f 123 = f 121 + f 122 ∧ f 124 = |f 4| ∧ f 125 = f 123 + f 124 ∧ f 126 = |f 5| ∧ f 127 = f 125 + f 126 ∧ f 128 = |f 6| ∧ f 129 = f 127 + f 128 ∧ f 130 = |f 7| ∧ f 131 = f 129 + f 130 ∧ f 132 = |f 8| ∧ f 133 = f 131 + f 132 ∧ f 134 = |f 10| ∧ f 135 = f 133 + f 134 ∧ f 136 = |f 11| ∧ f 137 = f 135 + f 136 ∧ f 138 = |f 12| ∧ f 139 = f 137 + f 138 ∧ f 140 = |f 13| ∧ True := (k4 E).1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 27 < f 115) (f 27) (f 113) := (S4 E).1
theorem r117 (E : Eqs s u f) : f 117 = |f 0| := (S4 E).2.1
theorem r118 (E : Eqs s u f) : f 118 = |f 1| := (S4 E).2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 117 + f 118 := (S4 E).2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = |f 2| := (S4 E).2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 119 + f 120 := (S4 E).2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = |f 3| := (S4 E).2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 121 + f 122 := (S4 E).2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = |f 4| := (S4 E).2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 123 + f 124 := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = |f 5| := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 125 + f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = |f 6| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 127 + f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = |f 7| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 129 + f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = |f 8| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 131 + f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = |f 10| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 133 + f 134 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = |f 11| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 135 + f 136 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = |f 12| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 137 + f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = |f 13| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 141 = f 139 + f 140 ∧ f 142 = |f 14| ∧ f 143 = f 141 + f 142 ∧ f 144 = |f 15| ∧ f 145 = f 143 + f 144 ∧ f 146 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 147 = f 146 - f 145 ∧ f 148 = sel (f 27 < f 147) (f 23) (f 27) ∧ f 149 = -f 10 ∧ f 150 = sel (f 27 < f 149) (f 27) (f 148) ∧ f 151 = sel (f 27 < f 10) (f 27) (f 150) ∧ f 152 = sel (f 27 < f 151) (f 116) (f 27) ∧ f 153 = sel (f 27 < f 152) (f 22) (f 0) ∧ f 154 = f 0 - f 1 ∧ f 155 = f 16 * f 154 ∧ f 156 = f 19 * f 155 ∧ f 157 = f 14 * f 156 ∧ f 158 = f 1 + f 157 ∧ f 159 = sel (f 27 < f 152) (f 158) (f 1) ∧ f 160 = f 1 - f 2 ∧ f 161 = f 16 * f 160 ∧ f 162 = f 19 * f 161 ∧ f 163 = f 14 * f 162 ∧ f 164 = f 2 + f 163 ∧ f 165 = sel (f 27 < f 152) (f 164) (f 2) ∧ True := (k5 E).1
theorem r141 (E : Eqs s u f) : f 141 = f 139 + f 140 := (S5 E).1
theorem r142 (E : Eqs s u f) : f 142 = |f 14| := (S5 E).2.1
theorem r143 (E : Eqs s u f) : f 143 = f 141 + f 142 := (S5 E).2.2.1
theorem r144 (E : Eqs s u f) : f 144 = |f 15| := (S5 E).2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 143 + f 144 := (S5 E).2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 146 - f 145 := (S5 E).2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 27 < f 147) (f 23) (f 27) := (S5 E).2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = -f 10 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 27 < f 149) (f 27) (f 148) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = sel (f 27 < f 10) (f 27) (f 150) := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 27 < f 151) (f 116) (f 27) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 27 < f 152) (f 22) (f 0) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 0 - f 1 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 16 * f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 19 * f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 14 * f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = f 1 + f 157 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = sel (f 27 < f 152) (f 158) (f 1) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 1 - f 2 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 16 * f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 19 * f 161 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 14 * f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = f 2 + f 163 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = sel (f 27 < f 152) (f 164) (f 2) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 166 = f 2 - f 3 ∧ f 167 = f 16 * f 166 ∧ f 168 = f 19 * f 167 ∧ f 169 = f 14 * f 168 ∧ f 170 = f 3 + f 169 ∧ f 171 = sel (f 27 < f 152) (f 170) (f 3) ∧ f 172 = f 3 - f 4 ∧ f 173 = f 16 * f 172 ∧ f 174 = f 19 * f 173 ∧ f 175 = f 14 * f 174 ∧ f 176 = f 4 + f 175 ∧ f 177 = sel (f 27 < f 152) (f 176) (f 4) ∧ f 178 = f 4 - f 5 ∧ f 179 = f 16 * f 178 ∧ f 180 = f 19 * f 179 ∧ f 181 = f 14 * f 180 ∧ f 182 = f 5 + f 181 ∧ f 183 = sel (f 27 < f 152) (f 182) (f 5) ∧ f 184 = f 5 - f 6 ∧ f 185 = f 16 * f 184 ∧ f 186 = f 19 * f 185 ∧ f 187 = f 14 * f 186 ∧ f 188 = f 6 + f 187 ∧ f 189 = sel (f 27 < f 152) (f 188) (f 6) ∧ f 190 = f 6 - f 7 ∧ True := (k6 E).1
theorem r166 (E : Eqs s u f) : f 166 = f 2 - f 3 := (S6 E).1
theorem r167 (E : Eqs s u f) : f 167 = f 16 * f 166 := (S6 E).2.1
theorem r168 (E : Eqs s u f) : f 168 = f 19 * f 167 := (S6 E).2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 14 * f 168 := (S6 E).2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = f 3 + f 169 := (S6 E).2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = sel (f 27 < f 152) (f 170) (f 3) := (S6 E).2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 3 - f 4 := (S6 E).2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 16 * f 172 := (S6 E).2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = f 19 * f 173 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 14 * f 174 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = f 4 + f 175 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = sel (f 27 < f 152) (f 176) (f 4) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 4 - f 5 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 16 * f 178 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 19 * f 179 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 14 * f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 5 + f 181 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 27 < f 152) (f 182) (f 5) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = f 5 - f 6 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 16 * f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = f 19 * f 185 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 14 * f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 6 + f 187 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 27 < f 152) (f 188) (f 6) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = f 6 - f 7 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 191 = f 16 * f 190 ∧ f 192 = f 19 * f 191 ∧ f 193 = f 14 * f 192 ∧ f 194 = f 7 + f 193 ∧ f 195 = sel (f 27 < f 152) (f 194) (f 7) ∧ f 196 = f 12 * f 194 ∧ f 197 = |f 196| ∧ f 198 = f 13 - f 197 ∧ f 199 = sel (f 27 < f 198) (f 8) (f 23) ∧ f 200 = sel (f 27 < f 152) (f 199) (f 8) ∧ f 201 = sel (f 27 < f 152) (f 196) (f 9) ∧ f 202 = sel (f 27 < f 152) (f 27) (f 23) ∧ f 203 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 204 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 205 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) ∧ True := a7 E
theorem r191 (E : Eqs s u f) : f 191 = f 16 * f 190 := (S7 E).1
theorem r192 (E : Eqs s u f) : f 192 = f 19 * f 191 := (S7 E).2.1
theorem r193 (E : Eqs s u f) : f 193 = f 14 * f 192 := (S7 E).2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 7 + f 193 := (S7 E).2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 27 < f 152) (f 194) (f 7) := (S7 E).2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 12 * f 194 := (S7 E).2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = |f 196| := (S7 E).2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = f 13 - f 197 := (S7 E).2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 27 < f 198) (f 8) (f 23) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 27 < f 152) (f 199) (f 8) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = sel (f 27 < f 152) (f 196) (f 9) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 27 < f 152) (f 27) (f 23) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (s 7) := E.state 7 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (s 8) := E.state 8 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (s 9) := E.state 9 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (s 10) := E.state 10 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 0) := E.input 0 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 1) := E.input 1 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 2) := E.input 2 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 3) := E.input 3 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 4) := E.input 4 (by decide)
theorem n16 (E : Eqs s u f) : f 16 = (8:ℝ) := lit_of (r16 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (1:ℝ) := lit_of (r23 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (100:ℝ) := lit_of (r24 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (-100:ℝ) := lit_of (r25 E) (by norm_num)
theorem n27 (E : Eqs s u f) : f 27 = (0:ℝ) := lit_of (r27 E) (by norm_num)
theorem n80 (E : Eqs s u f) : f 80 = (1/100000:ℝ) := lit_of (r80 E) (by norm_num)
theorem n84 (E : Eqs s u f) : f 84 = (10:ℝ) := lit_of (r84 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (1/100:ℝ) := lit_of (r94 E) (by norm_num)
theorem n101 (E : Eqs s u f) : f 101 = (1/10000000:ℝ) := lit_of (r101 E) (by norm_num)
theorem n146 (E : Eqs s u f) : f 146 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r146 E) (by norm_num)
theorem n203 (E : Eqs s u f) : f 203 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r203 E) (by norm_num)
theorem n204 (E : Eqs s u f) : f 204 = (5764607523034235/576460752303423488:ℝ) := lit_of (r204 E) (by norm_num)
theorem n205 (E : Eqs s u f) : f 205 = (944473296573929/9444732965739290427392:ℝ) := lit_of (r205 E) (by norm_num)
def P28 (f : ℕ → ℝ) : Prop := (f 27 < f 26)
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_if (r28 E) (n23 E) (n27 E) Iff.rfl
def P29 (f : ℕ → ℝ) : Prop := ¬P28 f
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_not (r29 E) (n23 E) (b28 E)
def P31 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 30) ∧ P29 f
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_and_not (r31 E) Iff.rfl (n27 E) (b29 E)
def P33 (f : ℕ → ℝ) : Prop := (f 27 < f 32)
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_if (r33 E) (n23 E) (n27 E) Iff.rfl
def P34 (f : ℕ → ℝ) : Prop := ¬P33 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_not (r34 E) (n23 E) (b33 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 35) ∧ P34 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n27 E) (b34 E)
def P37 (f : ℕ → ℝ) : Prop := P31 f ∧ P36 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_and (r37 E) ((gt_zero (n27 E) rfl).trans (says_pos (b31 E))) (b36 E) (n27 E)
def P39 (f : ℕ → ℝ) : Prop := (f 27 < f 38)
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_if (r39 E) (n23 E) (n27 E) Iff.rfl
def P40 (f : ℕ → ℝ) : Prop := ¬P39 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_not (r40 E) (n23 E) (b39 E)
def P42 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 41) ∧ P40 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n27 E) (b40 E)
def P43 (f : ℕ → ℝ) : Prop := P37 f ∧ P42 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and (r43 E) ((gt_zero (n27 E) rfl).trans (says_pos (b37 E))) (b42 E) (n27 E)
def P45 (f : ℕ → ℝ) : Prop := (f 27 < f 44)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n23 E) (n27 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n23 E) (b45 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n27 E) (b46 E)
def P49 (f : ℕ → ℝ) : Prop := P43 f ∧ P48 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and (r49 E) ((gt_zero (n27 E) rfl).trans (says_pos (b43 E))) (b48 E) (n27 E)
def P51 (f : ℕ → ℝ) : Prop := (f 27 < f 50)
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_if (r51 E) (n23 E) (n27 E) Iff.rfl
def P52 (f : ℕ → ℝ) : Prop := ¬P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_not (r52 E) (n23 E) (b51 E)
def P54 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 53) ∧ P52 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_and_not (r54 E) Iff.rfl (n27 E) (b52 E)
def P55 (f : ℕ → ℝ) : Prop := P49 f ∧ P54 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and (r55 E) ((gt_zero (n27 E) rfl).trans (says_pos (b49 E))) (b54 E) (n27 E)
def P57 (f : ℕ → ℝ) : Prop := (f 27 < f 56)
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_if (r57 E) (n23 E) (n27 E) Iff.rfl
def P58 (f : ℕ → ℝ) : Prop := ¬P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_not (r58 E) (n23 E) (b57 E)
def P60 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 59) ∧ P58 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_and_not (r60 E) Iff.rfl (n27 E) (b58 E)
def P61 (f : ℕ → ℝ) : Prop := P55 f ∧ P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and (r61 E) ((gt_zero (n27 E) rfl).trans (says_pos (b55 E))) (b60 E) (n27 E)
def P63 (f : ℕ → ℝ) : Prop := (f 27 < f 62)
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_if (r63 E) (n23 E) (n27 E) Iff.rfl
def P64 (f : ℕ → ℝ) : Prop := ¬P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_not (r64 E) (n23 E) (b63 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 65) ∧ P64 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n27 E) (b64 E)
def P67 (f : ℕ → ℝ) : Prop := P61 f ∧ P66 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and (r67 E) ((gt_zero (n27 E) rfl).trans (says_pos (b61 E))) (b66 E) (n27 E)
def P69 (f : ℕ → ℝ) : Prop := (f 27 < f 68)
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_if (r69 E) (n23 E) (n27 E) Iff.rfl
def P70 (f : ℕ → ℝ) : Prop := ¬P69 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_not (r70 E) (n23 E) (b69 E)
def P72 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 71) ∧ P70 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and_not (r72 E) Iff.rfl (n27 E) (b70 E)
def P73 (f : ℕ → ℝ) : Prop := P67 f ∧ P72 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and (r73 E) ((gt_zero (n27 E) rfl).trans (says_pos (b67 E))) (b72 E) (n27 E)
def P75 (f : ℕ → ℝ) : Prop := (f 27 < f 74)
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_if (r75 E) (n23 E) (n27 E) Iff.rfl
def P76 (f : ℕ → ℝ) : Prop := ¬P75 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_not (r76 E) (n23 E) (b75 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 77) ∧ P76 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n27 E) (b76 E)
def P79 (f : ℕ → ℝ) : Prop := P73 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n27 E) rfl).trans (says_pos (b73 E))) (b78 E) (n27 E)
def P82 (f : ℕ → ℝ) : Prop := (f 27 < f 81)
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_if (r82 E) (n23 E) (n27 E) Iff.rfl
def P83 (f : ℕ → ℝ) : Prop := ¬P82 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_not (r83 E) (n23 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 85) ∧ P83 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and_not (r86 E) Iff.rfl (n27 E) (b83 E)
def P87 (f : ℕ → ℝ) : Prop := P79 f ∧ P86 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and (r87 E) ((gt_zero (n27 E) rfl).trans (says_pos (b79 E))) (b86 E) (n27 E)
def P89 (f : ℕ → ℝ) : Prop := (f 27 < f 88)
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_if (r89 E) (n23 E) (n27 E) Iff.rfl
def P90 (f : ℕ → ℝ) : Prop := ¬P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_not (r90 E) (n23 E) (b89 E)
def P92 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 91) ∧ P90 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and_not (r92 E) Iff.rfl (n27 E) (b90 E)
def P93 (f : ℕ → ℝ) : Prop := P87 f ∧ P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and (r93 E) ((gt_zero (n27 E) rfl).trans (says_pos (b87 E))) (b92 E) (n27 E)
def P96 (f : ℕ → ℝ) : Prop := (f 27 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n23 E) (n27 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n23 E) (b96 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 98) ∧ P97 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n27 E) (b97 E)
def P100 (f : ℕ → ℝ) : Prop := P93 f ∧ P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and (r100 E) ((gt_zero (n27 E) rfl).trans (says_pos (b93 E))) (b99 E) (n27 E)
def P103 (f : ℕ → ℝ) : Prop := (f 27 < f 102)
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_if (r103 E) (n23 E) (n27 E) Iff.rfl
def P104 (f : ℕ → ℝ) : Prop := ¬P103 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_not (r104 E) (n23 E) (b103 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 105) ∧ P104 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n27 E) (b104 E)
def P107 (f : ℕ → ℝ) : Prop := P100 f ∧ P106 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and (r107 E) ((gt_zero (n27 E) rfl).trans (says_pos (b100 E))) (b106 E) (n27 E)
def P109 (f : ℕ → ℝ) : Prop := (f 27 < f 108)
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_if (r109 E) (n23 E) (n27 E) Iff.rfl
def P110 (f : ℕ → ℝ) : Prop := ¬P109 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_not (r110 E) (n23 E) (b109 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 111) ∧ P110 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n27 E) (b110 E)
def P113 (f : ℕ → ℝ) : Prop := P107 f ∧ P112 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and (r113 E) ((gt_zero (n27 E) rfl).trans (says_pos (b107 E))) (b112 E) (n27 E)
def P116 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 115) ∧ P113 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and_not (r116 E) Iff.rfl (n27 E) (b113 E)
def P148 (f : ℕ → ℝ) : Prop := (f 27 < f 147)
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_if (r148 E) (n23 E) (n27 E) Iff.rfl
def P150 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 149) ∧ P148 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and_not (r150 E) Iff.rfl (n27 E) (b148 E)
def P151 (f : ℕ → ℝ) : Prop := ¬(f 27 < f 10) ∧ P150 f
theorem b151 (E : Eqs s u f) : Says (f 151) (P151 f) := says_and_not (r151 E) Iff.rfl (n27 E) (b150 E)
def P152 (f : ℕ → ℝ) : Prop := P151 f ∧ P116 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_and (r152 E) ((gt_zero (n27 E) rfl).trans (says_pos (b151 E))) (b116 E) (n27 E)
def P202 (f : ℕ → ℝ) : Prop := ¬P152 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_unless (r202 E) (n27 E) (n23 E) ((gt_zero (n27 E) rfl).trans (says_pos (b152 E)))
theorem g0 (E : Eqs s u f) : ¬(f 27 < f 26) ↔ ((-100:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r26 E) (n25 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 27 < f 30) ↔ ((s 0) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r30 E) (l0 E) (n24 E))))
theorem g2 (E : Eqs s u f) : ¬(f 27 < f 32) ↔ ((-100:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r32 E) (n25 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 27 < f 35) ↔ ((s 1) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r35 E) (l1 E) (n24 E))))
theorem g4 (E : Eqs s u f) : ¬(f 27 < f 38) ↔ ((-100:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r38 E) (n25 E) (l2 E))))
theorem g5 (E : Eqs s u f) : ¬(f 27 < f 41) ↔ ((s 2) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r41 E) (l2 E) (n24 E))))
theorem g6 (E : Eqs s u f) : ¬(f 27 < f 44) ↔ ((-100:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r44 E) (n25 E) (l3 E))))
theorem g7 (E : Eqs s u f) : ¬(f 27 < f 47) ↔ ((s 3) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r47 E) (l3 E) (n24 E))))
theorem g8 (E : Eqs s u f) : ¬(f 27 < f 50) ↔ ((-100:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r50 E) (n25 E) (l4 E))))
theorem g9 (E : Eqs s u f) : ¬(f 27 < f 53) ↔ ((s 4) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r53 E) (l4 E) (n24 E))))
theorem g10 (E : Eqs s u f) : ¬(f 27 < f 56) ↔ ((-100:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r56 E) (n25 E) (l5 E))))
theorem g11 (E : Eqs s u f) : ¬(f 27 < f 59) ↔ ((s 5) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r59 E) (l5 E) (n24 E))))
theorem g12 (E : Eqs s u f) : ¬(f 27 < f 62) ↔ ((-100:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r62 E) (n25 E) (l6 E))))
theorem g13 (E : Eqs s u f) : ¬(f 27 < f 65) ↔ ((s 6) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r65 E) (l6 E) (n24 E))))
theorem g14 (E : Eqs s u f) : ¬(f 27 < f 68) ↔ ((-100:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r68 E) (n25 E) (l7 E))))
theorem g15 (E : Eqs s u f) : ¬(f 27 < f 71) ↔ ((s 7) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r71 E) (l7 E) (n24 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g16 (E : Eqs s u f) : ¬(f 27 < f 74) ↔ ((0:ℝ) ≤ (s 8)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((neg_of (r74 E) (l8 E)).trans (e0 (s 8)))))
theorem g17 (E : Eqs s u f) : ¬(f 27 < f 77) ↔ ((s 8) ≤ (1:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r77 E) (l8 E) (n23 E))))
theorem g18 (E : Eqs s u f) : ¬(f 27 < f 81) ↔ ((1/100000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r81 E) (n80 E) (l11 E))))
theorem g19 (E : Eqs s u f) : ¬(f 27 < f 85) ↔ ((u 0) ≤ (10:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r85 E) (l11 E) (n84 E))))
theorem g20 (E : Eqs s u f) : ¬(f 27 < f 88) ↔ ((-100:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r88 E) (n25 E) (l12 E))))
theorem g21 (E : Eqs s u f) : ¬(f 27 < f 91) ↔ ((u 1) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r91 E) (l12 E) (n24 E))))
theorem g22 (E : Eqs s u f) : ¬(f 27 < f 95) ↔ ((1/100:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r95 E) (n94 E) (l13 E))))
theorem g23 (E : Eqs s u f) : ¬(f 27 < f 98) ↔ ((u 2) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r98 E) (l13 E) (n24 E))))
theorem g24 (E : Eqs s u f) : ¬(f 27 < f 102) ↔ ((1/10000000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r102 E) (n101 E) (l14 E))))
theorem g25 (E : Eqs s u f) : ¬(f 27 < f 105) ↔ ((u 3) ≤ (1:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r105 E) (l14 E) (n23 E))))
theorem g26 (E : Eqs s u f) : ¬(f 27 < f 108) ↔ ((-100:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r108 E) (n25 E) (l15 E))))
theorem g27 (E : Eqs s u f) : ¬(f 27 < f 111) ↔ ((u 4) ≤ (100:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r111 E) (l15 E) (n24 E))))
theorem g28 (E : Eqs s u f) : ¬(f 27 < f 149) ↔ ((0:ℝ) ≤ (s 10)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((neg_of (r149 E) (l10 E)).trans (e0 (s 10)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g29 (E : Eqs s u f) : ¬(f 27 < f 10) ↔ ((s 10) ≤ (0:ℝ)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((l10 E).trans (e1 (s 10)))))
theorem e2 (x0 x1 : ℝ) : ((x0 * (8:ℝ)) - x1) = (((8:ℝ) * x0) - x1) := by field_identity
theorem g30 (E : Eqs s u f) : ¬(f 27 < f 115) ↔ (((8:ℝ) * (u 3)) ≤ (u 0)) := ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff ((sub_of (r115 E) (mul_of (r114 E) (l14 E) (n16 E)) (l11 E)).trans (e2 (u 3) (u 0)))))
theorem m117 (E : Eqs s u f) (h : Valid s u) : f 117 ≤ (100:ℝ) := abs_le_of (r117 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m118 (E : Eqs s u f) (h : Valid s u) : f 118 ≤ (100:ℝ) := abs_le_of (r118 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (200:ℝ) := add_bound (r119 E) (m117 E h) (m118 E h) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (100:ℝ) := abs_le_of (r120 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m121 (E : Eqs s u f) (h : Valid s u) : f 121 ≤ (300:ℝ) := add_bound (r121 E) (m119 E h) (m120 E h) (by norm_num)
theorem m122 (E : Eqs s u f) (h : Valid s u) : f 122 ≤ (100:ℝ) := abs_le_of (r122 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m123 (E : Eqs s u f) (h : Valid s u) : f 123 ≤ (400:ℝ) := add_bound (r123 E) (m121 E h) (m122 E h) (by norm_num)
theorem m124 (E : Eqs s u f) (h : Valid s u) : f 124 ≤ (100:ℝ) := abs_le_of (r124 E) (l4 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m125 (E : Eqs s u f) (h : Valid s u) : f 125 ≤ (500:ℝ) := add_bound (r125 E) (m123 E h) (m124 E h) (by norm_num)
theorem m126 (E : Eqs s u f) (h : Valid s u) : f 126 ≤ (100:ℝ) := abs_le_of (r126 E) (l5 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m127 (E : Eqs s u f) (h : Valid s u) : f 127 ≤ (600:ℝ) := add_bound (r127 E) (m125 E h) (m126 E h) (by norm_num)
theorem m128 (E : Eqs s u f) (h : Valid s u) : f 128 ≤ (100:ℝ) := abs_le_of (r128 E) (l6 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m129 (E : Eqs s u f) (h : Valid s u) : f 129 ≤ (700:ℝ) := add_bound (r129 E) (m127 E h) (m128 E h) (by norm_num)
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (100:ℝ) := abs_le_of (r130 E) (l7 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m131 (E : Eqs s u f) (h : Valid s u) : f 131 ≤ (800:ℝ) := add_bound (r131 E) (m129 E h) (m130 E h) (by norm_num)
theorem m132 (E : Eqs s u f) (h : Valid s u) : f 132 ≤ (1:ℝ) := abs_le_of (r132 E) (l8 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m133 (E : Eqs s u f) (h : Valid s u) : f 133 ≤ (801:ℝ) := add_bound (r133 E) (m131 E h) (m132 E h) (by norm_num)
theorem m134 (E : Eqs s u f) (h : Valid s u) : f 134 ≤ (0:ℝ) := abs_le_of (r134 E) (l10 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m135 (E : Eqs s u f) (h : Valid s u) : f 135 ≤ (801:ℝ) := add_bound (r135 E) (m133 E h) (m134 E h) (by norm_num)
theorem m136 (E : Eqs s u f) (h : Valid s u) : f 136 ≤ (10:ℝ) := abs_le_of (r136 E) (l11 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m137 (E : Eqs s u f) (h : Valid s u) : f 137 ≤ (811:ℝ) := add_bound (r137 E) (m135 E h) (m136 E h) (by norm_num)
theorem m138 (E : Eqs s u f) (h : Valid s u) : f 138 ≤ (100:ℝ) := abs_le_of (r138 E) (l12 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m139 (E : Eqs s u f) (h : Valid s u) : f 139 ≤ (911:ℝ) := add_bound (r139 E) (m137 E h) (m138 E h) (by norm_num)
theorem m140 (E : Eqs s u f) (h : Valid s u) : f 140 ≤ (100:ℝ) := abs_le_of (r140 E) (l13 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m141 (E : Eqs s u f) (h : Valid s u) : f 141 ≤ (1011:ℝ) := add_bound (r141 E) (m139 E h) (m140 E h) (by norm_num)
theorem m142 (E : Eqs s u f) (h : Valid s u) : f 142 ≤ (1:ℝ) := abs_le_of (r142 E) (l14 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m143 (E : Eqs s u f) (h : Valid s u) : f 143 ≤ (1012:ℝ) := add_bound (r143 E) (m141 E h) (m142 E h) (by norm_num)
theorem m144 (E : Eqs s u f) (h : Valid s u) : f 144 ≤ (100:ℝ) := abs_le_of (r144 E) (l15 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m145 (E : Eqs s u f) (h : Valid s u) : f 145 ≤ (1112:ℝ) := add_bound (r145 E) (m143 E h) (m144 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P152 f) : Valid s u := by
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
  have q54 := q15.1
  have q55 := q15.2
  have q56 := q13.1
  have q57 := q13.2
  have q58 := q11.1
  have q59 := q11.2
  have q60 := q9.1
  have q61 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q35) (And.intro ((g1 E).1 q34) (And.intro ((g2 E).1 q37) (And.intro ((g3 E).1 q36) (And.intro ((g4 E).1 q39) (And.intro ((g5 E).1 q38) (And.intro ((g6 E).1 q41) ((g7 E).1 q40)))))))) (And.intro (And.intro ((g8 E).1 q43) (And.intro ((g9 E).1 q42) (And.intro ((g10 E).1 q45) (And.intro ((g11 E).1 q44) (And.intro ((g12 E).1 q47) (And.intro ((g13 E).1 q46) (And.intro ((g14 E).1 q49) ((g15 E).1 q48)))))))) (And.intro (And.intro ((g16 E).1 q51) (And.intro ((g17 E).1 q50) (And.intro ((g18 E).1 q53) (And.intro ((g19 E).1 q52) (And.intro ((g20 E).1 q55) (And.intro ((g21 E).1 q54) (And.intro ((g22 E).1 q57) ((g23 E).1 q56)))))))) (And.intro ((g24 E).1 q59) (And.intro ((g25 E).1 q58) (And.intro ((g26 E).1 q61) ((g27 E).1 q60))))))) (And.intro ((g28 E).1 q4) (And.intro ((g29 E).1 q2) ((g30 E).1 q6))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P152 f := by
  have v31 : P31 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v36 : P36 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v37 : P37 f := And.intro v31 v36
  have v42 : P42 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v43 : P43 f := And.intro v37 v42
  have v48 : P48 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v49 : P49 f := And.intro v43 v48
  have v54 : P54 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v55 : P55 f := And.intro v49 v54
  have v60 : P60 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v61 : P61 f := And.intro v55 v60
  have v66 : P66 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v67 : P67 f := And.intro v61 v66
  have v72 : P72 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v73 : P73 f := And.intro v67 v72
  have v78 : P78 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v79 : P79 f := And.intro v73 v78
  have v86 : P86 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v87 : P87 f := And.intro v79 v86
  have v92 : P92 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v93 : P93 f := And.intro v87 v92
  have v99 : P99 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v100 : P100 f := And.intro v93 v99
  have v106 : P106 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) ((g24 E).2 h.1.2.2.2.1)
  have v107 : P107 f := And.intro v100 v106
  have v112 : P112 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2) ((g26 E).2 h.1.2.2.2.2.2.1)
  have v113 : P113 f := And.intro v107 v112
  have v116 : P116 f := And.intro ((g30 E).2 h.2.2.2) v113
  have v150 : P150 f := And.intro ((g28 E).2 h.2.1) ((gt_zero (n27 E) rfl).2 (fits (r147 E) (n146 E) (m145 E h) (by norm_num)))
  have v151 : P151 f := And.intro ((g29 E).2 h.2.2.1) v150
  have v152 : P152 f := And.intro v151 v116
  exact v152
theorem valid (E : Eqs s u f) : f 27 < f 152 ↔ Valid s u :=
  ((gt_zero (n27 E) rfl).trans (says_pos (b152 E))).trans ⟨back E, forth E⟩
noncomputable def p19 (s u : ℕ → ℝ) : ℝ := ((u 0)⁻¹)
theorem t19 (E : Eqs s u f) : f 19 = (p19 s u) := (rcp_of (r19 E) (l11 E))
theorem e3 (x0 x1 x2 : ℝ) : (((8:ℝ) * (x0 - x1)) * (x2⁻¹)) = (((8:ℝ) * (x0 - x1)) / x2) := by field_identity
theorem t20 (E : Eqs s u f) : f 20 = (c0 s u) := ((mul_of (r20 E) (mul_of (r18 E) (n16 E) (sub_of (r17 E) (l15 E) (l0 E))) (t19 E)).trans (e3 (u 4) (s 0) (u 0)))
theorem t22 (E : Eqs s u f) : f 22 = (c8 s u) := (add_of (r22 E) (l0 E) (mul_of (r21 E) (l14 E) (t20 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 153 = (c8 s u) := (pick_yes (r153 E) (valid E) h).trans (t22 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 153 = (s 0) := (pick_no (r153 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 10 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 x2 : ℝ) : ((x0⁻¹) * ((8:ℝ) * (x1 - x2))) = (((8:ℝ) * (x1 - x2)) / x0) := by field_identity
theorem t156 (E : Eqs s u f) : f 156 = (c1 s u) := ((mul_of (r156 E) (t19 E) (mul_of (r155 E) (n16 E) (sub_of (r154 E) (l0 E) (l1 E)))).trans (e4 (u 0) (s 0) (s 1)))
theorem t158 (E : Eqs s u f) : f 158 = (c9 s u) := (add_of (r158 E) (l1 E) (mul_of (r157 E) (l14 E) (t156 E)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 159 = (c9 s u) := (pick_yes (r159 E) (valid E) h).trans (t158 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 159 = (s 1) := (pick_no (r159 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 10 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t162 (E : Eqs s u f) : f 162 = (c2 s u) := ((mul_of (r162 E) (t19 E) (mul_of (r161 E) (n16 E) (sub_of (r160 E) (l1 E) (l2 E)))).trans (e4 (u 0) (s 1) (s 2)))
theorem t164 (E : Eqs s u f) : f 164 = (c10 s u) := (add_of (r164 E) (l2 E) (mul_of (r163 E) (l14 E) (t162 E)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 165 = (c10 s u) := (pick_yes (r165 E) (valid E) h).trans (t164 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 165 = (s 2) := (pick_no (r165 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 10 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t168 (E : Eqs s u f) : f 168 = (c3 s u) := ((mul_of (r168 E) (t19 E) (mul_of (r167 E) (n16 E) (sub_of (r166 E) (l2 E) (l3 E)))).trans (e4 (u 0) (s 2) (s 3)))
theorem t170 (E : Eqs s u f) : f 170 = (c11 s u) := (add_of (r170 E) (l3 E) (mul_of (r169 E) (l14 E) (t168 E)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 171 = (c11 s u) := (pick_yes (r171 E) (valid E) h).trans (t170 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 171 = (s 3) := (pick_no (r171 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 10 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t174 (E : Eqs s u f) : f 174 = (c4 s u) := ((mul_of (r174 E) (t19 E) (mul_of (r173 E) (n16 E) (sub_of (r172 E) (l3 E) (l4 E)))).trans (e4 (u 0) (s 3) (s 4)))
theorem t176 (E : Eqs s u f) : f 176 = (c12 s u) := (add_of (r176 E) (l4 E) (mul_of (r175 E) (l14 E) (t174 E)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 177 = (c12 s u) := (pick_yes (r177 E) (valid E) h).trans (t176 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 177 = (s 4) := (pick_no (r177 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 10 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t180 (E : Eqs s u f) : f 180 = (c5 s u) := ((mul_of (r180 E) (t19 E) (mul_of (r179 E) (n16 E) (sub_of (r178 E) (l4 E) (l5 E)))).trans (e4 (u 0) (s 4) (s 5)))
theorem t182 (E : Eqs s u f) : f 182 = (c13 s u) := (add_of (r182 E) (l5 E) (mul_of (r181 E) (l14 E) (t180 E)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 183 = (c13 s u) := (pick_yes (r183 E) (valid E) h).trans (t182 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 183 = (s 5) := (pick_no (r183 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 10 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t186 (E : Eqs s u f) : f 186 = (c6 s u) := ((mul_of (r186 E) (t19 E) (mul_of (r185 E) (n16 E) (sub_of (r184 E) (l5 E) (l6 E)))).trans (e4 (u 0) (s 5) (s 6)))
theorem t188 (E : Eqs s u f) : f 188 = (c14 s u) := (add_of (r188 E) (l6 E) (mul_of (r187 E) (l14 E) (t186 E)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 189 = (c14 s u) := (pick_yes (r189 E) (valid E) h).trans (t188 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 189 = (s 6) := (pick_no (r189 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 10 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t192 (E : Eqs s u f) : f 192 = (c7 s u) := ((mul_of (r192 E) (t19 E) (mul_of (r191 E) (n16 E) (sub_of (r190 E) (l6 E) (l7 E)))).trans (e4 (u 0) (s 6) (s 7)))
theorem t194 (E : Eqs s u f) : f 194 = (c15 s u) := (add_of (r194 E) (l7 E) (mul_of (r193 E) (l14 E) (t192 E)))
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 195 = (c15 s u) := (pick_yes (r195 E) (valid E) h).trans (t194 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 195 = (s 7) := (pick_no (r195 E) (valid E) h).trans (l7 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 10 then 1 else s 7 := (w7 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t196 (E : Eqs s u f) : f 196 = (c16 s u) := (mul_of (r196 E) (l12 E) (t194 E))
theorem t197 (E : Eqs s u f) : f 197 = (abs (c16 s u)) := (abs_of (r197 E) (t196 E))
theorem t199 (E : Eqs s u f) : f 199 = (c17 s u) := (unless_of (r199 E) ((not_congr (gt_zero (n27 E) rfl)).trans (le_iff (sub_of (r198 E) (l13 E) (t197 E)))) (l8 E) (n23 E))
theorem y8 (E : Eqs s u f) (h : Valid s u) : f 200 = (c17 s u) := (pick_yes (r200 E) (valid E) h).trans (t199 E)
theorem w8 (E : Eqs s u f) (h : ¬Valid s u) : f 200 = (s 8) := (pick_no (r200 E) (valid E) h).trans (l8 E)
theorem Y8 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 8 = next s u 8 := y8 (eqs s u) h
theorem W8 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 8 = if 8 = 10 then 1 else s 8 := (w8 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y9 (E : Eqs s u f) (h : Valid s u) : f 201 = (c16 s u) := (pick_yes (r201 E) (valid E) h).trans (t196 E)
theorem w9 (E : Eqs s u f) (h : ¬Valid s u) : f 201 = (s 9) := (pick_no (r201 E) (valid E) h).trans (l9 E)
theorem Y9 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 9 = next s u 9 := y9 (eqs s u) h
theorem W9 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 9 = if 9 = 10 then 1 else s 9 := (w9 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y10 (E : Eqs s u f) (h : Valid s u) : f 202 = (0:ℝ) := (pick_yes (r202 E) (valid E) h).trans (n27 E)
theorem w10 (E : Eqs s u f) (h : ¬Valid s u) : f 202 = (1:ℝ) := (pick_no (r202 E) (valid E) h).trans (n23 E)
theorem Y10 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 10 = next s u 10 := y10 (eqs s u) h
theorem W10 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 10 = if 10 = 10 then 1 else s 10 := (w10 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 96421065209242578619844900013644672509528607913175767954423808 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1555924138092026966558795325027141489587516439224805184438272 k = true → prog.defR s u k := closed_sound (C := 1555924138092026966558795325027141489587516439224805184438272) (K := []) (N := [11]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l11 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.1))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 22 := dV h 22 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 137) (c := .gt) (a := 152) (b := 27) (x := 22) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 158 := dV h 158 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 143) (c := .gt) (a := 152) (b := 27) (x := 158) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 164 := dV h 164 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 149) (c := .gt) (a := 152) (b := 27) (x := 164) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 170 := dV h 170 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 155) (c := .gt) (a := 152) (b := 27) (x := 170) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 176 := dV h 176 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 161) (c := .gt) (a := 152) (b := 27) (x := 176) (y := 4) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 182 := dV h 182 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 167) (c := .gt) (a := 152) (b := 27) (x := 182) (y := 5) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 188 := dV h 188 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 173) (c := .gt) (a := 152) (b := 27) (x := 188) (y := 6) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 194 := dV h 194 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 179) (c := .gt) (a := 152) (b := 27) (x := 194) (y := 7) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 7) (by decide)))
theorem V8 (h : Valid s u) : prog.defR s u 199 := dV h 199 (by decide +kernel) (by decide +kernel)
theorem D8 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 8 0) := defR_ite (k := 184) (c := .gt) (a := 152) (b := 27) (x := 199) (y := 8) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V8 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 8) (by decide)))
theorem V9 (h : Valid s u) : prog.defR s u 196 := dV h 196 (by decide +kernel) (by decide +kernel)
theorem D9 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 9 0) := defR_ite (k := 185) (c := .gt) (a := 152) (b := 27) (x := 196) (y := 9) wf (by decide +kernel) (by decide +kernel) (dU s u 152 (by decide +kernel) (by decide +kernel)) (dU s u 27 (by decide +kernel) (by decide +kernel)) (fun t => V9 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 9) (by decide)))
theorem D10 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 10 0) := (dU s u 202 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 11 5 10 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 11) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h)) (Y8 s u h)) (Y9 s u h)) (Y10 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 10 then 1 else s j) (n := 11) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h)) (W8 s u h)) (W9 s u h)) (W10 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 11) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u)) (D8 s u)) (D9 s u)) (D10 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 11 5 10 Valid next := judged

#print axioms verdict
