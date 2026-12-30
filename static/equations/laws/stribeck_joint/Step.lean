import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract stribeck_joint, SHA-256 6af52d6d119ed98eb35c7d4efc13793a9ad4b885b3133866cdbe7f0d9cbd8959. `s j` are the states, `u k` the inputs:
(s 0) q
(s 1) w
(s 2) Tf
(s 3) invalid
(u 0) J
(u 1) Tc
(u 2) Ts
(u 3) ws
(u 4) w0
(u 5) b
(u 6) dt
(u 7) tau
-/

/-- level -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) + (((u 2) - (u 1)) * ((((((((((1:ℝ) + (Real.tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2))))) / ((1:ℝ) - (Real.tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2)))))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2)))
/-- friction -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((c0 s u) * (Real.tanh ((s 1) / (u 4)))) + ((u 5) * (s 1)))
/-- next.w -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 1) + (((u 6) / (u 0)) * ((u 7) - (c1 s u))))
/-- next.q -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 6) * (c2 s u)))
/-- next.Tf -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (c1 s u)
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1000000:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1000000:ℝ)) ∧ ((-1000:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1000:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1000:ℝ)) ∧ ((0:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1000:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1000:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (100:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (10:ℝ)) ∧ ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/1000000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1/10:ℝ)) ∧ ((-10000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (10000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (0:ℝ)) ∧ ((u 1) ≤ (u 2)) ∧ (((u 6) * (((u 2) / (u 4)) + (u 5))) ≤ (u 0))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c3 s u), (c2 s u), (c4 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨4, 8, [
    .una .rcp 4,
    .bin .mul 10 12,
    .bin .sub 6 5,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3f70000000000000 (1) 256,
    .una .rcp 7,
    .bin .mul 1 17,
    .bin .mul 18 18,
    .una .neg 19,
    .bin .mul 16 20,
    .una .tanh 21,
    .bin .add 15 22,
    .bin .sub 15 22,
    .una .rcp 24,
    .bin .mul 23 25,
    .bin .mul 26 26,
    .bin .mul 27 27,
    .bin .mul 28 28,
    .bin .mul 29 29,
    .bin .mul 30 30,
    .bin .mul 31 31,
    .bin .mul 32 32,
    .bin .mul 14 33,
    .bin .add 5 34,
    .una .rcp 8,
    .bin .mul 1 36,
    .una .tanh 37,
    .bin .mul 35 38,
    .bin .mul 1 9,
    .bin .add 39 40,
    .bin .sub 11 41,
    .bin .mul 13 42,
    .bin .add 1 43,
    .bin .mul 10 44,
    .bin .add 0 45,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0xc12e848000000000 (-1000000) 1,
    .bin .sub 48 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 49 50 15 50,
    .bin .sub 15 51,
    .bin .sub 0 47,
    .ite .gt 53 50 50 52,
    .lit 0x408f400000000000 (1000) 1,
    .lit 0xc08f400000000000 (-1000) 1,
    .bin .sub 56 1,
    .ite .gt 57 50 50 54,
    .bin .sub 1 55,
    .ite .gt 59 50 50 58,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 61 4,
    .ite .gt 62 50 50 60,
    .bin .sub 4 55,
    .ite .gt 64 50 50 63,
    .una .neg 5,
    .ite .gt 66 50 50 65,
    .bin .sub 5 55,
    .ite .gt 68 50 50 67,
    .una .neg 6,
    .ite .gt 70 50 50 69,
    .bin .sub 6 55,
    .ite .gt 72 50 50 71,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 74 7,
    .ite .gt 75 50 50 73,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 7 77,
    .ite .gt 78 50 50 76,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 80 8,
    .ite .gt 81 50 50 79,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 83,
    .ite .gt 84 50 50 82,
    .una .neg 9,
    .ite .gt 86 50 50 85,
    .bin .sub 9 55,
    .ite .gt 88 50 50 87,
    .bin .sub 61 10,
    .ite .gt 90 50 50 89,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 10 92,
    .ite .gt 93 50 50 91,
    .lit 0x40c3880000000000 (10000) 1,
    .lit 0xc0c3880000000000 (-10000) 1,
    .bin .sub 96 11,
    .ite .gt 97 50 50 94,
    .bin .sub 11 95,
    .ite .gt 99 50 50 98,
    .bin .sub 5 6,
    .ite .gt 101 50 50 100,
    .bin .mul 6 36,
    .bin .add 9 103,
    .bin .mul 10 104,
    .bin .sub 105 4,
    .ite .gt 106 50 15 50,
    .bin .sub 15 107,
    .ite .gt 102 50 108 50,
    .una .abs 0,
    .una .abs 1,
    .bin .add 110 111,
    .una .abs 3,
    .bin .add 112 113,
    .una .abs 4,
    .bin .add 114 115,
    .una .abs 5,
    .bin .add 116 117,
    .una .abs 6,
    .bin .add 118 119,
    .una .abs 7,
    .bin .add 120 121,
    .una .abs 8,
    .bin .add 122 123,
    .una .abs 9,
    .bin .add 124 125,
    .una .abs 10,
    .bin .add 126 127,
    .una .abs 11,
    .bin .add 128 129,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 131 130,
    .ite .gt 132 50 15 50,
    .una .neg 3,
    .ite .gt 134 50 50 133,
    .ite .gt 3 50 50 135,
    .ite .gt 136 50 109 50,
    .ite .gt 137 50 46 0,
    .ite .gt 137 50 44 1,
    .ite .gt 137 50 41 2,
    .ite .gt 137 50 50 15,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968],
  [138, 139, 140, 141], [⟨.ge, 0, 48⟩, ⟨.le, 0, 47⟩, ⟨.ge, 1, 56⟩, ⟨.le, 1, 55⟩, ⟨.ge, 3, 50⟩, ⟨.le, 3, 50⟩, ⟨.ge, 4, 142⟩, ⟨.le, 4, 55⟩, ⟨.ge, 5, 50⟩, ⟨.le, 5, 55⟩, ⟨.ge, 6, 50⟩, ⟨.le, 6, 55⟩, ⟨.ge, 7, 143⟩, ⟨.le, 7, 77⟩, ⟨.ge, 8, 144⟩, ⟨.le, 8, 83⟩, ⟨.ge, 9, 50⟩, ⟨.le, 9, 55⟩, ⟨.ge, 10, 142⟩, ⟨.le, 10, 145⟩, ⟨.ge, 11, 96⟩, ⟨.le, 11, 95⟩]⟩

def B0 : List Node := [.una .rcp 4, .bin .mul 10 12, .bin .sub 6 5, .lit 0x3ff0000000000000 (1) 1, .lit 0x3f70000000000000 (1) 256, .una .rcp 7, .bin .mul 1 17, .bin .mul 18 18, .una .neg 19, .bin .mul 16 20, .una .tanh 21, .bin .add 15 22, .bin .sub 15 22, .una .rcp 24, .bin .mul 23 25, .bin .mul 26 26, .bin .mul 27 27, .bin .mul 28 28, .bin .mul 29 29, .bin .mul 30 30, .bin .mul 31 31, .bin .mul 32 32, .bin .mul 14 33, .bin .add 5 34, .una .rcp 8]
def B1 : List Node := [.bin .mul 1 36, .una .tanh 37, .bin .mul 35 38, .bin .mul 1 9, .bin .add 39 40, .bin .sub 11 41, .bin .mul 13 42, .bin .add 1 43, .bin .mul 10 44, .bin .add 0 45, .lit 0x412e848000000000 (1000000) 1, .lit 0xc12e848000000000 (-1000000) 1, .bin .sub 48 0, .lit 0x0000000000000000 (0) 1, .ite .gt 49 50 15 50, .bin .sub 15 51, .bin .sub 0 47, .ite .gt 53 50 50 52, .lit 0x408f400000000000 (1000) 1, .lit 0xc08f400000000000 (-1000) 1, .bin .sub 56 1, .ite .gt 57 50 50 54, .bin .sub 1 55, .ite .gt 59 50 50 58, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000]
def B2 : List Node := [.bin .sub 61 4, .ite .gt 62 50 50 60, .bin .sub 4 55, .ite .gt 64 50 50 63, .una .neg 5, .ite .gt 66 50 50 65, .bin .sub 5 55, .ite .gt 68 50 50 67, .una .neg 6, .ite .gt 70 50 50 69, .bin .sub 6 55, .ite .gt 72 50 50 71, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 74 7, .ite .gt 75 50 50 73, .lit 0x4059000000000000 (100) 1, .bin .sub 7 77, .ite .gt 78 50 50 76, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 80 8, .ite .gt 81 50 50 79, .lit 0x4024000000000000 (10) 1, .bin .sub 8 83, .ite .gt 84 50 50 82, .una .neg 9]
def B3 : List Node := [.ite .gt 86 50 50 85, .bin .sub 9 55, .ite .gt 88 50 50 87, .bin .sub 61 10, .ite .gt 90 50 50 89, .lit 0x3fb999999999999a (1) 10, .bin .sub 10 92, .ite .gt 93 50 50 91, .lit 0x40c3880000000000 (10000) 1, .lit 0xc0c3880000000000 (-10000) 1, .bin .sub 96 11, .ite .gt 97 50 50 94, .bin .sub 11 95, .ite .gt 99 50 50 98, .bin .sub 5 6, .ite .gt 101 50 50 100, .bin .mul 6 36, .bin .add 9 103, .bin .mul 10 104, .bin .sub 105 4, .ite .gt 106 50 15 50, .bin .sub 15 107, .ite .gt 102 50 108 50, .una .abs 0, .una .abs 1]
def B4 : List Node := [.bin .add 110 111, .una .abs 3, .bin .add 112 113, .una .abs 4, .bin .add 114 115, .una .abs 5, .bin .add 116 117, .una .abs 6, .bin .add 118 119, .una .abs 7, .bin .add 120 121, .una .abs 8, .bin .add 122 123, .una .abs 9, .bin .add 124 125, .una .abs 10, .bin .add 126 127, .una .abs 11, .bin .add 128 129, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 131 130, .ite .gt 132 50 15 50, .una .neg 3, .ite .gt 134 50 50 133, .ite .gt 3 50 50 135]
def B5 : List Node := [.ite .gt 136 50 109 50, .ite .gt 137 50 46 0, .ite .gt 137 50 44 1, .ite .gt 137 50 41 2, .ite .gt 137 50 50 15, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968]
def T5 : List Node := B5
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 4, f k = s k
  input : ∀ k < 8, f (4 + k) = u k
  rows : Rows f T0 12
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 12 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 12 ∧ Rows f T1 37 := rows_append B0 T1 12 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 37 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 37 ∧ Rows f T2 62 := rows_append B1 T2 37 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 62 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 62 ∧ Rows f T3 87 := rows_append B2 T3 62 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 87 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 87 ∧ Rows f T4 112 := rows_append B3 T4 87 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 112 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 112 ∧ Rows f T5 137 := rows_append B4 T5 112 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 137 := (k4 E).2
theorem S0 (E : Eqs s u f) : f 12 = (f 4)⁻¹ ∧ f 13 = f 10 * f 12 ∧ f 14 = f 6 - f 5 ∧ f 15 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 16 = (((1) : ℤ) : ℝ) / ((256 : ℕ) : ℝ) ∧ f 17 = (f 7)⁻¹ ∧ f 18 = f 1 * f 17 ∧ f 19 = f 18 * f 18 ∧ f 20 = -f 19 ∧ f 21 = f 16 * f 20 ∧ f 22 = Real.tanh (f 21) ∧ f 23 = f 15 + f 22 ∧ f 24 = f 15 - f 22 ∧ f 25 = (f 24)⁻¹ ∧ f 26 = f 23 * f 25 ∧ f 27 = f 26 * f 26 ∧ f 28 = f 27 * f 27 ∧ f 29 = f 28 * f 28 ∧ f 30 = f 29 * f 29 ∧ f 31 = f 30 * f 30 ∧ f 32 = f 31 * f 31 ∧ f 33 = f 32 * f 32 ∧ f 34 = f 14 * f 33 ∧ f 35 = f 5 + f 34 ∧ f 36 = (f 8)⁻¹ ∧ True := (k0 E).1
theorem r12 (E : Eqs s u f) : f 12 = (f 4)⁻¹ := (S0 E).1
theorem r13 (E : Eqs s u f) : f 13 = f 10 * f 12 := (S0 E).2.1
theorem r14 (E : Eqs s u f) : f 14 = f 6 - f 5 := (S0 E).2.2.1
theorem r15 (E : Eqs s u f) : f 15 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((1) : ℤ) : ℝ) / ((256 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (f 7)⁻¹ := (S0 E).2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 1 * f 17 := (S0 E).2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 18 * f 18 := (S0 E).2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = -f 19 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 16 * f 20 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = Real.tanh (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 15 + f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 15 - f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (f 24)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 23 * f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 27 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 28 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 29 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 30 * f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 31 * f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 32 * f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 14 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 5 + f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (f 8)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 37 = f 1 * f 36 ∧ f 38 = Real.tanh (f 37) ∧ f 39 = f 35 * f 38 ∧ f 40 = f 1 * f 9 ∧ f 41 = f 39 + f 40 ∧ f 42 = f 11 - f 41 ∧ f 43 = f 13 * f 42 ∧ f 44 = f 1 + f 43 ∧ f 45 = f 10 * f 44 ∧ f 46 = f 0 + f 45 ∧ f 47 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 48 = (((-1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 49 = f 48 - f 0 ∧ f 50 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = sel (f 50 < f 49) (f 15) (f 50) ∧ f 52 = f 15 - f 51 ∧ f 53 = f 0 - f 47 ∧ f 54 = sel (f 50 < f 53) (f 50) (f 52) ∧ f 55 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 56 = (((-1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 57 = f 56 - f 1 ∧ f 58 = sel (f 50 < f 57) (f 50) (f 54) ∧ f 59 = f 1 - f 55 ∧ f 60 = sel (f 50 < f 59) (f 50) (f 58) ∧ f 61 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ True := (k1 E).1
theorem r37 (E : Eqs s u f) : f 37 = f 1 * f 36 := (S1 E).1
theorem r38 (E : Eqs s u f) : f 38 = Real.tanh (f 37) := (S1 E).2.1
theorem r39 (E : Eqs s u f) : f 39 = f 35 * f 38 := (S1 E).2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 1 * f 9 := (S1 E).2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 39 + f 40 := (S1 E).2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 11 - f 41 := (S1 E).2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 13 * f 42 := (S1 E).2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 1 + f 43 := (S1 E).2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 10 * f 44 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 0 + f 45 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = (((-1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 48 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 50 < f 49) (f 15) (f 50) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 15 - f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 0 - f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 50 < f 53) (f 50) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((-1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 56 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 50 < f 57) (f 50) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 1 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 50 < f 59) (f 50) (f 58) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 62 = f 61 - f 4 ∧ f 63 = sel (f 50 < f 62) (f 50) (f 60) ∧ f 64 = f 4 - f 55 ∧ f 65 = sel (f 50 < f 64) (f 50) (f 63) ∧ f 66 = -f 5 ∧ f 67 = sel (f 50 < f 66) (f 50) (f 65) ∧ f 68 = f 5 - f 55 ∧ f 69 = sel (f 50 < f 68) (f 50) (f 67) ∧ f 70 = -f 6 ∧ f 71 = sel (f 50 < f 70) (f 50) (f 69) ∧ f 72 = f 6 - f 55 ∧ f 73 = sel (f 50 < f 72) (f 50) (f 71) ∧ f 74 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 75 = f 74 - f 7 ∧ f 76 = sel (f 50 < f 75) (f 50) (f 73) ∧ f 77 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 78 = f 7 - f 77 ∧ f 79 = sel (f 50 < f 78) (f 50) (f 76) ∧ f 80 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 81 = f 80 - f 8 ∧ f 82 = sel (f 50 < f 81) (f 50) (f 79) ∧ f 83 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = f 8 - f 83 ∧ f 85 = sel (f 50 < f 84) (f 50) (f 82) ∧ f 86 = -f 9 ∧ True := (k2 E).1
theorem r62 (E : Eqs s u f) : f 62 = f 61 - f 4 := (S2 E).1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 50 < f 62) (f 50) (f 60) := (S2 E).2.1
theorem r64 (E : Eqs s u f) : f 64 = f 4 - f 55 := (S2 E).2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 50 < f 64) (f 50) (f 63) := (S2 E).2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = -f 5 := (S2 E).2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 50 < f 66) (f 50) (f 65) := (S2 E).2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 5 - f 55 := (S2 E).2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 50 < f 68) (f 50) (f 67) := (S2 E).2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = -f 6 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 50 < f 70) (f 50) (f 69) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 6 - f 55 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 50 < f 72) (f 50) (f 71) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 74 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 50 < f 75) (f 50) (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 7 - f 77 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 50 < f 78) (f 50) (f 76) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 80 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 50 < f 81) (f 50) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 8 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 50 < f 84) (f 50) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = -f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 87 = sel (f 50 < f 86) (f 50) (f 85) ∧ f 88 = f 9 - f 55 ∧ f 89 = sel (f 50 < f 88) (f 50) (f 87) ∧ f 90 = f 61 - f 10 ∧ f 91 = sel (f 50 < f 90) (f 50) (f 89) ∧ f 92 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 93 = f 10 - f 92 ∧ f 94 = sel (f 50 < f 93) (f 50) (f 91) ∧ f 95 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 96 = (((-10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 97 = f 96 - f 11 ∧ f 98 = sel (f 50 < f 97) (f 50) (f 94) ∧ f 99 = f 11 - f 95 ∧ f 100 = sel (f 50 < f 99) (f 50) (f 98) ∧ f 101 = f 5 - f 6 ∧ f 102 = sel (f 50 < f 101) (f 50) (f 100) ∧ f 103 = f 6 * f 36 ∧ f 104 = f 9 + f 103 ∧ f 105 = f 10 * f 104 ∧ f 106 = f 105 - f 4 ∧ f 107 = sel (f 50 < f 106) (f 15) (f 50) ∧ f 108 = f 15 - f 107 ∧ f 109 = sel (f 50 < f 102) (f 108) (f 50) ∧ f 110 = |f 0| ∧ f 111 = |f 1| ∧ True := (k3 E).1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 50 < f 86) (f 50) (f 85) := (S3 E).1
theorem r88 (E : Eqs s u f) : f 88 = f 9 - f 55 := (S3 E).2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 50 < f 88) (f 50) (f 87) := (S3 E).2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 61 - f 10 := (S3 E).2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 50 < f 90) (f 50) (f 89) := (S3 E).2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 10 - f 92 := (S3 E).2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 50 < f 93) (f 50) (f 91) := (S3 E).2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((-10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 96 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 50 < f 97) (f 50) (f 94) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 11 - f 95 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 50 < f 99) (f 50) (f 98) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 5 - f 6 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 50 < f 101) (f 50) (f 100) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 6 * f 36 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 9 + f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 10 * f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 105 - f 4 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 50 < f 106) (f 15) (f 50) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 15 - f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 50 < f 102) (f 108) (f 50) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = |f 0| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = |f 1| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 112 = f 110 + f 111 ∧ f 113 = |f 3| ∧ f 114 = f 112 + f 113 ∧ f 115 = |f 4| ∧ f 116 = f 114 + f 115 ∧ f 117 = |f 5| ∧ f 118 = f 116 + f 117 ∧ f 119 = |f 6| ∧ f 120 = f 118 + f 119 ∧ f 121 = |f 7| ∧ f 122 = f 120 + f 121 ∧ f 123 = |f 8| ∧ f 124 = f 122 + f 123 ∧ f 125 = |f 9| ∧ f 126 = f 124 + f 125 ∧ f 127 = |f 10| ∧ f 128 = f 126 + f 127 ∧ f 129 = |f 11| ∧ f 130 = f 128 + f 129 ∧ f 131 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 132 = f 131 - f 130 ∧ f 133 = sel (f 50 < f 132) (f 15) (f 50) ∧ f 134 = -f 3 ∧ f 135 = sel (f 50 < f 134) (f 50) (f 133) ∧ f 136 = sel (f 50 < f 3) (f 50) (f 135) ∧ True := (k4 E).1
theorem r112 (E : Eqs s u f) : f 112 = f 110 + f 111 := (S4 E).1
theorem r113 (E : Eqs s u f) : f 113 = |f 3| := (S4 E).2.1
theorem r114 (E : Eqs s u f) : f 114 = f 112 + f 113 := (S4 E).2.2.1
theorem r115 (E : Eqs s u f) : f 115 = |f 4| := (S4 E).2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 114 + f 115 := (S4 E).2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = |f 5| := (S4 E).2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 116 + f 117 := (S4 E).2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = |f 6| := (S4 E).2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 118 + f 119 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = |f 7| := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 120 + f 121 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = |f 8| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 122 + f 123 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = |f 9| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 124 + f 125 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = |f 10| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 126 + f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = |f 11| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 128 + f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 131 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 50 < f 132) (f 15) (f 50) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = -f 3 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 50 < f 134) (f 50) (f 133) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 50 < f 3) (f 50) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 137 = sel (f 50 < f 136) (f 109) (f 50) ∧ f 138 = sel (f 50 < f 137) (f 46) (f 0) ∧ f 139 = sel (f 50 < f 137) (f 44) (f 1) ∧ f 140 = sel (f 50 < f 137) (f 41) (f 2) ∧ f 141 = sel (f 50 < f 137) (f 50) (f 15) ∧ f 142 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 143 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 144 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 145 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ True := a5 E
theorem r137 (E : Eqs s u f) : f 137 = sel (f 50 < f 136) (f 109) (f 50) := (S5 E).1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 50 < f 137) (f 46) (f 0) := (S5 E).2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 50 < f 137) (f 44) (f 1) := (S5 E).2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 50 < f 137) (f 41) (f 2) := (S5 E).2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 50 < f 137) (f 50) (f 15) := (S5 E).2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 0) := E.input 0 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 1) := E.input 1 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 2) := E.input 2 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 3) := E.input 3 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 4) := E.input 4 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 5) := E.input 5 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 6) := E.input 6 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 7) := E.input 7 (by decide)
theorem n15 (E : Eqs s u f) : f 15 = (1:ℝ) := lit_of (r15 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (1/256:ℝ) := lit_of (r16 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (1000000:ℝ) := lit_of (r47 E) (by norm_num)
theorem n48 (E : Eqs s u f) : f 48 = (-1000000:ℝ) := lit_of (r48 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (0:ℝ) := lit_of (r50 E) (by norm_num)
theorem n55 (E : Eqs s u f) : f 55 = (1000:ℝ) := lit_of (r55 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (-1000:ℝ) := lit_of (r56 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1/1000000:ℝ) := lit_of (r61 E) (by norm_num)
theorem n74 (E : Eqs s u f) : f 74 = (1/1000:ℝ) := lit_of (r74 E) (by norm_num)
theorem n77 (E : Eqs s u f) : f 77 = (100:ℝ) := lit_of (r77 E) (by norm_num)
theorem n80 (E : Eqs s u f) : f 80 = (1/100000:ℝ) := lit_of (r80 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (10:ℝ) := lit_of (r83 E) (by norm_num)
theorem n92 (E : Eqs s u f) : f 92 = (1/10:ℝ) := lit_of (r92 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (10000:ℝ) := lit_of (r95 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (-10000:ℝ) := lit_of (r96 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r131 E) (by norm_num)
theorem n142 (E : Eqs s u f) : f 142 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r142 E) (by norm_num)
theorem n143 (E : Eqs s u f) : f 143 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r143 E) (by norm_num)
theorem n144 (E : Eqs s u f) : f 144 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r144 E) (by norm_num)
theorem n145 (E : Eqs s u f) : f 145 = (3602879701896397/36028797018963968:ℝ) := lit_of (r145 E) (by norm_num)
def P51 (f : ℕ → ℝ) : Prop := (f 50 < f 49)
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_if (r51 E) (n15 E) (n50 E) Iff.rfl
def P52 (f : ℕ → ℝ) : Prop := ¬P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_not (r52 E) (n15 E) (b51 E)
def P54 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 53) ∧ P52 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_and_not (r54 E) Iff.rfl (n50 E) (b52 E)
def P58 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 57) ∧ P54 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and_not (r58 E) Iff.rfl (n50 E) (b54 E)
def P60 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 59) ∧ P58 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_and_not (r60 E) Iff.rfl (n50 E) (b58 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 62) ∧ P60 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n50 E) (b60 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 64) ∧ P63 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n50 E) (b63 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 66) ∧ P65 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n50 E) (b65 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 68) ∧ P67 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n50 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 70) ∧ P69 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and_not (r71 E) Iff.rfl (n50 E) (b69 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n50 E) (b71 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n50 E) (b73 E)
def P79 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 78) ∧ P76 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and_not (r79 E) Iff.rfl (n50 E) (b76 E)
def P82 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 81) ∧ P79 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and_not (r82 E) Iff.rfl (n50 E) (b79 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n50 E) (b82 E)
def P87 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 86) ∧ P85 f
theorem b87 (E : Eqs s u f) : Says (f 87) (P87 f) := says_and_not (r87 E) Iff.rfl (n50 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 88) ∧ P87 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n50 E) (b87 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 90) ∧ P89 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n50 E) (b89 E)
def P94 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 93) ∧ P91 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and_not (r94 E) Iff.rfl (n50 E) (b91 E)
def P98 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 97) ∧ P94 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and_not (r98 E) Iff.rfl (n50 E) (b94 E)
def P100 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 99) ∧ P98 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and_not (r100 E) Iff.rfl (n50 E) (b98 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 101) ∧ P100 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n50 E) (b100 E)
def P107 (f : ℕ → ℝ) : Prop := (f 50 < f 106)
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_if (r107 E) (n15 E) (n50 E) Iff.rfl
def P108 (f : ℕ → ℝ) : Prop := ¬P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_not (r108 E) (n15 E) (b107 E)
def P109 (f : ℕ → ℝ) : Prop := P102 f ∧ P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_and (r109 E) ((gt_zero (n50 E) rfl).trans (says_pos (b102 E))) (b108 E) (n50 E)
def P133 (f : ℕ → ℝ) : Prop := (f 50 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n15 E) (n50 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 134) ∧ P133 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n50 E) (b133 E)
def P136 (f : ℕ → ℝ) : Prop := ¬(f 50 < f 3) ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and_not (r136 E) Iff.rfl (n50 E) (b135 E)
def P137 (f : ℕ → ℝ) : Prop := P136 f ∧ P109 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and (r137 E) ((gt_zero (n50 E) rfl).trans (says_pos (b136 E))) (b109 E) (n50 E)
def P141 (f : ℕ → ℝ) : Prop := ¬P137 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_unless (r141 E) (n50 E) (n15 E) ((gt_zero (n50 E) rfl).trans (says_pos (b137 E)))
theorem g0 (E : Eqs s u f) : ¬(f 50 < f 49) ↔ ((-1000000:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r49 E) (n48 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 50 < f 53) ↔ ((s 0) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r53 E) (l0 E) (n47 E))))
theorem g2 (E : Eqs s u f) : ¬(f 50 < f 57) ↔ ((-1000:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r57 E) (n56 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 50 < f 59) ↔ ((s 1) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r59 E) (l1 E) (n55 E))))
theorem g4 (E : Eqs s u f) : ¬(f 50 < f 62) ↔ ((1/1000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r62 E) (n61 E) (l4 E))))
theorem g5 (E : Eqs s u f) : ¬(f 50 < f 64) ↔ ((u 0) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r64 E) (l4 E) (n55 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 50 < f 66) ↔ ((0:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r66 E) (l5 E)).trans (e0 (u 1)))))
theorem g7 (E : Eqs s u f) : ¬(f 50 < f 68) ↔ ((u 1) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r68 E) (l5 E) (n55 E))))
theorem g8 (E : Eqs s u f) : ¬(f 50 < f 70) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r70 E) (l6 E)).trans (e0 (u 2)))))
theorem g9 (E : Eqs s u f) : ¬(f 50 < f 72) ↔ ((u 2) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r72 E) (l6 E) (n55 E))))
theorem g10 (E : Eqs s u f) : ¬(f 50 < f 75) ↔ ((1/1000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r75 E) (n74 E) (l7 E))))
theorem g11 (E : Eqs s u f) : ¬(f 50 < f 78) ↔ ((u 3) ≤ (100:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r78 E) (l7 E) (n77 E))))
theorem g12 (E : Eqs s u f) : ¬(f 50 < f 81) ↔ ((1/100000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r81 E) (n80 E) (l8 E))))
theorem g13 (E : Eqs s u f) : ¬(f 50 < f 84) ↔ ((u 4) ≤ (10:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r84 E) (l8 E) (n83 E))))
theorem g14 (E : Eqs s u f) : ¬(f 50 < f 86) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r86 E) (l9 E)).trans (e0 (u 5)))))
theorem g15 (E : Eqs s u f) : ¬(f 50 < f 88) ↔ ((u 5) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r88 E) (l9 E) (n55 E))))
theorem g16 (E : Eqs s u f) : ¬(f 50 < f 90) ↔ ((1/1000000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r90 E) (n61 E) (l10 E))))
theorem g17 (E : Eqs s u f) : ¬(f 50 < f 93) ↔ ((u 6) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r93 E) (l10 E) (n92 E))))
theorem g18 (E : Eqs s u f) : ¬(f 50 < f 97) ↔ ((-10000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r97 E) (n96 E) (l11 E))))
theorem g19 (E : Eqs s u f) : ¬(f 50 < f 99) ↔ ((u 7) ≤ (10000:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r99 E) (l11 E) (n95 E))))
theorem g20 (E : Eqs s u f) : ¬(f 50 < f 134) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((neg_of (r134 E) (l3 E)).trans (e0 (s 3)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g21 (E : Eqs s u f) : ¬(f 50 < f 3) ↔ ((s 3) ≤ (0:ℝ)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((l3 E).trans (e1 (s 3)))))
theorem g22 (E : Eqs s u f) : ¬(f 50 < f 101) ↔ ((u 1) ≤ (u 2)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff (sub_of (r101 E) (l5 E) (l6 E))))
noncomputable def p36 (s u : ℕ → ℝ) : ℝ := ((u 4)⁻¹)
theorem t36 (E : Eqs s u f) : f 36 = (p36 s u) := (rcp_of (r36 E) (l8 E))
theorem e2 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * (x1 + (x2 * (x3⁻¹)))) - x4) = ((x0 * ((x2 / x3) + x1)) - x4) := by field_identity
theorem g23 (E : Eqs s u f) : ¬(f 50 < f 106) ↔ (((u 6) * (((u 2) / (u 4)) + (u 5))) ≤ (u 0)) := ((not_congr (gt_zero (n50 E) rfl)).trans (le_iff ((sub_of (r106 E) (mul_of (r105 E) (l10 E) (add_of (r104 E) (l9 E) (mul_of (r103 E) (l6 E) (t36 E)))) (l4 E)).trans (e2 (u 6) (u 5) (u 2) (u 4) (u 0)))))
theorem m110 (E : Eqs s u f) (h : Valid s u) : f 110 ≤ (1000000:ℝ) := abs_le_of (r110 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m111 (E : Eqs s u f) (h : Valid s u) : f 111 ≤ (1000:ℝ) := abs_le_of (r111 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m112 (E : Eqs s u f) (h : Valid s u) : f 112 ≤ (1001000:ℝ) := add_bound (r112 E) (m110 E h) (m111 E h) (by norm_num)
theorem m113 (E : Eqs s u f) (h : Valid s u) : f 113 ≤ (0:ℝ) := abs_le_of (r113 E) (l3 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m114 (E : Eqs s u f) (h : Valid s u) : f 114 ≤ (1001000:ℝ) := add_bound (r114 E) (m112 E h) (m113 E h) (by norm_num)
theorem m115 (E : Eqs s u f) (h : Valid s u) : f 115 ≤ (1000:ℝ) := abs_le_of (r115 E) (l4 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m116 (E : Eqs s u f) (h : Valid s u) : f 116 ≤ (1002000:ℝ) := add_bound (r116 E) (m114 E h) (m115 E h) (by norm_num)
theorem m117 (E : Eqs s u f) (h : Valid s u) : f 117 ≤ (1000:ℝ) := abs_le_of (r117 E) (l5 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m118 (E : Eqs s u f) (h : Valid s u) : f 118 ≤ (1003000:ℝ) := add_bound (r118 E) (m116 E h) (m117 E h) (by norm_num)
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (1000:ℝ) := abs_le_of (r119 E) (l6 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (1004000:ℝ) := add_bound (r120 E) (m118 E h) (m119 E h) (by norm_num)
theorem m121 (E : Eqs s u f) (h : Valid s u) : f 121 ≤ (100:ℝ) := abs_le_of (r121 E) (l7 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m122 (E : Eqs s u f) (h : Valid s u) : f 122 ≤ (1004100:ℝ) := add_bound (r122 E) (m120 E h) (m121 E h) (by norm_num)
theorem m123 (E : Eqs s u f) (h : Valid s u) : f 123 ≤ (10:ℝ) := abs_le_of (r123 E) (l8 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m124 (E : Eqs s u f) (h : Valid s u) : f 124 ≤ (1004110:ℝ) := add_bound (r124 E) (m122 E h) (m123 E h) (by norm_num)
theorem m125 (E : Eqs s u f) (h : Valid s u) : f 125 ≤ (1000:ℝ) := abs_le_of (r125 E) (l9 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m126 (E : Eqs s u f) (h : Valid s u) : f 126 ≤ (1005110:ℝ) := add_bound (r126 E) (m124 E h) (m125 E h) (by norm_num)
theorem m127 (E : Eqs s u f) (h : Valid s u) : f 127 ≤ (1/10:ℝ) := abs_le_of (r127 E) (l10 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m128 (E : Eqs s u f) (h : Valid s u) : f 128 ≤ (10051101/10:ℝ) := add_bound (r128 E) (m126 E h) (m127 E h) (by norm_num)
theorem m129 (E : Eqs s u f) (h : Valid s u) : f 129 ≤ (10000:ℝ) := abs_le_of (r129 E) (l11 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (10151101/10:ℝ) := add_bound (r130 E) (m128 E h) (m129 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P137 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q47) (And.intro ((g1 E).1 q46) (And.intro ((g2 E).1 q44) (And.intro ((g3 E).1 q42) (And.intro ((g4 E).1 q40) (And.intro ((g5 E).1 q38) (And.intro ((g6 E).1 q36) ((g7 E).1 q34)))))))) (And.intro (And.intro ((g8 E).1 q32) (And.intro ((g9 E).1 q30) (And.intro ((g10 E).1 q28) (And.intro ((g11 E).1 q26) (And.intro ((g12 E).1 q24) (And.intro ((g13 E).1 q22) (And.intro ((g14 E).1 q20) ((g15 E).1 q18)))))))) (And.intro ((g16 E).1 q16) (And.intro ((g17 E).1 q14) (And.intro ((g18 E).1 q12) ((g19 E).1 q10)))))) (And.intro ((g20 E).1 q4) (And.intro ((g21 E).1 q2) (And.intro ((g22 E).1 q8) ((g23 E).1 q7)))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P137 f := by
  have v54 : P54 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v58 : P58 f := And.intro ((g2 E).2 h.1.1.2.2.1) v54
  have v60 : P60 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v58
  have v63 : P63 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v60
  have v65 : P65 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v63
  have v67 : P67 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v65
  have v69 : P69 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v67
  have v71 : P71 f := And.intro ((g8 E).2 h.1.2.1.1) v69
  have v73 : P73 f := And.intro ((g9 E).2 h.1.2.1.2.1) v71
  have v76 : P76 f := And.intro ((g10 E).2 h.1.2.1.2.2.1) v73
  have v79 : P79 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) v76
  have v82 : P82 f := And.intro ((g12 E).2 h.1.2.1.2.2.2.2.1) v79
  have v85 : P85 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) v82
  have v87 : P87 f := And.intro ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1) v85
  have v89 : P89 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) v87
  have v91 : P91 f := And.intro ((g16 E).2 h.1.2.2.1) v89
  have v94 : P94 f := And.intro ((g17 E).2 h.1.2.2.2.1) v91
  have v98 : P98 f := And.intro ((g18 E).2 h.1.2.2.2.2.1) v94
  have v100 : P100 f := And.intro ((g19 E).2 h.1.2.2.2.2.2) v98
  have v102 : P102 f := And.intro ((g22 E).2 h.2.2.2.1) v100
  have v109 : P109 f := And.intro v102 ((g23 E).2 h.2.2.2.2)
  have v135 : P135 f := And.intro ((g20 E).2 h.2.1) ((gt_zero (n50 E) rfl).2 (fits (r132 E) (n131 E) (m130 E h) (by norm_num)))
  have v136 : P136 f := And.intro ((g21 E).2 h.2.2.1) v135
  have v137 : P137 f := And.intro v136 v109
  exact v137
theorem valid (E : Eqs s u f) : f 50 < f 137 ↔ Valid s u :=
  ((gt_zero (n50 E) rfl).trans (says_pos (b137 E))).trans ⟨back E, forth E⟩
noncomputable def p18 (s u : ℕ → ℝ) : ℝ := ((s 1) * ((u 3)⁻¹))
theorem t18 (E : Eqs s u f) : f 18 = (p18 s u) := (mul_of (r18 E) (l1 E) (rcp_of (r17 E) (l7 E)))
theorem e3 (x0 x1 : ℝ) : ((1/256:ℝ) * (-((x0 * (x1⁻¹)) * (x0 * (x1⁻¹))))) = ((1/256:ℝ) * (-((x0 / x1) ^ 2))) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (Real.tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2)))) := (tanh_of (r22 E) ((mul_of (r21 E) (n16 E) (neg_of (r20 E) (mul_of (r19 E) (t18 E) (t18 E)))).trans (e3 (s 1) (u 3))))
noncomputable def p26 (s u : ℕ → ℝ) : ℝ := (((1:ℝ) + (Real.tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2))))) * (((1:ℝ) - (Real.tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2)))))⁻¹))
theorem t26 (E : Eqs s u f) : f 26 = (p26 s u) := (mul_of (r26 E) (add_of (r23 E) (n15 E) (t22 E)) (rcp_of (r25 E) (sub_of (r24 E) (n15 E) (t22 E))))
noncomputable def p27 (s u : ℕ → ℝ) : ℝ := ((p26 s u) * (p26 s u))
theorem t27 (E : Eqs s u f) : f 27 = (p27 s u) := (mul_of (r27 E) (t26 E) (t26 E))
noncomputable def p28 (s u : ℕ → ℝ) : ℝ := ((p27 s u) * (p27 s u))
theorem t28 (E : Eqs s u f) : f 28 = (p28 s u) := (mul_of (r28 E) (t27 E) (t27 E))
noncomputable def p29 (s u : ℕ → ℝ) : ℝ := ((p28 s u) * (p28 s u))
theorem t29 (E : Eqs s u f) : f 29 = (p29 s u) := (mul_of (r29 E) (t28 E) (t28 E))
noncomputable def p30 (s u : ℕ → ℝ) : ℝ := ((p29 s u) * (p29 s u))
theorem t30 (E : Eqs s u f) : f 30 = (p30 s u) := (mul_of (r30 E) (t29 E) (t29 E))
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := ((p30 s u) * (p30 s u))
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (mul_of (r31 E) (t30 E) (t30 E))
noncomputable def p32 (s u : ℕ → ℝ) : ℝ := ((p31 s u) * (p31 s u))
theorem t32 (E : Eqs s u f) : f 32 = (p32 s u) := (mul_of (r32 E) (t31 E) (t31 E))
theorem e4 (x0 x1 x2 : ℝ) : (x0 + ((x1 - x0) * ((((((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))))) * (((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))))) * ((((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))))) * (((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))))))) * (((((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))))) * (((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))))) * ((((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))))) * (((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))) * ((((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)))) * (((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))) * ((((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹)) * (((1:ℝ) + x2) * (((1:ℝ) - x2)⁻¹))))))))))) = (x0 + ((x1 - x0) * ((((((((((1:ℝ) + x2) / ((1:ℝ) - x2)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2))) := by field_identity
theorem t35 (E : Eqs s u f) : f 35 = (c0 s u) := ((add_of (r35 E) (l5 E) (mul_of (r34 E) (sub_of (r14 E) (l6 E) (l5 E)) (mul_of (r33 E) (t32 E) (t32 E)))).trans (e4 (u 1) (u 2) (Real.tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2))))))
theorem e5 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t38 (E : Eqs s u f) : f 38 = (Real.tanh ((s 1) / (u 4))) := (tanh_of (r38 E) ((mul_of (r37 E) (l1 E) (t36 E)).trans (e5 (s 1) (u 4))))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 * x1) + (x2 * x3)) = ((x0 * x1) + (x3 * x2)) := by field_identity
theorem t41 (E : Eqs s u f) : f 41 = (c1 s u) := ((add_of (r41 E) (mul_of (r39 E) (t35 E) (t38 E)) (mul_of (r40 E) (l1 E) (l9 E))).trans (e6 (c0 s u) (Real.tanh ((s 1) / (u 4))) (s 1) (u 5)))
theorem e7 (x0 x1 x2 x3 x4 : ℝ) : (x0 + ((x1 * (x2⁻¹)) * (x3 - x4))) = (x0 + ((x1 / x2) * (x3 - x4))) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c2 s u) := ((add_of (r44 E) (l1 E) (mul_of (r43 E) (mul_of (r13 E) (l10 E) (rcp_of (r12 E) (l4 E))) (sub_of (r42 E) (l11 E) (t41 E)))).trans (e7 (s 1) (u 6) (u 0) (u 7) (c1 s u)))
theorem t46 (E : Eqs s u f) : f 46 = (c3 s u) := (add_of (r46 E) (l0 E) (mul_of (r45 E) (l10 E) (t44 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 138 = (c3 s u) := (pick_yes (r138 E) (valid E) h).trans (t46 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 138 = (s 0) := (pick_no (r138 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 3 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 139 = (c2 s u) := (pick_yes (r139 E) (valid E) h).trans (t44 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 139 = (s 1) := (pick_no (r139 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 3 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 140 = (c4 s u) := (pick_yes (r140 E) (valid E) h).trans (t41 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 140 = (s 2) := (pick_no (r140 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 3 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 141 = (0:ℝ) := (pick_yes (r141 E) (valid E) h).trans (n50 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 141 = (1:ℝ) := (pick_no (r141 E) (valid E) h).trans (n15 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 3 then 1 else s 3 := (w3 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 83802019065065424264220310249376132538417152 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem e8 (x0 : ℝ) (h0 : (-1:ℝ) < x0) (h1 : x0 < (1:ℝ)) : (0:ℝ) < ((1:ℝ) - x0) := by nlinarith [mul_nonneg (sub_nonneg.2 (le_of_lt h0)) (sub_nonneg.2 (le_of_lt h0)), mul_nonneg (sub_nonneg.2 (le_of_lt h0)) (sub_nonneg.2 (le_of_lt h1)), mul_nonneg (sub_nonneg.2 (le_of_lt h1)) (sub_nonneg.2 (le_of_lt h1)), sq_nonneg (x0 * x0)]
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 140737488351232 k = true → prog.defR s u k := closed_sound (C := 140737488351232) (K := []) (N := [4, 7, 8, 24]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l4 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.1.2.2.2.2.1))) (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.2.1.2.2.1))) (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.1.2.2.2.2.1))) (And.intro (ne_of (sub_of (r24 (eqs s u)) (n15 (eqs s u)) (t22 (eqs s u))) (LT.lt.ne' (e8 (Real.tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2)))) (Real.neg_one_lt_tanh ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2)))) (Real.tanh_lt_one ((1/256:ℝ) * (-(((s 1) / (u 3)) ^ 2))))))) trivial)))) trivial
theorem d109 (s u : ℕ → ℝ) : prog.defR s u 109 := (defR_ite (k := 97) (c := .gt) (a := 102) (b := 50) (x := 108) (y := 50) wf (by decide +kernel) (by decide +kernel) (dU s u 102 (by decide +kernel) (by decide +kernel)) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 638895902515027619480307041861632) (K := []) (N := [8]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g12 (eqs s u)).1 (((gt_zero (n50 (eqs s u)) rfl).trans (says_pos (b102 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.1)))) trivial) trivial 108 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 50 (by decide +kernel) (by decide +kernel))))
theorem d137 (s u : ℕ → ℝ) : prog.defR s u 137 := (defR_ite (k := 125) (c := .gt) (a := 136) (b := 50) (x := 109) (y := 50) wf (by decide +kernel) (by decide +kernel) (dU s u 136 (by decide +kernel) (by decide +kernel)) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t0 => (d109 s u)) (fun t0 => (dU s u 50 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 46 := dV h 46 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 126) (c := .gt) (a := 137) (b := 50) (x := 46) (y := 0) wf (by decide +kernel) (by decide +kernel) (d137 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 127) (c := .gt) (a := 137) (b := 50) (x := 44) (y := 1) wf (by decide +kernel) (by decide +kernel) (d137 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 41 := dV h 41 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 128) (c := .gt) (a := 137) (b := 50) (x := 41) (y := 2) wf (by decide +kernel) (by decide +kernel) (d137 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 50 := (dU s u 50 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 129) (c := .gt) (a := 137) (b := 50) (x := 50) (y := 15) wf (by decide +kernel) (by decide +kernel) (d137 s u) (dU s u 50 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 15 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 4 8 3 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 3 then 1 else s j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 4 8 3 Valid next := judged

#print axioms verdict
