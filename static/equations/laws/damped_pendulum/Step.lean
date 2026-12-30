import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract damped_pendulum, SHA-256 3c147f3d905ff248206a6ad6044bcd39d4595a5eb1ecf3d51ceca14ceb2c38df. `s j` are the states, `u k` the inputs:
(s 0) theta
(s 1) omega
(s 2) alpha_ang
(s 3) energy
(s 4) invalid
(u 0) m
(u 1) L
(u 2) b
(u 3) dt
(u 4) tau_ext
-/

/-- I_piv -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) * ((u 1) ^ 2))
/-- tau_net -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 4) - ((((u 0) * (196133/20000:ℝ)) * (u 1)) * (Real.sin (s 0)))) - ((u 2) * (s 1)))
/-- acc -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((c1 s u) / (c0 s u))
/-- next.omega -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 3) * (c2 s u)))
/-- next.theta -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 3) * (c3 s u)))
/-- next.alpha_ang -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.energy -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((((1/2:ℝ) * (c0 s u)) * ((c3 s u) ^ 2)) + ((((u 0) * (196133/20000:ℝ)) * (u 1)) * ((1:ℝ) - (Real.cos (c4 s u)))))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-13/2:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (13/2:ℝ)) ∧ ((-100:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (100:ℝ)) ∧ ((1/100:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (100:ℝ)) ∧ ((1/20:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (20:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (100:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/2:ℝ)) ∧ ((-500:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (500:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ)) ∧ ((((u 3) ^ 2) * (196133/20000:ℝ)) ≤ ((1/25:ℝ) * (u 1))) ∧ (((u 3) * (u 2)) ≤ (c0 s u))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c4 s u), (c3 s u), (c5 s u), (c6 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 5, [
    .lit 0x40239d013a92a305 (196133) 20000,
    .bin .mul 5 10,
    .bin .mul 6 11,
    .una .sin 0,
    .bin .mul 12 13,
    .bin .sub 9 14,
    .bin .mul 1 7,
    .bin .sub 15 16,
    .bin .mul 6 6,
    .bin .mul 5 18,
    .una .rcp 19,
    .bin .mul 17 20,
    .bin .mul 8 21,
    .bin .add 1 22,
    .bin .mul 8 23,
    .bin .add 0 24,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x401a000000000000 (13) 2,
    .lit 0xc01a000000000000 (-13) 2,
    .bin .sub 29 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 30 31 27 31,
    .bin .sub 27 32,
    .bin .sub 0 28,
    .ite .gt 34 31 31 33,
    .lit 0x4059000000000000 (100) 1,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 37 1,
    .ite .gt 38 31 31 35,
    .bin .sub 1 36,
    .ite .gt 40 31 31 39,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 42 5,
    .ite .gt 43 31 31 41,
    .bin .sub 5 36,
    .ite .gt 45 31 31 44,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 47 6,
    .ite .gt 48 31 31 46,
    .lit 0x4034000000000000 (20) 1,
    .bin .sub 6 50,
    .ite .gt 51 31 31 49,
    .una .neg 7,
    .ite .gt 53 31 31 52,
    .bin .sub 7 36,
    .ite .gt 55 31 31 54,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 57 8,
    .ite .gt 58 31 31 56,
    .bin .sub 8 26,
    .ite .gt 60 31 31 59,
    .lit 0x407f400000000000 (500) 1,
    .lit 0xc07f400000000000 (-500) 1,
    .bin .sub 63 9,
    .ite .gt 64 31 31 61,
    .bin .sub 9 62,
    .ite .gt 66 31 31 65,
    .bin .mul 8 8,
    .bin .mul 10 68,
    .lit 0x3fa47ae147ae147b (1) 25,
    .bin .mul 6 70,
    .bin .sub 69 71,
    .ite .gt 72 31 31 67,
    .bin .mul 7 8,
    .bin .sub 74 19,
    .ite .gt 75 31 31 73,
    .una .abs 0,
    .una .abs 1,
    .bin .add 77 78,
    .una .abs 4,
    .bin .add 79 80,
    .una .abs 5,
    .bin .add 81 82,
    .una .abs 6,
    .bin .add 83 84,
    .una .abs 7,
    .bin .add 85 86,
    .una .abs 8,
    .bin .add 87 88,
    .una .abs 9,
    .bin .add 89 90,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 92 91,
    .ite .gt 93 31 27 31,
    .una .neg 4,
    .ite .gt 95 31 31 94,
    .ite .gt 4 31 31 96,
    .ite .gt 97 31 76 31,
    .ite .gt 98 31 25 0,
    .ite .gt 98 31 23 1,
    .ite .gt 98 31 21 2,
    .bin .mul 19 26,
    .bin .mul 23 23,
    .bin .mul 102 103,
    .una .cos 25,
    .bin .sub 27 105,
    .bin .mul 12 106,
    .bin .add 104 107,
    .ite .gt 98 31 108 3,
    .ite .gt 98 31 31 27,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696],
  [99, 100, 101, 109, 110], [⟨.ge, 0, 29⟩, ⟨.le, 0, 28⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 36⟩, ⟨.ge, 4, 31⟩, ⟨.le, 4, 31⟩, ⟨.ge, 5, 111⟩, ⟨.le, 5, 36⟩, ⟨.ge, 6, 112⟩, ⟨.le, 6, 50⟩, ⟨.ge, 7, 31⟩, ⟨.le, 7, 36⟩, ⟨.ge, 8, 113⟩, ⟨.le, 8, 26⟩, ⟨.ge, 9, 63⟩, ⟨.le, 9, 62⟩]⟩

def B0 : List Node := [.lit 0x40239d013a92a305 (196133) 20000, .bin .mul 5 10, .bin .mul 6 11, .una .sin 0, .bin .mul 12 13, .bin .sub 9 14, .bin .mul 1 7, .bin .sub 15 16, .bin .mul 6 6, .bin .mul 5 18, .una .rcp 19, .bin .mul 17 20, .bin .mul 8 21, .bin .add 1 22, .bin .mul 8 23, .bin .add 0 24, .lit 0x3fe0000000000000 (1) 2, .lit 0x3ff0000000000000 (1) 1, .lit 0x401a000000000000 (13) 2, .lit 0xc01a000000000000 (-13) 2, .bin .sub 29 0, .lit 0x0000000000000000 (0) 1, .ite .gt 30 31 27 31, .bin .sub 27 32, .bin .sub 0 28]
def B1 : List Node := [.ite .gt 34 31 31 33, .lit 0x4059000000000000 (100) 1, .lit 0xc059000000000000 (-100) 1, .bin .sub 37 1, .ite .gt 38 31 31 35, .bin .sub 1 36, .ite .gt 40 31 31 39, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 42 5, .ite .gt 43 31 31 41, .bin .sub 5 36, .ite .gt 45 31 31 44, .lit 0x3fa999999999999a (1) 20, .bin .sub 47 6, .ite .gt 48 31 31 46, .lit 0x4034000000000000 (20) 1, .bin .sub 6 50, .ite .gt 51 31 31 49, .una .neg 7, .ite .gt 53 31 31 52, .bin .sub 7 36, .ite .gt 55 31 31 54, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 57 8, .ite .gt 58 31 31 56]
def B2 : List Node := [.bin .sub 8 26, .ite .gt 60 31 31 59, .lit 0x407f400000000000 (500) 1, .lit 0xc07f400000000000 (-500) 1, .bin .sub 63 9, .ite .gt 64 31 31 61, .bin .sub 9 62, .ite .gt 66 31 31 65, .bin .mul 8 8, .bin .mul 10 68, .lit 0x3fa47ae147ae147b (1) 25, .bin .mul 6 70, .bin .sub 69 71, .ite .gt 72 31 31 67, .bin .mul 7 8, .bin .sub 74 19, .ite .gt 75 31 31 73, .una .abs 0, .una .abs 1, .bin .add 77 78, .una .abs 4, .bin .add 79 80, .una .abs 5, .bin .add 81 82, .una .abs 6]
def B3 : List Node := [.bin .add 83 84, .una .abs 7, .bin .add 85 86, .una .abs 8, .bin .add 87 88, .una .abs 9, .bin .add 89 90, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 92 91, .ite .gt 93 31 27 31, .una .neg 4, .ite .gt 95 31 31 94, .ite .gt 4 31 31 96, .ite .gt 97 31 76 31, .ite .gt 98 31 25 0, .ite .gt 98 31 23 1, .ite .gt 98 31 21 2, .bin .mul 19 26, .bin .mul 23 23, .bin .mul 102 103, .una .cos 25, .bin .sub 27 105, .bin .mul 12 106, .bin .add 104 107, .ite .gt 98 31 108 3]
def B4 : List Node := [.ite .gt 98 31 31 27, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696]
def T4 : List Node := B4
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 5, f k = s k
  input : ∀ k < 5, f (5 + k) = u k
  rows : Rows f T0 10
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 10 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 10 ∧ Rows f T1 35 := rows_append B0 T1 10 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 35 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 35 ∧ Rows f T2 60 := rows_append B1 T2 35 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 60 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 60 ∧ Rows f T3 85 := rows_append B2 T3 60 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 85 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 85 ∧ Rows f T4 110 := rows_append B3 T4 85 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 110 := (k3 E).2
theorem S0 (E : Eqs s u f) : f 10 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 11 = f 5 * f 10 ∧ f 12 = f 6 * f 11 ∧ f 13 = Real.sin (f 0) ∧ f 14 = f 12 * f 13 ∧ f 15 = f 9 - f 14 ∧ f 16 = f 1 * f 7 ∧ f 17 = f 15 - f 16 ∧ f 18 = f 6 * f 6 ∧ f 19 = f 5 * f 18 ∧ f 20 = (f 19)⁻¹ ∧ f 21 = f 17 * f 20 ∧ f 22 = f 8 * f 21 ∧ f 23 = f 1 + f 22 ∧ f 24 = f 8 * f 23 ∧ f 25 = f 0 + f 24 ∧ f 26 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 27 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 28 = (((13) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 29 = (((-13) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 30 = f 29 - f 0 ∧ f 31 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 32 = sel (f 31 < f 30) (f 27) (f 31) ∧ f 33 = f 27 - f 32 ∧ f 34 = f 0 - f 28 ∧ True := (k0 E).1
theorem r10 (E : Eqs s u f) : f 10 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S0 E).1
theorem r11 (E : Eqs s u f) : f 11 = f 5 * f 10 := (S0 E).2.1
theorem r12 (E : Eqs s u f) : f 12 = f 6 * f 11 := (S0 E).2.2.1
theorem r13 (E : Eqs s u f) : f 13 = Real.sin (f 0) := (S0 E).2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = f 12 * f 13 := (S0 E).2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 9 - f 14 := (S0 E).2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 1 * f 7 := (S0 E).2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 15 - f 16 := (S0 E).2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 6 * f 6 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 5 * f 18 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (f 19)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 17 * f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 8 * f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 1 + f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 8 * f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 0 + f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (((13) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((-13) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 29 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 31 < f 30) (f 27) (f 31) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 27 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 0 - f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 35 = sel (f 31 < f 34) (f 31) (f 33) ∧ f 36 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 37 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = f 37 - f 1 ∧ f 39 = sel (f 31 < f 38) (f 31) (f 35) ∧ f 40 = f 1 - f 36 ∧ f 41 = sel (f 31 < f 40) (f 31) (f 39) ∧ f 42 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 43 = f 42 - f 5 ∧ f 44 = sel (f 31 < f 43) (f 31) (f 41) ∧ f 45 = f 5 - f 36 ∧ f 46 = sel (f 31 < f 45) (f 31) (f 44) ∧ f 47 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 48 = f 47 - f 6 ∧ f 49 = sel (f 31 < f 48) (f 31) (f 46) ∧ f 50 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 51 = f 6 - f 50 ∧ f 52 = sel (f 31 < f 51) (f 31) (f 49) ∧ f 53 = -f 7 ∧ f 54 = sel (f 31 < f 53) (f 31) (f 52) ∧ f 55 = f 7 - f 36 ∧ f 56 = sel (f 31 < f 55) (f 31) (f 54) ∧ f 57 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 58 = f 57 - f 8 ∧ f 59 = sel (f 31 < f 58) (f 31) (f 56) ∧ True := (k1 E).1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 31 < f 34) (f 31) (f 33) := (S1 E).1
theorem r36 (E : Eqs s u f) : f 36 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r37 (E : Eqs s u f) : f 37 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 37 - f 1 := (S1 E).2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 31 < f 38) (f 31) (f 35) := (S1 E).2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 1 - f 36 := (S1 E).2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 31 < f 40) (f 31) (f 39) := (S1 E).2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 42 - f 5 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 31 < f 43) (f 31) (f 41) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 5 - f 36 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 31 < f 45) (f 31) (f 44) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 47 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 31 < f 48) (f 31) (f 46) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((20) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 6 - f 50 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 31 < f 51) (f 31) (f 49) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = -f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 31 < f 53) (f 31) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 7 - f 36 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 31 < f 55) (f 31) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 57 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 31 < f 58) (f 31) (f 56) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 60 = f 8 - f 26 ∧ f 61 = sel (f 31 < f 60) (f 31) (f 59) ∧ f 62 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 64 = f 63 - f 9 ∧ f 65 = sel (f 31 < f 64) (f 31) (f 61) ∧ f 66 = f 9 - f 62 ∧ f 67 = sel (f 31 < f 66) (f 31) (f 65) ∧ f 68 = f 8 * f 8 ∧ f 69 = f 10 * f 68 ∧ f 70 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) ∧ f 71 = f 6 * f 70 ∧ f 72 = f 69 - f 71 ∧ f 73 = sel (f 31 < f 72) (f 31) (f 67) ∧ f 74 = f 7 * f 8 ∧ f 75 = f 74 - f 19 ∧ f 76 = sel (f 31 < f 75) (f 31) (f 73) ∧ f 77 = |f 0| ∧ f 78 = |f 1| ∧ f 79 = f 77 + f 78 ∧ f 80 = |f 4| ∧ f 81 = f 79 + f 80 ∧ f 82 = |f 5| ∧ f 83 = f 81 + f 82 ∧ f 84 = |f 6| ∧ True := (k2 E).1
theorem r60 (E : Eqs s u f) : f 60 = f 8 - f 26 := (S2 E).1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 31 < f 60) (f 31) (f 59) := (S2 E).2.1
theorem r62 (E : Eqs s u f) : f 62 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 63 - f 9 := (S2 E).2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 31 < f 64) (f 31) (f 61) := (S2 E).2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 9 - f 62 := (S2 E).2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 31 < f 66) (f 31) (f 65) := (S2 E).2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 8 * f 8 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 10 * f 68 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (((1) : ℤ) : ℝ) / ((25 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 6 * f 70 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 69 - f 71 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 31 < f 72) (f 31) (f 67) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 7 * f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 74 - f 19 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 31 < f 75) (f 31) (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = |f 0| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = |f 1| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 77 + f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = |f 4| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 79 + f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = |f 5| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 81 + f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = |f 6| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 85 = f 83 + f 84 ∧ f 86 = |f 7| ∧ f 87 = f 85 + f 86 ∧ f 88 = |f 8| ∧ f 89 = f 87 + f 88 ∧ f 90 = |f 9| ∧ f 91 = f 89 + f 90 ∧ f 92 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 93 = f 92 - f 91 ∧ f 94 = sel (f 31 < f 93) (f 27) (f 31) ∧ f 95 = -f 4 ∧ f 96 = sel (f 31 < f 95) (f 31) (f 94) ∧ f 97 = sel (f 31 < f 4) (f 31) (f 96) ∧ f 98 = sel (f 31 < f 97) (f 76) (f 31) ∧ f 99 = sel (f 31 < f 98) (f 25) (f 0) ∧ f 100 = sel (f 31 < f 98) (f 23) (f 1) ∧ f 101 = sel (f 31 < f 98) (f 21) (f 2) ∧ f 102 = f 19 * f 26 ∧ f 103 = f 23 * f 23 ∧ f 104 = f 102 * f 103 ∧ f 105 = Real.cos (f 25) ∧ f 106 = f 27 - f 105 ∧ f 107 = f 12 * f 106 ∧ f 108 = f 104 + f 107 ∧ f 109 = sel (f 31 < f 98) (f 108) (f 3) ∧ True := (k3 E).1
theorem r85 (E : Eqs s u f) : f 85 = f 83 + f 84 := (S3 E).1
theorem r86 (E : Eqs s u f) : f 86 = |f 7| := (S3 E).2.1
theorem r87 (E : Eqs s u f) : f 87 = f 85 + f 86 := (S3 E).2.2.1
theorem r88 (E : Eqs s u f) : f 88 = |f 8| := (S3 E).2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = f 87 + f 88 := (S3 E).2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = |f 9| := (S3 E).2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 89 + f 90 := (S3 E).2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 92 - f 91 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 31 < f 93) (f 27) (f 31) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = -f 4 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 31 < f 95) (f 31) (f 94) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 31 < f 4) (f 31) (f 96) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = sel (f 31 < f 97) (f 76) (f 31) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 31 < f 98) (f 25) (f 0) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 31 < f 98) (f 23) (f 1) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = sel (f 31 < f 98) (f 21) (f 2) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 19 * f 26 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 23 * f 23 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 102 * f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = Real.cos (f 25) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 27 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 12 * f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 104 + f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 31 < f 98) (f 108) (f 3) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 110 = sel (f 31 < f 98) (f 31) (f 27) ∧ f 111 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 112 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 113 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ True := a4 E
theorem r110 (E : Eqs s u f) : f 110 = sel (f 31 < f 98) (f 31) (f 27) := (S4 E).1
theorem r111 (E : Eqs s u f) : f 111 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S4 E).2.1
theorem r112 (E : Eqs s u f) : f 112 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S4 E).2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 0) := E.input 0 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 1) := E.input 1 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 2) := E.input 2 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 3) := E.input 3 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 4) := E.input 4 (by decide)
theorem n10 (E : Eqs s u f) : f 10 = (196133/20000:ℝ) := lit_of (r10 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (1/2:ℝ) := lit_of (r26 E) (by norm_num)
theorem n27 (E : Eqs s u f) : f 27 = (1:ℝ) := lit_of (r27 E) (by norm_num)
theorem n28 (E : Eqs s u f) : f 28 = (13/2:ℝ) := lit_of (r28 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (-13/2:ℝ) := lit_of (r29 E) (by norm_num)
theorem n31 (E : Eqs s u f) : f 31 = (0:ℝ) := lit_of (r31 E) (by norm_num)
theorem n36 (E : Eqs s u f) : f 36 = (100:ℝ) := lit_of (r36 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (-100:ℝ) := lit_of (r37 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (1/100:ℝ) := lit_of (r42 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (1/20:ℝ) := lit_of (r47 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (20:ℝ) := lit_of (r50 E) (by norm_num)
theorem n57 (E : Eqs s u f) : f 57 = (1/1000000:ℝ) := lit_of (r57 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (500:ℝ) := lit_of (r62 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (-500:ℝ) := lit_of (r63 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (1/25:ℝ) := lit_of (r70 E) (by norm_num)
theorem n92 (E : Eqs s u f) : f 92 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r92 E) (by norm_num)
theorem n111 (E : Eqs s u f) : f 111 = (5764607523034235/576460752303423488:ℝ) := lit_of (r111 E) (by norm_num)
theorem n112 (E : Eqs s u f) : f 112 = (3602879701896397/72057594037927936:ℝ) := lit_of (r112 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r113 E) (by norm_num)
def P32 (f : ℕ → ℝ) : Prop := (f 31 < f 30)
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_if (r32 E) (n27 E) (n31 E) Iff.rfl
def P33 (f : ℕ → ℝ) : Prop := ¬P32 f
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_not (r33 E) (n27 E) (b32 E)
def P35 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 34) ∧ P33 f
theorem b35 (E : Eqs s u f) : Says (f 35) (P35 f) := says_and_not (r35 E) Iff.rfl (n31 E) (b33 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 38) ∧ P35 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n31 E) (b35 E)
def P41 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 40) ∧ P39 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n31 E) (b39 E)
def P44 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 43) ∧ P41 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and_not (r44 E) Iff.rfl (n31 E) (b41 E)
def P46 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 45) ∧ P44 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_and_not (r46 E) Iff.rfl (n31 E) (b44 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 48) ∧ P46 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n31 E) (b46 E)
def P52 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 51) ∧ P49 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_and_not (r52 E) Iff.rfl (n31 E) (b49 E)
def P54 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 53) ∧ P52 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_and_not (r54 E) Iff.rfl (n31 E) (b52 E)
def P56 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 55) ∧ P54 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and_not (r56 E) Iff.rfl (n31 E) (b54 E)
def P59 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 58) ∧ P56 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and_not (r59 E) Iff.rfl (n31 E) (b56 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 60) ∧ P59 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n31 E) (b59 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 64) ∧ P61 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n31 E) (b61 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 66) ∧ P65 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n31 E) (b65 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 72) ∧ P67 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n31 E) (b67 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n31 E) (b73 E)
def P94 (f : ℕ → ℝ) : Prop := (f 31 < f 93)
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_if (r94 E) (n27 E) (n31 E) Iff.rfl
def P96 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 95) ∧ P94 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and_not (r96 E) Iff.rfl (n31 E) (b94 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 31 < f 4) ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n31 E) (b96 E)
def P98 (f : ℕ → ℝ) : Prop := P97 f ∧ P76 f
theorem b98 (E : Eqs s u f) : Says (f 98) (P98 f) := says_and (r98 E) ((gt_zero (n31 E) rfl).trans (says_pos (b97 E))) (b76 E) (n31 E)
def P110 (f : ℕ → ℝ) : Prop := ¬P98 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_unless (r110 E) (n31 E) (n27 E) ((gt_zero (n31 E) rfl).trans (says_pos (b98 E)))
theorem g0 (E : Eqs s u f) : ¬(f 31 < f 30) ↔ ((-13/2:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r30 E) (n29 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 31 < f 34) ↔ ((s 0) ≤ (13/2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r34 E) (l0 E) (n28 E))))
theorem g2 (E : Eqs s u f) : ¬(f 31 < f 38) ↔ ((-100:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r38 E) (n37 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 31 < f 40) ↔ ((s 1) ≤ (100:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r40 E) (l1 E) (n36 E))))
theorem g4 (E : Eqs s u f) : ¬(f 31 < f 43) ↔ ((1/100:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r43 E) (n42 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 31 < f 45) ↔ ((u 0) ≤ (100:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r45 E) (l5 E) (n36 E))))
theorem g6 (E : Eqs s u f) : ¬(f 31 < f 48) ↔ ((1/20:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r48 E) (n47 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 31 < f 51) ↔ ((u 1) ≤ (20:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r51 E) (l6 E) (n50 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g8 (E : Eqs s u f) : ¬(f 31 < f 53) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r53 E) (l7 E)).trans (e0 (u 2)))))
theorem g9 (E : Eqs s u f) : ¬(f 31 < f 55) ↔ ((u 2) ≤ (100:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r55 E) (l7 E) (n36 E))))
theorem g10 (E : Eqs s u f) : ¬(f 31 < f 58) ↔ ((1/1000000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r58 E) (n57 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 31 < f 60) ↔ ((u 3) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r60 E) (l8 E) (n26 E))))
theorem g12 (E : Eqs s u f) : ¬(f 31 < f 64) ↔ ((-500:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r64 E) (n63 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 31 < f 66) ↔ ((u 4) ≤ (500:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff (sub_of (r66 E) (l9 E) (n62 E))))
theorem g14 (E : Eqs s u f) : ¬(f 31 < f 95) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((neg_of (r95 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g15 (E : Eqs s u f) : ¬(f 31 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
theorem e2 (x0 x1 : ℝ) : (((196133/20000:ℝ) * (x0 * x0)) - (x1 * (1/25:ℝ))) = (((x0 ^ 2) * (196133/20000:ℝ)) - ((1/25:ℝ) * x1)) := by field_identity
theorem g16 (E : Eqs s u f) : ¬(f 31 < f 72) ↔ ((((u 3) ^ 2) * (196133/20000:ℝ)) ≤ ((1/25:ℝ) * (u 1))) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((sub_of (r72 E) (mul_of (r69 E) (n10 E) (mul_of (r68 E) (l8 E) (l8 E))) (mul_of (r71 E) (l6 E) (n70 E))).trans (e2 (u 3) (u 1)))))
theorem e3 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t19 (E : Eqs s u f) : f 19 = (c0 s u) := ((mul_of (r19 E) (l5 E) (mul_of (r18 E) (l6 E) (l6 E))).trans (e3 (u 0) (u 1)))
theorem e4 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g17 (E : Eqs s u f) : ¬(f 31 < f 75) ↔ (((u 3) * (u 2)) ≤ (c0 s u)) := ((not_congr (gt_zero (n31 E) rfl)).trans (le_iff ((sub_of (r75 E) (mul_of (r74 E) (l7 E) (l8 E)) (t19 E)).trans (e4 (u 2) (u 3) (c0 s u)))))
theorem m77 (E : Eqs s u f) (h : Valid s u) : f 77 ≤ (13/2:ℝ) := abs_le_of (r77 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m78 (E : Eqs s u f) (h : Valid s u) : f 78 ≤ (100:ℝ) := abs_le_of (r78 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m79 (E : Eqs s u f) (h : Valid s u) : f 79 ≤ (213/2:ℝ) := add_bound (r79 E) (m77 E h) (m78 E h) (by norm_num)
theorem m80 (E : Eqs s u f) (h : Valid s u) : f 80 ≤ (0:ℝ) := abs_le_of (r80 E) (l4 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m81 (E : Eqs s u f) (h : Valid s u) : f 81 ≤ (213/2:ℝ) := add_bound (r81 E) (m79 E h) (m80 E h) (by norm_num)
theorem m82 (E : Eqs s u f) (h : Valid s u) : f 82 ≤ (100:ℝ) := abs_le_of (r82 E) (l5 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m83 (E : Eqs s u f) (h : Valid s u) : f 83 ≤ (413/2:ℝ) := add_bound (r83 E) (m81 E h) (m82 E h) (by norm_num)
theorem m84 (E : Eqs s u f) (h : Valid s u) : f 84 ≤ (20:ℝ) := abs_le_of (r84 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m85 (E : Eqs s u f) (h : Valid s u) : f 85 ≤ (453/2:ℝ) := add_bound (r85 E) (m83 E h) (m84 E h) (by norm_num)
theorem m86 (E : Eqs s u f) (h : Valid s u) : f 86 ≤ (100:ℝ) := abs_le_of (r86 E) (l7 E) h.1.2.1 h.1.2.2.1 (by norm_num) (by norm_num)
theorem m87 (E : Eqs s u f) (h : Valid s u) : f 87 ≤ (653/2:ℝ) := add_bound (r87 E) (m85 E h) (m86 E h) (by norm_num)
theorem m88 (E : Eqs s u f) (h : Valid s u) : f 88 ≤ (1/2:ℝ) := abs_le_of (r88 E) (l8 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m89 (E : Eqs s u f) (h : Valid s u) : f 89 ≤ (327:ℝ) := add_bound (r89 E) (m87 E h) (m88 E h) (by norm_num)
theorem m90 (E : Eqs s u f) (h : Valid s u) : f 90 ≤ (500:ℝ) := abs_le_of (r90 E) (l9 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m91 (E : Eqs s u f) (h : Valid s u) : f 91 ≤ (827:ℝ) := add_bound (r91 E) (m89 E h) (m90 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P98 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q35) (And.intro ((g1 E).1 q34) (And.intro ((g2 E).1 q32) (And.intro ((g3 E).1 q30) (And.intro ((g4 E).1 q28) (And.intro ((g5 E).1 q26) (And.intro ((g6 E).1 q24) ((g7 E).1 q22)))))))) (And.intro ((g8 E).1 q20) (And.intro ((g9 E).1 q18) (And.intro ((g10 E).1 q16) (And.intro ((g11 E).1 q14) (And.intro ((g12 E).1 q12) ((g13 E).1 q10))))))) (And.intro ((g14 E).1 q4) (And.intro ((g15 E).1 q2) (And.intro ((g16 E).1 q8) ((g17 E).1 q6)))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P98 f := by
  have v35 : P35 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v39 : P39 f := And.intro ((g2 E).2 h.1.1.2.2.1) v35
  have v41 : P41 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v39
  have v44 : P44 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v41
  have v46 : P46 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v44
  have v49 : P49 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v46
  have v52 : P52 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v49
  have v54 : P54 f := And.intro ((g8 E).2 h.1.2.1) v52
  have v56 : P56 f := And.intro ((g9 E).2 h.1.2.2.1) v54
  have v59 : P59 f := And.intro ((g10 E).2 h.1.2.2.2.1) v56
  have v61 : P61 f := And.intro ((g11 E).2 h.1.2.2.2.2.1) v59
  have v65 : P65 f := And.intro ((g12 E).2 h.1.2.2.2.2.2.1) v61
  have v67 : P67 f := And.intro ((g13 E).2 h.1.2.2.2.2.2.2) v65
  have v73 : P73 f := And.intro ((g16 E).2 h.2.2.2.1) v67
  have v76 : P76 f := And.intro ((g17 E).2 h.2.2.2.2) v73
  have v96 : P96 f := And.intro ((g14 E).2 h.2.1) ((gt_zero (n31 E) rfl).2 (fits (r93 E) (n92 E) (m91 E h) (by norm_num)))
  have v97 : P97 f := And.intro ((g15 E).2 h.2.2.1) v96
  have v98 : P98 f := And.intro v97 v76
  exact v98
theorem valid (E : Eqs s u f) : f 31 < f 98 ↔ Valid s u :=
  ((gt_zero (n31 E) rfl).trans (says_pos (b98 E))).trans ⟨back E, forth E⟩
noncomputable def p12 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((u 0) * (196133/20000:ℝ)))
theorem t12 (E : Eqs s u f) : f 12 = (p12 s u) := (mul_of (r12 E) (l6 E) (mul_of (r11 E) (l5 E) (n10 E)))
theorem t13 (E : Eqs s u f) : f 13 = (Real.sin (s 0)) := (sin_of (r13 E) (l0 E))
theorem e5 (x0 x1 x2 x3 x4 x5 : ℝ) : ((x0 - ((x1 * (x2 * (196133/20000:ℝ))) * x3)) - (x4 * x5)) = ((x0 - (((x2 * (196133/20000:ℝ)) * x1) * x3)) - (x5 * x4)) := by field_identity
theorem t17 (E : Eqs s u f) : f 17 = (c1 s u) := ((sub_of (r17 E) (sub_of (r15 E) (l9 E) (mul_of (r14 E) (t12 E) (t13 E))) (mul_of (r16 E) (l1 E) (l7 E))).trans (e5 (u 4) (u 1) (u 0) (Real.sin (s 0)) (s 1) (u 2)))
theorem e6 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c2 s u) := ((mul_of (r21 E) (t17 E) (rcp_of (r20 E) (t19 E))).trans (e6 (c1 s u) (c0 s u)))
theorem t23 (E : Eqs s u f) : f 23 = (c3 s u) := (add_of (r23 E) (l1 E) (mul_of (r22 E) (l8 E) (t21 E)))
theorem t25 (E : Eqs s u f) : f 25 = (c4 s u) := (add_of (r25 E) (l0 E) (mul_of (r24 E) (l8 E) (t23 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 99 = (c4 s u) := (pick_yes (r99 E) (valid E) h).trans (t25 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 99 = (s 0) := (pick_no (r99 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 100 = (c3 s u) := (pick_yes (r100 E) (valid E) h).trans (t23 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 100 = (s 1) := (pick_no (r100 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 101 = (c5 s u) := (pick_yes (r101 E) (valid E) h).trans (t21 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 101 = (s 2) := (pick_no (r101 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t105 (E : Eqs s u f) : f 105 = (Real.cos (c4 s u)) := (cos_of (r105 E) (t25 E))
theorem e7 (x0 x1 x2 x3 x4 : ℝ) : (((x0 * (1/2:ℝ)) * (x1 * x1)) + ((x2 * (x3 * (196133/20000:ℝ))) * ((1:ℝ) - x4))) = ((((1/2:ℝ) * x0) * (x1 ^ 2)) + (((x3 * (196133/20000:ℝ)) * x2) * ((1:ℝ) - x4))) := by field_identity
theorem t108 (E : Eqs s u f) : f 108 = (c6 s u) := ((add_of (r108 E) (mul_of (r104 E) (mul_of (r102 E) (t19 E) (n26 E)) (mul_of (r103 E) (t23 E) (t23 E))) (mul_of (r107 E) (t12 E) (sub_of (r106 E) (n27 E) (t105 E)))).trans (e7 (c0 s u) (c3 s u) (u 1) (u 0) (Real.cos (c4 s u))))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 109 = (c6 s u) := (pick_yes (r109 E) (valid E) h).trans (t108 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 109 = (s 3) := (pick_no (r109 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 110 = (0:ℝ) := (pick_yes (r110 E) (valid E) h).trans (n31 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 110 = (1:ℝ) := (pick_no (r110 E) (valid E) h).trans (n27 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 19476817647206630639296096332938240 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 643966504915940535960325496765440 k = true → prog.defR s u k := closed_sound (C := 643966504915940535960325496765440) (K := []) (N := [19]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (t19 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (c0 s u) from (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.1.2.2.2.2.1) (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.1.2.2.2.2.2.2.1) 2))))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 25 := dV h 25 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 89) (c := .gt) (a := 98) (b := 31) (x := 25) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 98 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 23 := dV h 23 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 90) (c := .gt) (a := 98) (b := 31) (x := 23) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 98 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 21 := dV h 21 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 91) (c := .gt) (a := 98) (b := 31) (x := 21) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 98 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 108 := dV h 108 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 99) (c := .gt) (a := 98) (b := 31) (x := 108) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 98 (by decide +kernel) (by decide +kernel)) (dU s u 31 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 110 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 5 5 4 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 4 then 1 else s j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 5 5 4 Valid next := judged

#print axioms verdict
