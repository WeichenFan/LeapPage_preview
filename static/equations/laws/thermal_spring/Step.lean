import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract thermal_spring, SHA-256 1cdc1d241f76bb684ff3ca05d68f38a687a8e5c258af13ffb83fcd7c7410c874. `s j` are the states, `u k` the inputs:
(s 0) x
(s 1) v
(s 2) k_eff
(s 3) F_spring
(s 4) invalid
(u 0) m
(u 1) k0
(u 2) alpha
(u 3) c
(u 4) dt
(u 5) T
(u 6) F_ext
-/

/-- k_cur -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((1:ℝ) - ((u 2) * ((u 5) - (5863/20:ℝ)))))
/-- F_s -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((-(c0 s u)) * (s 0))
/-- F_net -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 6) + (c1 s u)) - ((u 3) * (s 1)))
/-- next.v -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 1) + (((u 4) * (c2 s u)) / (u 0)))
/-- next.x -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 4) * (c3 s u)))
/-- next.k_eff -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.F_spring -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (c1 s u)
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-1/2:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (1/2:ℝ)) ∧ ((-50:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (50:ℝ)) ∧ ((1/100:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (100:ℝ)) ∧ ((1:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1000000:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/200:ℝ)) ∧ ((0:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1000:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/10:ℝ)) ∧ ((250:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (700:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((-5000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (5000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ)) ∧ (((1/5:ℝ) * (u 1)) ≤ (c0 s u)) ∧ ((((u 4) ^ 2) * (c0 s u)) ≤ ((1/4:ℝ) * (u 0))) ∧ (((u 4) * (u 3)) ≤ (u 0))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c4 s u), (c3 s u), (c5 s u), (c6 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 7, [
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4072526666666666 (5863) 20,
    .bin .sub 10 13,
    .bin .mul 7 14,
    .bin .sub 12 15,
    .bin .mul 6 16,
    .una .neg 17,
    .bin .mul 0 18,
    .bin .add 11 19,
    .bin .mul 1 8,
    .bin .sub 20 21,
    .bin .mul 9 22,
    .una .rcp 5,
    .bin .mul 23 24,
    .bin .add 1 25,
    .bin .mul 9 26,
    .bin .add 0 27,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfe0000000000000 (-1) 2,
    .bin .sub 30 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 31 32 12 32,
    .bin .sub 12 33,
    .bin .sub 0 29,
    .ite .gt 35 32 32 34,
    .lit 0x4049000000000000 (50) 1,
    .lit 0xc049000000000000 (-50) 1,
    .bin .sub 38 1,
    .ite .gt 39 32 32 36,
    .bin .sub 1 37,
    .ite .gt 41 32 32 40,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 43 5,
    .ite .gt 44 32 32 42,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 5 46,
    .ite .gt 47 32 32 45,
    .bin .sub 12 6,
    .ite .gt 49 32 32 48,
    .lit 0x412e848000000000 (1000000) 1,
    .bin .sub 6 51,
    .ite .gt 52 32 32 50,
    .una .neg 7,
    .ite .gt 54 32 32 53,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 7 56,
    .ite .gt 57 32 32 55,
    .una .neg 8,
    .ite .gt 59 32 32 58,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 8 61,
    .ite .gt 62 32 32 60,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 64 9,
    .ite .gt 65 32 32 63,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 9 67,
    .ite .gt 68 32 32 66,
    .lit 0x406f400000000000 (250) 1,
    .bin .sub 70 10,
    .ite .gt 71 32 32 69,
    .lit 0x4085e00000000000 (700) 1,
    .bin .sub 10 73,
    .ite .gt 74 32 32 72,
    .lit 0x40b3880000000000 (5000) 1,
    .lit 0xc0b3880000000000 (-5000) 1,
    .bin .sub 77 11,
    .ite .gt 78 32 32 75,
    .bin .sub 11 76,
    .ite .gt 80 32 32 79,
    .lit 0x3fc999999999999a (1) 5,
    .bin .mul 6 82,
    .bin .sub 83 17,
    .ite .gt 84 32 32 81,
    .bin .mul 9 9,
    .bin .mul 17 86,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 5 88,
    .bin .sub 87 89,
    .ite .gt 90 32 32 85,
    .bin .mul 8 9,
    .bin .sub 92 5,
    .ite .gt 93 32 32 91,
    .una .abs 0,
    .una .abs 1,
    .bin .add 95 96,
    .una .abs 4,
    .bin .add 97 98,
    .una .abs 5,
    .bin .add 99 100,
    .una .abs 6,
    .bin .add 101 102,
    .una .abs 7,
    .bin .add 103 104,
    .una .abs 8,
    .bin .add 105 106,
    .una .abs 9,
    .bin .add 107 108,
    .una .abs 10,
    .bin .add 109 110,
    .una .abs 11,
    .bin .add 111 112,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 114 113,
    .ite .gt 115 32 12 32,
    .una .neg 4,
    .ite .gt 117 32 32 116,
    .ite .gt 4 32 32 118,
    .ite .gt 119 32 94 32,
    .ite .gt 120 32 28 0,
    .ite .gt 120 32 26 1,
    .ite .gt 120 32 17 2,
    .ite .gt 120 32 19 3,
    .ite .gt 120 32 32 12,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968],
  [121, 122, 123, 124, 125], [⟨.ge, 0, 30⟩, ⟨.le, 0, 29⟩, ⟨.ge, 1, 38⟩, ⟨.le, 1, 37⟩, ⟨.ge, 4, 32⟩, ⟨.le, 4, 32⟩, ⟨.ge, 5, 126⟩, ⟨.le, 5, 46⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 51⟩, ⟨.ge, 7, 32⟩, ⟨.le, 7, 127⟩, ⟨.ge, 8, 32⟩, ⟨.le, 8, 61⟩, ⟨.ge, 9, 128⟩, ⟨.le, 9, 129⟩, ⟨.ge, 10, 70⟩, ⟨.le, 10, 73⟩, ⟨.ge, 11, 77⟩, ⟨.le, 11, 76⟩]⟩

def B0 : List Node := [.lit 0x3ff0000000000000 (1) 1, .lit 0x4072526666666666 (5863) 20, .bin .sub 10 13, .bin .mul 7 14, .bin .sub 12 15, .bin .mul 6 16, .una .neg 17, .bin .mul 0 18, .bin .add 11 19, .bin .mul 1 8, .bin .sub 20 21, .bin .mul 9 22, .una .rcp 5, .bin .mul 23 24, .bin .add 1 25, .bin .mul 9 26, .bin .add 0 27, .lit 0x3fe0000000000000 (1) 2, .lit 0xbfe0000000000000 (-1) 2, .bin .sub 30 0, .lit 0x0000000000000000 (0) 1, .ite .gt 31 32 12 32, .bin .sub 12 33, .bin .sub 0 29, .ite .gt 35 32 32 34]
def B1 : List Node := [.lit 0x4049000000000000 (50) 1, .lit 0xc049000000000000 (-50) 1, .bin .sub 38 1, .ite .gt 39 32 32 36, .bin .sub 1 37, .ite .gt 41 32 32 40, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 43 5, .ite .gt 44 32 32 42, .lit 0x4059000000000000 (100) 1, .bin .sub 5 46, .ite .gt 47 32 32 45, .bin .sub 12 6, .ite .gt 49 32 32 48, .lit 0x412e848000000000 (1000000) 1, .bin .sub 6 51, .ite .gt 52 32 32 50, .una .neg 7, .ite .gt 54 32 32 53, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 7 56, .ite .gt 57 32 32 55, .una .neg 8, .ite .gt 59 32 32 58, .lit 0x408f400000000000 (1000) 1]
def B2 : List Node := [.bin .sub 8 61, .ite .gt 62 32 32 60, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 64 9, .ite .gt 65 32 32 63, .lit 0x3fb999999999999a (1) 10, .bin .sub 9 67, .ite .gt 68 32 32 66, .lit 0x406f400000000000 (250) 1, .bin .sub 70 10, .ite .gt 71 32 32 69, .lit 0x4085e00000000000 (700) 1, .bin .sub 10 73, .ite .gt 74 32 32 72, .lit 0x40b3880000000000 (5000) 1, .lit 0xc0b3880000000000 (-5000) 1, .bin .sub 77 11, .ite .gt 78 32 32 75, .bin .sub 11 76, .ite .gt 80 32 32 79, .lit 0x3fc999999999999a (1) 5, .bin .mul 6 82, .bin .sub 83 17, .ite .gt 84 32 32 81, .bin .mul 9 9]
def B3 : List Node := [.bin .mul 17 86, .lit 0x3fd0000000000000 (1) 4, .bin .mul 5 88, .bin .sub 87 89, .ite .gt 90 32 32 85, .bin .mul 8 9, .bin .sub 92 5, .ite .gt 93 32 32 91, .una .abs 0, .una .abs 1, .bin .add 95 96, .una .abs 4, .bin .add 97 98, .una .abs 5, .bin .add 99 100, .una .abs 6, .bin .add 101 102, .una .abs 7, .bin .add 103 104, .una .abs 8, .bin .add 105 106, .una .abs 9, .bin .add 107 108, .una .abs 10, .bin .add 109 110]
def B4 : List Node := [.una .abs 11, .bin .add 111 112, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 114 113, .ite .gt 115 32 12 32, .una .neg 4, .ite .gt 117 32 32 116, .ite .gt 4 32 32 118, .ite .gt 119 32 94 32, .ite .gt 120 32 28 0, .ite .gt 120 32 26 1, .ite .gt 120 32 17 2, .ite .gt 120 32 19 3, .ite .gt 120 32 32 12, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968]
def T4 : List Node := B4
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 5, f k = s k
  input : ∀ k < 7, f (5 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = (((5863) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 14 = f 10 - f 13 ∧ f 15 = f 7 * f 14 ∧ f 16 = f 12 - f 15 ∧ f 17 = f 6 * f 16 ∧ f 18 = -f 17 ∧ f 19 = f 0 * f 18 ∧ f 20 = f 11 + f 19 ∧ f 21 = f 1 * f 8 ∧ f 22 = f 20 - f 21 ∧ f 23 = f 9 * f 22 ∧ f 24 = (f 5)⁻¹ ∧ f 25 = f 23 * f 24 ∧ f 26 = f 1 + f 25 ∧ f 27 = f 9 * f 26 ∧ f 28 = f 0 + f 27 ∧ f 29 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 30 = (((-1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 31 = f 30 - f 0 ∧ f 32 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 33 = sel (f 32 < f 31) (f 12) (f 32) ∧ f 34 = f 12 - f 33 ∧ f 35 = f 0 - f 29 ∧ f 36 = sel (f 32 < f 35) (f 32) (f 34) ∧ True := (k0 E).1
theorem r12 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r13 (E : Eqs s u f) : f 13 = (((5863) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S0 E).2.1
theorem r14 (E : Eqs s u f) : f 14 = f 10 - f 13 := (S0 E).2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 7 * f 14 := (S0 E).2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 12 - f 15 := (S0 E).2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 6 * f 16 := (S0 E).2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = -f 17 := (S0 E).2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 0 * f 18 := (S0 E).2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 11 + f 19 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 1 * f 8 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 20 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 9 * f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (f 5)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 23 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 1 + f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 9 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 0 + f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = (((-1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 30 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 32 < f 31) (f 12) (f 32) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 12 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 0 - f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 32 < f 35) (f 32) (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 37 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = (((-50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 39 = f 38 - f 1 ∧ f 40 = sel (f 32 < f 39) (f 32) (f 36) ∧ f 41 = f 1 - f 37 ∧ f 42 = sel (f 32 < f 41) (f 32) (f 40) ∧ f 43 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 44 = f 43 - f 5 ∧ f 45 = sel (f 32 < f 44) (f 32) (f 42) ∧ f 46 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 47 = f 5 - f 46 ∧ f 48 = sel (f 32 < f 47) (f 32) (f 45) ∧ f 49 = f 12 - f 6 ∧ f 50 = sel (f 32 < f 49) (f 32) (f 48) ∧ f 51 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 52 = f 6 - f 51 ∧ f 53 = sel (f 32 < f 52) (f 32) (f 50) ∧ f 54 = -f 7 ∧ f 55 = sel (f 32 < f 54) (f 32) (f 53) ∧ f 56 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 57 = f 7 - f 56 ∧ f 58 = sel (f 32 < f 57) (f 32) (f 55) ∧ f 59 = -f 8 ∧ f 60 = sel (f 32 < f 59) (f 32) (f 58) ∧ f 61 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k1 E).1
theorem r37 (E : Eqs s u f) : f 37 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).1
theorem r38 (E : Eqs s u f) : f 38 = (((-50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r39 (E : Eqs s u f) : f 39 = f 38 - f 1 := (S1 E).2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 32 < f 39) (f 32) (f 36) := (S1 E).2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 1 - f 37 := (S1 E).2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 32 < f 41) (f 32) (f 40) := (S1 E).2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 43 - f 5 := (S1 E).2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 32 < f 44) (f 32) (f 42) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 5 - f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 32 < f 47) (f 32) (f 45) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 12 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 32 < f 49) (f 32) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = (((1000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 6 - f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 32 < f 52) (f 32) (f 50) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = -f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 32 < f 54) (f 32) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = f 7 - f 56 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 32 < f 57) (f 32) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = -f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 32 < f 59) (f 32) (f 58) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 62 = f 8 - f 61 ∧ f 63 = sel (f 32 < f 62) (f 32) (f 60) ∧ f 64 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 65 = f 64 - f 9 ∧ f 66 = sel (f 32 < f 65) (f 32) (f 63) ∧ f 67 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 68 = f 9 - f 67 ∧ f 69 = sel (f 32 < f 68) (f 32) (f 66) ∧ f 70 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 71 = f 70 - f 10 ∧ f 72 = sel (f 32 < f 71) (f 32) (f 69) ∧ f 73 = (((700) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 74 = f 10 - f 73 ∧ f 75 = sel (f 32 < f 74) (f 32) (f 72) ∧ f 76 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 77 = (((-5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 78 = f 77 - f 11 ∧ f 79 = sel (f 32 < f 78) (f 32) (f 75) ∧ f 80 = f 11 - f 76 ∧ f 81 = sel (f 32 < f 80) (f 32) (f 79) ∧ f 82 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 83 = f 6 * f 82 ∧ f 84 = f 83 - f 17 ∧ f 85 = sel (f 32 < f 84) (f 32) (f 81) ∧ f 86 = f 9 * f 9 ∧ True := (k2 E).1
theorem r62 (E : Eqs s u f) : f 62 = f 8 - f 61 := (S2 E).1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 32 < f 62) (f 32) (f 60) := (S2 E).2.1
theorem r64 (E : Eqs s u f) : f 64 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 64 - f 9 := (S2 E).2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 32 < f 65) (f 32) (f 63) := (S2 E).2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 9 - f 67 := (S2 E).2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 32 < f 68) (f 32) (f 66) := (S2 E).2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 70 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 32 < f 71) (f 32) (f 69) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = (((700) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 10 - f 73 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 32 < f 74) (f 32) (f 72) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = (((-5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 77 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 32 < f 78) (f 32) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 11 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 32 < f 80) (f 32) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 6 * f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 83 - f 17 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 32 < f 84) (f 32) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 9 * f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 87 = f 17 * f 86 ∧ f 88 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 89 = f 5 * f 88 ∧ f 90 = f 87 - f 89 ∧ f 91 = sel (f 32 < f 90) (f 32) (f 85) ∧ f 92 = f 8 * f 9 ∧ f 93 = f 92 - f 5 ∧ f 94 = sel (f 32 < f 93) (f 32) (f 91) ∧ f 95 = |f 0| ∧ f 96 = |f 1| ∧ f 97 = f 95 + f 96 ∧ f 98 = |f 4| ∧ f 99 = f 97 + f 98 ∧ f 100 = |f 5| ∧ f 101 = f 99 + f 100 ∧ f 102 = |f 6| ∧ f 103 = f 101 + f 102 ∧ f 104 = |f 7| ∧ f 105 = f 103 + f 104 ∧ f 106 = |f 8| ∧ f 107 = f 105 + f 106 ∧ f 108 = |f 9| ∧ f 109 = f 107 + f 108 ∧ f 110 = |f 10| ∧ f 111 = f 109 + f 110 ∧ True := (k3 E).1
theorem r87 (E : Eqs s u f) : f 87 = f 17 * f 86 := (S3 E).1
theorem r88 (E : Eqs s u f) : f 88 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S3 E).2.1
theorem r89 (E : Eqs s u f) : f 89 = f 5 * f 88 := (S3 E).2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 87 - f 89 := (S3 E).2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 32 < f 90) (f 32) (f 85) := (S3 E).2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 8 * f 9 := (S3 E).2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 92 - f 5 := (S3 E).2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 32 < f 93) (f 32) (f 91) := (S3 E).2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = |f 0| := (S3 E).2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = |f 1| := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 95 + f 96 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = |f 4| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 97 + f 98 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = |f 5| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 99 + f 100 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = |f 6| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 101 + f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = |f 7| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 103 + f 104 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = |f 8| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 105 + f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = |f 9| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 107 + f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = |f 10| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 109 + f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 112 = |f 11| ∧ f 113 = f 111 + f 112 ∧ f 114 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 115 = f 114 - f 113 ∧ f 116 = sel (f 32 < f 115) (f 12) (f 32) ∧ f 117 = -f 4 ∧ f 118 = sel (f 32 < f 117) (f 32) (f 116) ∧ f 119 = sel (f 32 < f 4) (f 32) (f 118) ∧ f 120 = sel (f 32 < f 119) (f 94) (f 32) ∧ f 121 = sel (f 32 < f 120) (f 28) (f 0) ∧ f 122 = sel (f 32 < f 120) (f 26) (f 1) ∧ f 123 = sel (f 32 < f 120) (f 17) (f 2) ∧ f 124 = sel (f 32 < f 120) (f 19) (f 3) ∧ f 125 = sel (f 32 < f 120) (f 32) (f 12) ∧ f 126 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 127 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 128 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 129 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ True := a4 E
theorem r112 (E : Eqs s u f) : f 112 = |f 11| := (S4 E).1
theorem r113 (E : Eqs s u f) : f 113 = f 111 + f 112 := (S4 E).2.1
theorem r114 (E : Eqs s u f) : f 114 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 114 - f 113 := (S4 E).2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 32 < f 115) (f 12) (f 32) := (S4 E).2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = -f 4 := (S4 E).2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 32 < f 117) (f 32) (f 116) := (S4 E).2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 32 < f 4) (f 32) (f 118) := (S4 E).2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 32 < f 119) (f 94) (f 32) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 32 < f 120) (f 28) (f 0) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 32 < f 120) (f 26) (f 1) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 32 < f 120) (f 17) (f 2) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 32 < f 120) (f 19) (f 3) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 32 < f 120) (f 32) (f 12) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l10 (E : Eqs s u f) : f 10 = (u 5) := E.input 5 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 6) := E.input 6 (by decide)
theorem n12 (E : Eqs s u f) : f 12 = (1:ℝ) := lit_of (r12 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (5863/20:ℝ) := lit_of (r13 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (1/2:ℝ) := lit_of (r29 E) (by norm_num)
theorem n30 (E : Eqs s u f) : f 30 = (-1/2:ℝ) := lit_of (r30 E) (by norm_num)
theorem n32 (E : Eqs s u f) : f 32 = (0:ℝ) := lit_of (r32 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (50:ℝ) := lit_of (r37 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (-50:ℝ) := lit_of (r38 E) (by norm_num)
theorem n43 (E : Eqs s u f) : f 43 = (1/100:ℝ) := lit_of (r43 E) (by norm_num)
theorem n46 (E : Eqs s u f) : f 46 = (100:ℝ) := lit_of (r46 E) (by norm_num)
theorem n51 (E : Eqs s u f) : f 51 = (1000000:ℝ) := lit_of (r51 E) (by norm_num)
theorem n56 (E : Eqs s u f) : f 56 = (1/200:ℝ) := lit_of (r56 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1000:ℝ) := lit_of (r61 E) (by norm_num)
theorem n64 (E : Eqs s u f) : f 64 = (1/1000000:ℝ) := lit_of (r64 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (1/10:ℝ) := lit_of (r67 E) (by norm_num)
theorem n70 (E : Eqs s u f) : f 70 = (250:ℝ) := lit_of (r70 E) (by norm_num)
theorem n73 (E : Eqs s u f) : f 73 = (700:ℝ) := lit_of (r73 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (5000:ℝ) := lit_of (r76 E) (by norm_num)
theorem n77 (E : Eqs s u f) : f 77 = (-5000:ℝ) := lit_of (r77 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1/5:ℝ) := lit_of (r82 E) (by norm_num)
theorem n88 (E : Eqs s u f) : f 88 = (1/4:ℝ) := lit_of (r88 E) (by norm_num)
theorem n114 (E : Eqs s u f) : f 114 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r114 E) (by norm_num)
theorem n126 (E : Eqs s u f) : f 126 = (5764607523034235/576460752303423488:ℝ) := lit_of (r126 E) (by norm_num)
theorem n127 (E : Eqs s u f) : f 127 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r127 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r128 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (3602879701896397/36028797018963968:ℝ) := lit_of (r129 E) (by norm_num)
def P33 (f : ℕ → ℝ) : Prop := (f 32 < f 31)
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_if (r33 E) (n12 E) (n32 E) Iff.rfl
def P34 (f : ℕ → ℝ) : Prop := ¬P33 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_not (r34 E) (n12 E) (b33 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 35) ∧ P34 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n32 E) (b34 E)
def P40 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 39) ∧ P36 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_and_not (r40 E) Iff.rfl (n32 E) (b36 E)
def P42 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 41) ∧ P40 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n32 E) (b40 E)
def P45 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 44) ∧ P42 f
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_and_not (r45 E) Iff.rfl (n32 E) (b42 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 47) ∧ P45 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n32 E) (b45 E)
def P50 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 49) ∧ P48 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and_not (r50 E) Iff.rfl (n32 E) (b48 E)
def P53 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 52) ∧ P50 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_and_not (r53 E) Iff.rfl (n32 E) (b50 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 54) ∧ P53 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n32 E) (b53 E)
def P58 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 57) ∧ P55 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and_not (r58 E) Iff.rfl (n32 E) (b55 E)
def P60 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 59) ∧ P58 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_and_not (r60 E) Iff.rfl (n32 E) (b58 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 62) ∧ P60 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n32 E) (b60 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 65) ∧ P63 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n32 E) (b63 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 68) ∧ P66 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n32 E) (b66 E)
def P72 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 71) ∧ P69 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and_not (r72 E) Iff.rfl (n32 E) (b69 E)
def P75 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 74) ∧ P72 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n32 E) (b72 E)
def P79 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 78) ∧ P75 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and_not (r79 E) Iff.rfl (n32 E) (b75 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 80) ∧ P79 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n32 E) (b79 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 84) ∧ P81 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n32 E) (b81 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 90) ∧ P85 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n32 E) (b85 E)
def P94 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 93) ∧ P91 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and_not (r94 E) Iff.rfl (n32 E) (b91 E)
def P116 (f : ℕ → ℝ) : Prop := (f 32 < f 115)
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_if (r116 E) (n12 E) (n32 E) Iff.rfl
def P118 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 117) ∧ P116 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and_not (r118 E) Iff.rfl (n32 E) (b116 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 32 < f 4) ∧ P118 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n32 E) (b118 E)
def P120 (f : ℕ → ℝ) : Prop := P119 f ∧ P94 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n32 E) rfl).trans (says_pos (b119 E))) (b94 E) (n32 E)
def P125 (f : ℕ → ℝ) : Prop := ¬P120 f
theorem b125 (E : Eqs s u f) : Says (f 125) (P125 f) := says_unless (r125 E) (n32 E) (n12 E) ((gt_zero (n32 E) rfl).trans (says_pos (b120 E)))
theorem g0 (E : Eqs s u f) : ¬(f 32 < f 31) ↔ ((-1/2:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r31 E) (n30 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 32 < f 35) ↔ ((s 0) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r35 E) (l0 E) (n29 E))))
theorem g2 (E : Eqs s u f) : ¬(f 32 < f 39) ↔ ((-50:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r39 E) (n38 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 32 < f 41) ↔ ((s 1) ≤ (50:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r41 E) (l1 E) (n37 E))))
theorem g4 (E : Eqs s u f) : ¬(f 32 < f 44) ↔ ((1/100:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r44 E) (n43 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 32 < f 47) ↔ ((u 0) ≤ (100:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r47 E) (l5 E) (n46 E))))
theorem g6 (E : Eqs s u f) : ¬(f 32 < f 49) ↔ ((1:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r49 E) (n12 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 32 < f 52) ↔ ((u 1) ≤ (1000000:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r52 E) (l6 E) (n51 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g8 (E : Eqs s u f) : ¬(f 32 < f 54) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r54 E) (l7 E)).trans (e0 (u 2)))))
theorem g9 (E : Eqs s u f) : ¬(f 32 < f 57) ↔ ((u 2) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r57 E) (l7 E) (n56 E))))
theorem g10 (E : Eqs s u f) : ¬(f 32 < f 59) ↔ ((0:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r59 E) (l8 E)).trans (e0 (u 3)))))
theorem g11 (E : Eqs s u f) : ¬(f 32 < f 62) ↔ ((u 3) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r62 E) (l8 E) (n61 E))))
theorem g12 (E : Eqs s u f) : ¬(f 32 < f 65) ↔ ((1/1000000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r65 E) (n64 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 32 < f 68) ↔ ((u 4) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r68 E) (l9 E) (n67 E))))
theorem g14 (E : Eqs s u f) : ¬(f 32 < f 71) ↔ ((250:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r71 E) (n70 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 32 < f 74) ↔ ((u 5) ≤ (700:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r74 E) (l10 E) (n73 E))))
theorem g16 (E : Eqs s u f) : ¬(f 32 < f 78) ↔ ((-5000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r78 E) (n77 E) (l11 E))))
theorem g17 (E : Eqs s u f) : ¬(f 32 < f 80) ↔ ((u 6) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff (sub_of (r80 E) (l11 E) (n76 E))))
theorem g18 (E : Eqs s u f) : ¬(f 32 < f 117) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((neg_of (r117 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g19 (E : Eqs s u f) : ¬(f 32 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
theorem t17 (E : Eqs s u f) : f 17 = (c0 s u) := (mul_of (r17 E) (l6 E) (sub_of (r16 E) (n12 E) (mul_of (r15 E) (l7 E) (sub_of (r14 E) (l10 E) (n13 E)))))
theorem e2 (x0 x1 : ℝ) : ((x0 * (1/5:ℝ)) - x1) = (((1/5:ℝ) * x0) - x1) := by field_identity
theorem g20 (E : Eqs s u f) : ¬(f 32 < f 84) ↔ (((1/5:ℝ) * (u 1)) ≤ (c0 s u)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((sub_of (r84 E) (mul_of (r83 E) (l6 E) (n82 E)) (t17 E)).trans (e2 (u 1) (c0 s u)))))
theorem e3 (x0 x1 x2 : ℝ) : ((x0 * (x1 * x1)) - (x2 * (1/4:ℝ))) = (((x1 ^ 2) * x0) - ((1/4:ℝ) * x2)) := by field_identity
theorem g21 (E : Eqs s u f) : ¬(f 32 < f 90) ↔ ((((u 4) ^ 2) * (c0 s u)) ≤ ((1/4:ℝ) * (u 0))) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((sub_of (r90 E) (mul_of (r87 E) (t17 E) (mul_of (r86 E) (l9 E) (l9 E))) (mul_of (r89 E) (l5 E) (n88 E))).trans (e3 (c0 s u) (u 4) (u 0)))))
theorem e4 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g22 (E : Eqs s u f) : ¬(f 32 < f 93) ↔ (((u 4) * (u 3)) ≤ (u 0)) := ((not_congr (gt_zero (n32 E) rfl)).trans (le_iff ((sub_of (r93 E) (mul_of (r92 E) (l8 E) (l9 E)) (l5 E)).trans (e4 (u 3) (u 4) (u 0)))))
theorem m95 (E : Eqs s u f) (h : Valid s u) : f 95 ≤ (1/2:ℝ) := abs_le_of (r95 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m96 (E : Eqs s u f) (h : Valid s u) : f 96 ≤ (50:ℝ) := abs_le_of (r96 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m97 (E : Eqs s u f) (h : Valid s u) : f 97 ≤ (101/2:ℝ) := add_bound (r97 E) (m95 E h) (m96 E h) (by norm_num)
theorem m98 (E : Eqs s u f) (h : Valid s u) : f 98 ≤ (0:ℝ) := abs_le_of (r98 E) (l4 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m99 (E : Eqs s u f) (h : Valid s u) : f 99 ≤ (101/2:ℝ) := add_bound (r99 E) (m97 E h) (m98 E h) (by norm_num)
theorem m100 (E : Eqs s u f) (h : Valid s u) : f 100 ≤ (100:ℝ) := abs_le_of (r100 E) (l5 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m101 (E : Eqs s u f) (h : Valid s u) : f 101 ≤ (301/2:ℝ) := add_bound (r101 E) (m99 E h) (m100 E h) (by norm_num)
theorem m102 (E : Eqs s u f) (h : Valid s u) : f 102 ≤ (1000000:ℝ) := abs_le_of (r102 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m103 (E : Eqs s u f) (h : Valid s u) : f 103 ≤ (2000301/2:ℝ) := add_bound (r103 E) (m101 E h) (m102 E h) (by norm_num)
theorem m104 (E : Eqs s u f) (h : Valid s u) : f 104 ≤ (1/200:ℝ) := abs_le_of (r104 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m105 (E : Eqs s u f) (h : Valid s u) : f 105 ≤ (200030101/200:ℝ) := add_bound (r105 E) (m103 E h) (m104 E h) (by norm_num)
theorem m106 (E : Eqs s u f) (h : Valid s u) : f 106 ≤ (1000:ℝ) := abs_le_of (r106 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m107 (E : Eqs s u f) (h : Valid s u) : f 107 ≤ (200230101/200:ℝ) := add_bound (r107 E) (m105 E h) (m106 E h) (by norm_num)
theorem m108 (E : Eqs s u f) (h : Valid s u) : f 108 ≤ (1/10:ℝ) := abs_le_of (r108 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m109 (E : Eqs s u f) (h : Valid s u) : f 109 ≤ (200230121/200:ℝ) := add_bound (r109 E) (m107 E h) (m108 E h) (by norm_num)
theorem m110 (E : Eqs s u f) (h : Valid s u) : f 110 ≤ (700:ℝ) := abs_le_of (r110 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m111 (E : Eqs s u f) (h : Valid s u) : f 111 ≤ (200370121/200:ℝ) := add_bound (r111 E) (m109 E h) (m110 E h) (by norm_num)
theorem m112 (E : Eqs s u f) (h : Valid s u) : f 112 ≤ (5000:ℝ) := abs_le_of (r112 E) (l11 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m113 (E : Eqs s u f) (h : Valid s u) : f 113 ≤ (201370121/200:ℝ) := add_bound (r113 E) (m111 E h) (m112 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P120 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q45) (And.intro ((g1 E).1 q44) (And.intro ((g2 E).1 q42) (And.intro ((g3 E).1 q40) (And.intro ((g4 E).1 q38) (And.intro ((g5 E).1 q36) (And.intro ((g6 E).1 q34) ((g7 E).1 q32)))))))) (And.intro (And.intro ((g8 E).1 q30) (And.intro ((g9 E).1 q28) (And.intro ((g10 E).1 q26) (And.intro ((g11 E).1 q24) (And.intro ((g12 E).1 q22) (And.intro ((g13 E).1 q20) (And.intro ((g14 E).1 q18) ((g15 E).1 q16)))))))) (And.intro ((g16 E).1 q14) ((g17 E).1 q12)))) (And.intro ((g18 E).1 q4) (And.intro ((g19 E).1 q2) (And.intro ((g20 E).1 q10) (And.intro ((g21 E).1 q8) ((g22 E).1 q6))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P120 f := by
  have v36 : P36 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v40 : P40 f := And.intro ((g2 E).2 h.1.1.2.2.1) v36
  have v42 : P42 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v40
  have v45 : P45 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v42
  have v48 : P48 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v45
  have v50 : P50 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v48
  have v53 : P53 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v50
  have v55 : P55 f := And.intro ((g8 E).2 h.1.2.1.1) v53
  have v58 : P58 f := And.intro ((g9 E).2 h.1.2.1.2.1) v55
  have v60 : P60 f := And.intro ((g10 E).2 h.1.2.1.2.2.1) v58
  have v63 : P63 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) v60
  have v66 : P66 f := And.intro ((g12 E).2 h.1.2.1.2.2.2.2.1) v63
  have v69 : P69 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) v66
  have v72 : P72 f := And.intro ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1) v69
  have v75 : P75 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) v72
  have v79 : P79 f := And.intro ((g16 E).2 h.1.2.2.1) v75
  have v81 : P81 f := And.intro ((g17 E).2 h.1.2.2.2) v79
  have v85 : P85 f := And.intro ((g20 E).2 h.2.2.2.1) v81
  have v91 : P91 f := And.intro ((g21 E).2 h.2.2.2.2.1) v85
  have v94 : P94 f := And.intro ((g22 E).2 h.2.2.2.2.2) v91
  have v118 : P118 f := And.intro ((g18 E).2 h.2.1) ((gt_zero (n32 E) rfl).2 (fits (r115 E) (n114 E) (m113 E h) (by norm_num)))
  have v119 : P119 f := And.intro ((g19 E).2 h.2.2.1) v118
  have v120 : P120 f := And.intro v119 v94
  exact v120
theorem valid (E : Eqs s u f) : f 32 < f 120 ↔ Valid s u :=
  ((gt_zero (n32 E) rfl).trans (says_pos (b120 E))).trans ⟨back E, forth E⟩
theorem e5 (x0 x1 : ℝ) : (x0 * (-x1)) = ((-x1) * x0) := by field_identity
theorem t19 (E : Eqs s u f) : f 19 = (c1 s u) := ((mul_of (r19 E) (l0 E) (neg_of (r18 E) (t17 E))).trans (e5 (s 0) (c0 s u)))
theorem e6 (x0 x1 x2 x3 : ℝ) : ((x0 + x1) - (x2 * x3)) = ((x0 + x1) - (x3 * x2)) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c2 s u) := ((sub_of (r22 E) (add_of (r20 E) (l11 E) (t19 E)) (mul_of (r21 E) (l1 E) (l8 E))).trans (e6 (u 6) (c1 s u) (s 1) (u 3)))
theorem e7 (x0 x1 x2 x3 : ℝ) : (x0 + ((x1 * x2) * (x3⁻¹))) = (x0 + ((x1 * x2) / x3)) := by field_identity
theorem t26 (E : Eqs s u f) : f 26 = (c3 s u) := ((add_of (r26 E) (l1 E) (mul_of (r25 E) (mul_of (r23 E) (l9 E) (t22 E)) (rcp_of (r24 E) (l5 E)))).trans (e7 (s 1) (u 4) (c2 s u) (u 0)))
theorem t28 (E : Eqs s u f) : f 28 = (c4 s u) := (add_of (r28 E) (l0 E) (mul_of (r27 E) (l9 E) (t26 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 121 = (c4 s u) := (pick_yes (r121 E) (valid E) h).trans (t28 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 121 = (s 0) := (pick_no (r121 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 122 = (c3 s u) := (pick_yes (r122 E) (valid E) h).trans (t26 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 122 = (s 1) := (pick_no (r122 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 123 = (c5 s u) := (pick_yes (r123 E) (valid E) h).trans (t17 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 123 = (s 2) := (pick_no (r123 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 124 = (c6 s u) := (pick_yes (r124 E) (valid E) h).trans (t19 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 124 = (s 3) := (pick_no (r124 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 125 = (0:ℝ) := (pick_yes (r125 E) (valid E) h).trans (n32 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 125 = (1:ℝ) := (pick_no (r125 E) (valid E) h).trans (n12 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1353154099709044358616075587364870680576 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 536866816 k = true → prog.defR s u k := closed_sound (C := 536866816) (K := []) (N := [5]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l5 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.1.2.2.2.2.1))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 28 := dV h 28 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 109) (c := .gt) (a := 120) (b := 32) (x := 28) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 120 (by decide +kernel) (by decide +kernel)) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 26 := dV h 26 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 110) (c := .gt) (a := 120) (b := 32) (x := 26) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 120 (by decide +kernel) (by decide +kernel)) (dU s u 32 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 123 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 124 (by decide +kernel) (by decide +kernel))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 125 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 5 7 4 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 4 then 1 else s j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 5 7 4 Valid next := judged

#print axioms verdict
