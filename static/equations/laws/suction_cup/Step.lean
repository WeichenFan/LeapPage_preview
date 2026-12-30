import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract suction_cup, SHA-256 08bb532ed17792cfc157d8ed57fa7d949cc790b35aa8719f03af80c6c5bfb704. `s j` are the states, `u k` the inputs:
(s 0) p
(s 1) detached
(s 2) F_hold
(s 3) F_margin
(s 4) invalid
(u 0) Vc
(u 1) Ac
(u 2) q_pump
(u 3) q_leak
(u 4) dt
(u 5) ps
(u 6) F_pull
-/

/-- flow_pump -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 2) * ((u 5) - (s 0)))
/-- flow_leak -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 3) * ((101325:ℝ) - (s 0)))
/-- next.p -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 4) * (((c0 s u) + (c1 s u)) / (u 0))))
/-- next.F_hold -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (max (0:ℝ) (((101325:ℝ) - (c2 s u)) * (u 1)))
/-- next.F_margin -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((c3 s u) - (u 6))
/-- next.detached -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (sel ((c3 s u) < (u 6)) (1:ℝ) (s 1))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((100:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (150000:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1:ℝ)) ∧ ((1/10000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/100:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/10:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/10:ℝ)) ∧ ((0:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/10:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1:ℝ)) ∧ ((500:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (101325:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (20000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ)) ∧ (((u 4) * ((u 2) + (u 3))) ≤ (u 0))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c2 s u), (c5 s u), (c3 s u), (c4 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 7, [
    .bin .sub 10 0,
    .bin .mul 7 12,
    .lit 0x40f8bcd000000000 (101325) 1,
    .bin .sub 14 0,
    .bin .mul 8 15,
    .bin .add 13 16,
    .una .rcp 5,
    .bin .mul 17 18,
    .bin .mul 9 19,
    .bin .add 0 20,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 24 0,
    .ite .gt 25 22 23 22,
    .bin .sub 23 26,
    .lit 0x41024f8000000000 (150000) 1,
    .bin .sub 0 28,
    .ite .gt 29 22 22 27,
    .una .neg 1,
    .ite .gt 31 22 23 22,
    .bin .sub 23 32,
    .bin .sub 1 23,
    .ite .gt 34 22 22 33,
    .ite .gt 30 22 35 22,
    .lit 0x3e7ad7f29abcaf48 (1) 10000000,
    .bin .sub 37 5,
    .ite .gt 38 22 23 22,
    .bin .sub 23 39,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 5 41,
    .ite .gt 42 22 22 40,
    .ite .gt 36 22 43 22,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 45 6,
    .ite .gt 46 22 23 22,
    .bin .sub 23 47,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 6 49,
    .ite .gt 50 22 22 48,
    .ite .gt 44 22 51 22,
    .una .neg 7,
    .ite .gt 53 22 23 22,
    .bin .sub 23 54,
    .bin .sub 7 49,
    .ite .gt 56 22 22 55,
    .ite .gt 52 22 57 22,
    .una .neg 8,
    .ite .gt 59 22 23 22,
    .bin .sub 23 60,
    .bin .sub 8 49,
    .ite .gt 62 22 22 61,
    .ite .gt 58 22 63 22,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 65 9,
    .ite .gt 66 22 23 22,
    .bin .sub 23 67,
    .bin .sub 9 23,
    .ite .gt 69 22 22 68,
    .ite .gt 64 22 70 22,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 72 10,
    .ite .gt 73 22 23 22,
    .bin .sub 23 74,
    .bin .sub 10 14,
    .ite .gt 76 22 22 75,
    .ite .gt 71 22 77 22,
    .una .neg 11,
    .ite .gt 79 22 23 22,
    .bin .sub 23 80,
    .lit 0x40d3880000000000 (20000) 1,
    .bin .sub 11 82,
    .ite .gt 83 22 22 81,
    .ite .gt 78 22 84 22,
    .bin .add 7 8,
    .bin .mul 9 86,
    .bin .sub 87 5,
    .ite .gt 88 22 22 85,
    .una .abs 0,
    .una .abs 1,
    .bin .add 90 91,
    .una .abs 4,
    .bin .add 92 93,
    .una .abs 5,
    .bin .add 94 95,
    .una .abs 6,
    .bin .add 96 97,
    .una .abs 7,
    .bin .add 98 99,
    .una .abs 8,
    .bin .add 100 101,
    .una .abs 9,
    .bin .add 102 103,
    .una .abs 10,
    .bin .add 104 105,
    .una .abs 11,
    .bin .add 106 107,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 109 108,
    .ite .gt 110 22 23 22,
    .una .neg 4,
    .ite .gt 112 22 22 111,
    .ite .gt 4 22 22 113,
    .ite .gt 114 22 89 22,
    .ite .gt 115 22 21 0,
    .bin .sub 14 21,
    .bin .mul 6 117,
    .bin .max 118 22,
    .bin .sub 11 119,
    .ite .gt 120 22 23 1,
    .ite .gt 115 22 121 1,
    .ite .gt 115 22 119 2,
    .bin .sub 119 11,
    .ite .gt 115 22 124 3,
    .ite .gt 115 22 22 23,
    .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696],
  [116, 122, 123, 125, 126], [⟨.ge, 0, 24⟩, ⟨.le, 0, 28⟩, ⟨.ge, 1, 22⟩, ⟨.le, 1, 23⟩, ⟨.ge, 4, 22⟩, ⟨.le, 4, 22⟩, ⟨.ge, 5, 127⟩, ⟨.le, 5, 128⟩, ⟨.ge, 6, 129⟩, ⟨.le, 6, 130⟩, ⟨.ge, 7, 22⟩, ⟨.le, 7, 130⟩, ⟨.ge, 8, 22⟩, ⟨.le, 8, 130⟩, ⟨.ge, 9, 131⟩, ⟨.le, 9, 23⟩, ⟨.ge, 10, 72⟩, ⟨.le, 10, 14⟩, ⟨.ge, 11, 22⟩, ⟨.le, 11, 82⟩]⟩

def B0 : List Node := [.bin .sub 10 0, .bin .mul 7 12, .lit 0x40f8bcd000000000 (101325) 1, .bin .sub 14 0, .bin .mul 8 15, .bin .add 13 16, .una .rcp 5, .bin .mul 17 18, .bin .mul 9 19, .bin .add 0 20, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .lit 0x4059000000000000 (100) 1, .bin .sub 24 0, .ite .gt 25 22 23 22, .bin .sub 23 26, .lit 0x41024f8000000000 (150000) 1, .bin .sub 0 28, .ite .gt 29 22 22 27, .una .neg 1, .ite .gt 31 22 23 22, .bin .sub 23 32, .bin .sub 1 23, .ite .gt 34 22 22 33, .ite .gt 30 22 35 22]
def B1 : List Node := [.lit 0x3e7ad7f29abcaf48 (1) 10000000, .bin .sub 37 5, .ite .gt 38 22 23 22, .bin .sub 23 39, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 5 41, .ite .gt 42 22 22 40, .ite .gt 36 22 43 22, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 45 6, .ite .gt 46 22 23 22, .bin .sub 23 47, .lit 0x3fb999999999999a (1) 10, .bin .sub 6 49, .ite .gt 50 22 22 48, .ite .gt 44 22 51 22, .una .neg 7, .ite .gt 53 22 23 22, .bin .sub 23 54, .bin .sub 7 49, .ite .gt 56 22 22 55, .ite .gt 52 22 57 22, .una .neg 8, .ite .gt 59 22 23 22, .bin .sub 23 60]
def B2 : List Node := [.bin .sub 8 49, .ite .gt 62 22 22 61, .ite .gt 58 22 63 22, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 65 9, .ite .gt 66 22 23 22, .bin .sub 23 67, .bin .sub 9 23, .ite .gt 69 22 22 68, .ite .gt 64 22 70 22, .lit 0x407f400000000000 (500) 1, .bin .sub 72 10, .ite .gt 73 22 23 22, .bin .sub 23 74, .bin .sub 10 14, .ite .gt 76 22 22 75, .ite .gt 71 22 77 22, .una .neg 11, .ite .gt 79 22 23 22, .bin .sub 23 80, .lit 0x40d3880000000000 (20000) 1, .bin .sub 11 82, .ite .gt 83 22 22 81, .ite .gt 78 22 84 22, .bin .add 7 8]
def B3 : List Node := [.bin .mul 9 86, .bin .sub 87 5, .ite .gt 88 22 22 85, .una .abs 0, .una .abs 1, .bin .add 90 91, .una .abs 4, .bin .add 92 93, .una .abs 5, .bin .add 94 95, .una .abs 6, .bin .add 96 97, .una .abs 7, .bin .add 98 99, .una .abs 8, .bin .add 100 101, .una .abs 9, .bin .add 102 103, .una .abs 10, .bin .add 104 105, .una .abs 11, .bin .add 106 107, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 109 108, .ite .gt 110 22 23 22]
def B4 : List Node := [.una .neg 4, .ite .gt 112 22 22 111, .ite .gt 4 22 22 113, .ite .gt 114 22 89 22, .ite .gt 115 22 21 0, .bin .sub 14 21, .bin .mul 6 117, .bin .max 118 22, .bin .sub 11 119, .ite .gt 120 22 23 1, .ite .gt 115 22 121 1, .ite .gt 115 22 119 2, .bin .sub 119 11, .ite .gt 115 22 124 3, .ite .gt 115 22 22 23, .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696]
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
theorem S0 (E : Eqs s u f) : f 12 = f 10 - f 0 ∧ f 13 = f 7 * f 12 ∧ f 14 = (((101325) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = f 14 - f 0 ∧ f 16 = f 8 * f 15 ∧ f 17 = f 13 + f 16 ∧ f 18 = (f 5)⁻¹ ∧ f 19 = f 17 * f 18 ∧ f 20 = f 9 * f 19 ∧ f 21 = f 0 + f 20 ∧ f 22 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 24 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 25 = f 24 - f 0 ∧ f 26 = sel (f 22 < f 25) (f 23) (f 22) ∧ f 27 = f 23 - f 26 ∧ f 28 = (((150000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 29 = f 0 - f 28 ∧ f 30 = sel (f 22 < f 29) (f 22) (f 27) ∧ f 31 = -f 1 ∧ f 32 = sel (f 22 < f 31) (f 23) (f 22) ∧ f 33 = f 23 - f 32 ∧ f 34 = f 1 - f 23 ∧ f 35 = sel (f 22 < f 34) (f 22) (f 33) ∧ f 36 = sel (f 22 < f 30) (f 35) (f 22) ∧ True := (k0 E).1
theorem r12 (E : Eqs s u f) : f 12 = f 10 - f 0 := (S0 E).1
theorem r13 (E : Eqs s u f) : f 13 = f 7 * f 12 := (S0 E).2.1
theorem r14 (E : Eqs s u f) : f 14 = (((101325) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 14 - f 0 := (S0 E).2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 8 * f 15 := (S0 E).2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 13 + f 16 := (S0 E).2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = (f 5)⁻¹ := (S0 E).2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 17 * f 18 := (S0 E).2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 9 * f 19 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 0 + f 20 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 24 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = sel (f 22 < f 25) (f 23) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 23 - f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = (((150000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 0 - f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 22 < f 29) (f 22) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = -f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 22 < f 31) (f 23) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 23 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 1 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 22 < f 34) (f 22) (f 33) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 22 < f 30) (f 35) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 37 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ∧ f 38 = f 37 - f 5 ∧ f 39 = sel (f 22 < f 38) (f 23) (f 22) ∧ f 40 = f 23 - f 39 ∧ f 41 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 42 = f 5 - f 41 ∧ f 43 = sel (f 22 < f 42) (f 22) (f 40) ∧ f 44 = sel (f 22 < f 36) (f 43) (f 22) ∧ f 45 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 46 = f 45 - f 6 ∧ f 47 = sel (f 22 < f 46) (f 23) (f 22) ∧ f 48 = f 23 - f 47 ∧ f 49 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 50 = f 6 - f 49 ∧ f 51 = sel (f 22 < f 50) (f 22) (f 48) ∧ f 52 = sel (f 22 < f 44) (f 51) (f 22) ∧ f 53 = -f 7 ∧ f 54 = sel (f 22 < f 53) (f 23) (f 22) ∧ f 55 = f 23 - f 54 ∧ f 56 = f 7 - f 49 ∧ f 57 = sel (f 22 < f 56) (f 22) (f 55) ∧ f 58 = sel (f 22 < f 52) (f 57) (f 22) ∧ f 59 = -f 8 ∧ f 60 = sel (f 22 < f 59) (f 23) (f 22) ∧ f 61 = f 23 - f 60 ∧ True := (k1 E).1
theorem r37 (E : Eqs s u f) : f 37 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) := (S1 E).1
theorem r38 (E : Eqs s u f) : f 38 = f 37 - f 5 := (S1 E).2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 22 < f 38) (f 23) (f 22) := (S1 E).2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 23 - f 39 := (S1 E).2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 5 - f 41 := (S1 E).2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 22 < f 42) (f 22) (f 40) := (S1 E).2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 22 < f 36) (f 43) (f 22) := (S1 E).2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 45 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 22 < f 46) (f 23) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 23 - f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 6 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 22 < f 50) (f 22) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 22 < f 44) (f 51) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = -f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 22 < f 53) (f 23) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 23 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 7 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 22 < f 56) (f 22) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 22 < f 52) (f 57) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = -f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 22 < f 59) (f 23) (f 22) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 23 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 62 = f 8 - f 49 ∧ f 63 = sel (f 22 < f 62) (f 22) (f 61) ∧ f 64 = sel (f 22 < f 58) (f 63) (f 22) ∧ f 65 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 66 = f 65 - f 9 ∧ f 67 = sel (f 22 < f 66) (f 23) (f 22) ∧ f 68 = f 23 - f 67 ∧ f 69 = f 9 - f 23 ∧ f 70 = sel (f 22 < f 69) (f 22) (f 68) ∧ f 71 = sel (f 22 < f 64) (f 70) (f 22) ∧ f 72 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 73 = f 72 - f 10 ∧ f 74 = sel (f 22 < f 73) (f 23) (f 22) ∧ f 75 = f 23 - f 74 ∧ f 76 = f 10 - f 14 ∧ f 77 = sel (f 22 < f 76) (f 22) (f 75) ∧ f 78 = sel (f 22 < f 71) (f 77) (f 22) ∧ f 79 = -f 11 ∧ f 80 = sel (f 22 < f 79) (f 23) (f 22) ∧ f 81 = f 23 - f 80 ∧ f 82 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 83 = f 11 - f 82 ∧ f 84 = sel (f 22 < f 83) (f 22) (f 81) ∧ f 85 = sel (f 22 < f 78) (f 84) (f 22) ∧ f 86 = f 7 + f 8 ∧ True := (k2 E).1
theorem r62 (E : Eqs s u f) : f 62 = f 8 - f 49 := (S2 E).1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 22 < f 62) (f 22) (f 61) := (S2 E).2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 22 < f 58) (f 63) (f 22) := (S2 E).2.2.1
theorem r65 (E : Eqs s u f) : f 65 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 65 - f 9 := (S2 E).2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 22 < f 66) (f 23) (f 22) := (S2 E).2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 23 - f 67 := (S2 E).2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 9 - f 23 := (S2 E).2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 22 < f 69) (f 22) (f 68) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 22 < f 64) (f 70) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 72 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 22 < f 73) (f 23) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 23 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 10 - f 14 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 22 < f 76) (f 22) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 22 < f 71) (f 77) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = -f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 22 < f 79) (f 23) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 23 - f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((20000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 11 - f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 22 < f 83) (f 22) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 22 < f 78) (f 84) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 7 + f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 87 = f 9 * f 86 ∧ f 88 = f 87 - f 5 ∧ f 89 = sel (f 22 < f 88) (f 22) (f 85) ∧ f 90 = |f 0| ∧ f 91 = |f 1| ∧ f 92 = f 90 + f 91 ∧ f 93 = |f 4| ∧ f 94 = f 92 + f 93 ∧ f 95 = |f 5| ∧ f 96 = f 94 + f 95 ∧ f 97 = |f 6| ∧ f 98 = f 96 + f 97 ∧ f 99 = |f 7| ∧ f 100 = f 98 + f 99 ∧ f 101 = |f 8| ∧ f 102 = f 100 + f 101 ∧ f 103 = |f 9| ∧ f 104 = f 102 + f 103 ∧ f 105 = |f 10| ∧ f 106 = f 104 + f 105 ∧ f 107 = |f 11| ∧ f 108 = f 106 + f 107 ∧ f 109 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 110 = f 109 - f 108 ∧ f 111 = sel (f 22 < f 110) (f 23) (f 22) ∧ True := (k3 E).1
theorem r87 (E : Eqs s u f) : f 87 = f 9 * f 86 := (S3 E).1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 5 := (S3 E).2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 22 < f 88) (f 22) (f 85) := (S3 E).2.2.1
theorem r90 (E : Eqs s u f) : f 90 = |f 0| := (S3 E).2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = |f 1| := (S3 E).2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 90 + f 91 := (S3 E).2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = |f 4| := (S3 E).2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 92 + f 93 := (S3 E).2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = |f 5| := (S3 E).2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 94 + f 95 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = |f 6| := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 96 + f 97 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = |f 7| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 98 + f 99 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = |f 8| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 100 + f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = |f 9| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 102 + f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = |f 10| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 104 + f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = |f 11| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = f 106 + f 107 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 109 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 22 < f 110) (f 23) (f 22) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 112 = -f 4 ∧ f 113 = sel (f 22 < f 112) (f 22) (f 111) ∧ f 114 = sel (f 22 < f 4) (f 22) (f 113) ∧ f 115 = sel (f 22 < f 114) (f 89) (f 22) ∧ f 116 = sel (f 22 < f 115) (f 21) (f 0) ∧ f 117 = f 14 - f 21 ∧ f 118 = f 6 * f 117 ∧ f 119 = max (f 118) (f 22) ∧ f 120 = f 11 - f 119 ∧ f 121 = sel (f 22 < f 120) (f 23) (f 1) ∧ f 122 = sel (f 22 < f 115) (f 121) (f 1) ∧ f 123 = sel (f 22 < f 115) (f 119) (f 2) ∧ f 124 = f 119 - f 11 ∧ f 125 = sel (f 22 < f 115) (f 124) (f 3) ∧ f 126 = sel (f 22 < f 115) (f 22) (f 23) ∧ f 127 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) ∧ f 128 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 129 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 130 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 131 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ True := a4 E
theorem r112 (E : Eqs s u f) : f 112 = -f 4 := (S4 E).1
theorem r113 (E : Eqs s u f) : f 113 = sel (f 22 < f 112) (f 22) (f 111) := (S4 E).2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 22 < f 4) (f 22) (f 113) := (S4 E).2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 22 < f 114) (f 89) (f 22) := (S4 E).2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 22 < f 115) (f 21) (f 0) := (S4 E).2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 14 - f 21 := (S4 E).2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 6 * f 117 := (S4 E).2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = max (f 118) (f 22) := (S4 E).2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 11 - f 119 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 22 < f 120) (f 23) (f 1) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 22 < f 115) (f 121) (f 1) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 22 < f 115) (f 119) (f 2) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 119 - f 11 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = sel (f 22 < f 115) (f 124) (f 3) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 22 < f 115) (f 22) (f 23) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem n14 (E : Eqs s u f) : f 14 = (101325:ℝ) := lit_of (r14 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (0:ℝ) := lit_of (r22 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (1:ℝ) := lit_of (r23 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (100:ℝ) := lit_of (r24 E) (by norm_num)
theorem n28 (E : Eqs s u f) : f 28 = (150000:ℝ) := lit_of (r28 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (1/10000000:ℝ) := lit_of (r37 E) (by norm_num)
theorem n41 (E : Eqs s u f) : f 41 = (1/100:ℝ) := lit_of (r41 E) (by norm_num)
theorem n45 (E : Eqs s u f) : f 45 = (1/100000:ℝ) := lit_of (r45 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (1/10:ℝ) := lit_of (r49 E) (by norm_num)
theorem n65 (E : Eqs s u f) : f 65 = (1/1000000:ℝ) := lit_of (r65 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (500:ℝ) := lit_of (r72 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (20000:ℝ) := lit_of (r82 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r109 E) (by norm_num)
theorem n127 (E : Eqs s u f) : f 127 = (944473296573929/9444732965739290427392:ℝ) := lit_of (r127 E) (by norm_num)
theorem n128 (E : Eqs s u f) : f 128 = (5764607523034235/576460752303423488:ℝ) := lit_of (r128 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r129 E) (by norm_num)
theorem n130 (E : Eqs s u f) : f 130 = (3602879701896397/36028797018963968:ℝ) := lit_of (r130 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r131 E) (by norm_num)
def P26 (f : ℕ → ℝ) : Prop := (f 22 < f 25)
theorem b26 (E : Eqs s u f) : Says (f 26) (P26 f) := says_if (r26 E) (n23 E) (n22 E) Iff.rfl
def P27 (f : ℕ → ℝ) : Prop := ¬P26 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_not (r27 E) (n23 E) (b26 E)
def P30 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 29) ∧ P27 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and_not (r30 E) Iff.rfl (n22 E) (b27 E)
def P32 (f : ℕ → ℝ) : Prop := (f 22 < f 31)
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_if (r32 E) (n23 E) (n22 E) Iff.rfl
def P33 (f : ℕ → ℝ) : Prop := ¬P32 f
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_not (r33 E) (n23 E) (b32 E)
def P35 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 34) ∧ P33 f
theorem b35 (E : Eqs s u f) : Says (f 35) (P35 f) := says_and_not (r35 E) Iff.rfl (n22 E) (b33 E)
def P36 (f : ℕ → ℝ) : Prop := P30 f ∧ P35 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and (r36 E) ((gt_zero (n22 E) rfl).trans (says_pos (b30 E))) (b35 E) (n22 E)
def P39 (f : ℕ → ℝ) : Prop := (f 22 < f 38)
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_if (r39 E) (n23 E) (n22 E) Iff.rfl
def P40 (f : ℕ → ℝ) : Prop := ¬P39 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_not (r40 E) (n23 E) (b39 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 42) ∧ P40 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n22 E) (b40 E)
def P44 (f : ℕ → ℝ) : Prop := P36 f ∧ P43 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and (r44 E) ((gt_zero (n22 E) rfl).trans (says_pos (b36 E))) (b43 E) (n22 E)
def P47 (f : ℕ → ℝ) : Prop := (f 22 < f 46)
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_if (r47 E) (n23 E) (n22 E) Iff.rfl
def P48 (f : ℕ → ℝ) : Prop := ¬P47 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_not (r48 E) (n23 E) (b47 E)
def P51 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 50) ∧ P48 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and_not (r51 E) Iff.rfl (n22 E) (b48 E)
def P52 (f : ℕ → ℝ) : Prop := P44 f ∧ P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_and (r52 E) ((gt_zero (n22 E) rfl).trans (says_pos (b44 E))) (b51 E) (n22 E)
def P54 (f : ℕ → ℝ) : Prop := (f 22 < f 53)
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_if (r54 E) (n23 E) (n22 E) Iff.rfl
def P55 (f : ℕ → ℝ) : Prop := ¬P54 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_not (r55 E) (n23 E) (b54 E)
def P57 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 56) ∧ P55 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n22 E) (b55 E)
def P58 (f : ℕ → ℝ) : Prop := P52 f ∧ P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and (r58 E) ((gt_zero (n22 E) rfl).trans (says_pos (b52 E))) (b57 E) (n22 E)
def P60 (f : ℕ → ℝ) : Prop := (f 22 < f 59)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n23 E) (n22 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n23 E) (b60 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 62) ∧ P61 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n22 E) (b61 E)
def P64 (f : ℕ → ℝ) : Prop := P58 f ∧ P63 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and (r64 E) ((gt_zero (n22 E) rfl).trans (says_pos (b58 E))) (b63 E) (n22 E)
def P67 (f : ℕ → ℝ) : Prop := (f 22 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n23 E) (n22 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n23 E) (b67 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 69) ∧ P68 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n22 E) (b68 E)
def P71 (f : ℕ → ℝ) : Prop := P64 f ∧ P70 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and (r71 E) ((gt_zero (n22 E) rfl).trans (says_pos (b64 E))) (b70 E) (n22 E)
def P74 (f : ℕ → ℝ) : Prop := (f 22 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n23 E) (n22 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n23 E) (b74 E)
def P77 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 76) ∧ P75 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and_not (r77 E) Iff.rfl (n22 E) (b75 E)
def P78 (f : ℕ → ℝ) : Prop := P71 f ∧ P77 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and (r78 E) ((gt_zero (n22 E) rfl).trans (says_pos (b71 E))) (b77 E) (n22 E)
def P80 (f : ℕ → ℝ) : Prop := (f 22 < f 79)
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_if (r80 E) (n23 E) (n22 E) Iff.rfl
def P81 (f : ℕ → ℝ) : Prop := ¬P80 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_not (r81 E) (n23 E) (b80 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n22 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := P78 f ∧ P84 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and (r85 E) ((gt_zero (n22 E) rfl).trans (says_pos (b78 E))) (b84 E) (n22 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 88) ∧ P85 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n22 E) (b85 E)
def P111 (f : ℕ → ℝ) : Prop := (f 22 < f 110)
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_if (r111 E) (n23 E) (n22 E) Iff.rfl
def P113 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 112) ∧ P111 f
theorem b113 (E : Eqs s u f) : Says (f 113) (P113 f) := says_and_not (r113 E) Iff.rfl (n22 E) (b111 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 22 < f 4) ∧ P113 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n22 E) (b113 E)
def P115 (f : ℕ → ℝ) : Prop := P114 f ∧ P89 f
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_and (r115 E) ((gt_zero (n22 E) rfl).trans (says_pos (b114 E))) (b89 E) (n22 E)
def P126 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_unless (r126 E) (n22 E) (n23 E) ((gt_zero (n22 E) rfl).trans (says_pos (b115 E)))
theorem g0 (E : Eqs s u f) : ¬(f 22 < f 25) ↔ ((100:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r25 E) (n24 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 22 < f 29) ↔ ((s 0) ≤ (150000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r29 E) (l0 E) (n28 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g2 (E : Eqs s u f) : ¬(f 22 < f 31) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r31 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 22 < f 34) ↔ ((s 1) ≤ (1:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r34 E) (l1 E) (n23 E))))
theorem g4 (E : Eqs s u f) : ¬(f 22 < f 38) ↔ ((1/10000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r38 E) (n37 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 22 < f 42) ↔ ((u 0) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r42 E) (l5 E) (n41 E))))
theorem g6 (E : Eqs s u f) : ¬(f 22 < f 46) ↔ ((1/100000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r46 E) (n45 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 22 < f 50) ↔ ((u 1) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r50 E) (l6 E) (n49 E))))
theorem g8 (E : Eqs s u f) : ¬(f 22 < f 53) ↔ ((0:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r53 E) (l7 E)).trans (e0 (u 2)))))
theorem g9 (E : Eqs s u f) : ¬(f 22 < f 56) ↔ ((u 2) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r56 E) (l7 E) (n49 E))))
theorem g10 (E : Eqs s u f) : ¬(f 22 < f 59) ↔ ((0:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r59 E) (l8 E)).trans (e0 (u 3)))))
theorem g11 (E : Eqs s u f) : ¬(f 22 < f 62) ↔ ((u 3) ≤ (1/10:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r62 E) (l8 E) (n49 E))))
theorem g12 (E : Eqs s u f) : ¬(f 22 < f 66) ↔ ((1/1000000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r66 E) (n65 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 22 < f 69) ↔ ((u 4) ≤ (1:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r69 E) (l9 E) (n23 E))))
theorem g14 (E : Eqs s u f) : ¬(f 22 < f 73) ↔ ((500:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r73 E) (n72 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 22 < f 76) ↔ ((u 5) ≤ (101325:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r76 E) (l10 E) (n14 E))))
theorem g16 (E : Eqs s u f) : ¬(f 22 < f 79) ↔ ((0:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r79 E) (l11 E)).trans (e0 (u 6)))))
theorem g17 (E : Eqs s u f) : ¬(f 22 < f 83) ↔ ((u 6) ≤ (20000:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r83 E) (l11 E) (n82 E))))
theorem g18 (E : Eqs s u f) : ¬(f 22 < f 112) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((neg_of (r112 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g19 (E : Eqs s u f) : ¬(f 22 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
theorem g20 (E : Eqs s u f) : ¬(f 22 < f 88) ↔ (((u 4) * ((u 2) + (u 3))) ≤ (u 0)) := ((not_congr (gt_zero (n22 E) rfl)).trans (le_iff (sub_of (r88 E) (mul_of (r87 E) (l9 E) (add_of (r86 E) (l7 E) (l8 E))) (l5 E))))
theorem m90 (E : Eqs s u f) (h : Valid s u) : f 90 ≤ (150000:ℝ) := abs_le_of (r90 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m91 (E : Eqs s u f) (h : Valid s u) : f 91 ≤ (1:ℝ) := abs_le_of (r91 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m92 (E : Eqs s u f) (h : Valid s u) : f 92 ≤ (150001:ℝ) := add_bound (r92 E) (m90 E h) (m91 E h) (by norm_num)
theorem m93 (E : Eqs s u f) (h : Valid s u) : f 93 ≤ (0:ℝ) := abs_le_of (r93 E) (l4 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m94 (E : Eqs s u f) (h : Valid s u) : f 94 ≤ (150001:ℝ) := add_bound (r94 E) (m92 E h) (m93 E h) (by norm_num)
theorem m95 (E : Eqs s u f) (h : Valid s u) : f 95 ≤ (1/100:ℝ) := abs_le_of (r95 E) (l5 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m96 (E : Eqs s u f) (h : Valid s u) : f 96 ≤ (15000101/100:ℝ) := add_bound (r96 E) (m94 E h) (m95 E h) (by norm_num)
theorem m97 (E : Eqs s u f) (h : Valid s u) : f 97 ≤ (1/10:ℝ) := abs_le_of (r97 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m98 (E : Eqs s u f) (h : Valid s u) : f 98 ≤ (15000111/100:ℝ) := add_bound (r98 E) (m96 E h) (m97 E h) (by norm_num)
theorem m99 (E : Eqs s u f) (h : Valid s u) : f 99 ≤ (1/10:ℝ) := abs_le_of (r99 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m100 (E : Eqs s u f) (h : Valid s u) : f 100 ≤ (15000121/100:ℝ) := add_bound (r100 E) (m98 E h) (m99 E h) (by norm_num)
theorem m101 (E : Eqs s u f) (h : Valid s u) : f 101 ≤ (1/10:ℝ) := abs_le_of (r101 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m102 (E : Eqs s u f) (h : Valid s u) : f 102 ≤ (15000131/100:ℝ) := add_bound (r102 E) (m100 E h) (m101 E h) (by norm_num)
theorem m103 (E : Eqs s u f) (h : Valid s u) : f 103 ≤ (1:ℝ) := abs_le_of (r103 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m104 (E : Eqs s u f) (h : Valid s u) : f 104 ≤ (15000231/100:ℝ) := add_bound (r104 E) (m102 E h) (m103 E h) (by norm_num)
theorem m105 (E : Eqs s u f) (h : Valid s u) : f 105 ≤ (101325:ℝ) := abs_le_of (r105 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m106 (E : Eqs s u f) (h : Valid s u) : f 106 ≤ (25132731/100:ℝ) := add_bound (r106 E) (m104 E h) (m105 E h) (by norm_num)
theorem m107 (E : Eqs s u f) (h : Valid s u) : f 107 ≤ (20000:ℝ) := abs_le_of (r107 E) (l11 E) h.1.2.2.1 h.1.2.2.2 (by norm_num) (by norm_num)
theorem m108 (E : Eqs s u f) (h : Valid s u) : f 108 ≤ (27132731/100:ℝ) := add_bound (r108 E) (m106 E h) (m107 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P115 f) : Valid s u := by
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
  have q26 := q23.1
  have q27 := q23.2
  have q28 := q21.1
  have q29 := q21.2
  have q30 := q19.1
  have q31 := q19.2
  have q32 := q17.1
  have q33 := q17.2
  have q34 := q15.1
  have q35 := q15.2
  have q36 := q13.1
  have q37 := q13.2
  have q38 := q11.1
  have q39 := q11.2
  have q40 := q9.1
  have q41 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q25) (And.intro ((g1 E).1 q24) (And.intro ((g2 E).1 q27) (And.intro ((g3 E).1 q26) (And.intro ((g4 E).1 q29) (And.intro ((g5 E).1 q28) (And.intro ((g6 E).1 q31) ((g7 E).1 q30)))))))) (And.intro (And.intro ((g8 E).1 q33) (And.intro ((g9 E).1 q32) (And.intro ((g10 E).1 q35) (And.intro ((g11 E).1 q34) (And.intro ((g12 E).1 q37) (And.intro ((g13 E).1 q36) (And.intro ((g14 E).1 q39) ((g15 E).1 q38)))))))) (And.intro ((g16 E).1 q41) ((g17 E).1 q40)))) (And.intro ((g18 E).1 q4) (And.intro ((g19 E).1 q2) ((g20 E).1 q6))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P115 f := by
  have v30 : P30 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v35 : P35 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v36 : P36 f := And.intro v30 v35
  have v43 : P43 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v44 : P44 f := And.intro v36 v43
  have v51 : P51 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v52 : P52 f := And.intro v44 v51
  have v57 : P57 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v58 : P58 f := And.intro v52 v57
  have v63 : P63 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v64 : P64 f := And.intro v58 v63
  have v70 : P70 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v71 : P71 f := And.intro v64 v70
  have v77 : P77 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v78 : P78 f := And.intro v71 v77
  have v84 : P84 f := And.intro ((g17 E).2 h.1.2.2.2) ((g16 E).2 h.1.2.2.1)
  have v85 : P85 f := And.intro v78 v84
  have v89 : P89 f := And.intro ((g20 E).2 h.2.2.2) v85
  have v113 : P113 f := And.intro ((g18 E).2 h.2.1) ((gt_zero (n22 E) rfl).2 (fits (r110 E) (n109 E) (m108 E h) (by norm_num)))
  have v114 : P114 f := And.intro ((g19 E).2 h.2.2.1) v113
  have v115 : P115 f := And.intro v114 v89
  exact v115
theorem valid (E : Eqs s u f) : f 22 < f 115 ↔ Valid s u :=
  ((gt_zero (n22 E) rfl).trans (says_pos (b115 E))).trans ⟨back E, forth E⟩
theorem t13 (E : Eqs s u f) : f 13 = (c0 s u) := (mul_of (r13 E) (l7 E) (sub_of (r12 E) (l10 E) (l0 E)))
theorem t16 (E : Eqs s u f) : f 16 = (c1 s u) := (mul_of (r16 E) (l8 E) (sub_of (r15 E) (n14 E) (l0 E)))
theorem e2 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2 + x3) * (x4⁻¹)))) = (x0 + (x1 * ((x2 + x3) / x4))) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c2 s u) := ((add_of (r21 E) (l0 E) (mul_of (r20 E) (l9 E) (mul_of (r19 E) (add_of (r17 E) (t13 E) (t16 E)) (rcp_of (r18 E) (l5 E))))).trans (e2 (s 0) (u 4) (c0 s u) (c1 s u) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 116 = (c2 s u) := (pick_yes (r116 E) (valid E) h).trans (t21 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 116 = (s 0) := (pick_no (r116 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 : ℝ) : (x0 * ((101325:ℝ) - x1)) = (((101325:ℝ) - x1) * x0) := by field_identity
theorem t119 (E : Eqs s u f) : f 119 = (c3 s u) := ((max_of (r119 E) ((mul_of (r118 E) (l6 E) (sub_of (r117 E) (n14 E) (t21 E))).trans (e3 (u 1) (c2 s u))) (n22 E)).trans (max_comm _ _))
theorem t121 (E : Eqs s u f) : f 121 = (c5 s u) := (ite_of (r121 E) ((gt_zero (n22 E) rfl).trans (lt_iff (sub_of (r120 E) (l11 E) (t119 E)))) (n23 E) (l1 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 122 = (c5 s u) := (pick_yes (r122 E) (valid E) h).trans (t121 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 122 = (s 1) := (pick_no (r122 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 123 = (c3 s u) := (pick_yes (r123 E) (valid E) h).trans (t119 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 123 = (s 2) := (pick_no (r123 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t124 (E : Eqs s u f) : f 124 = (c4 s u) := (sub_of (r124 E) (t119 E) (l11 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 125 = (c4 s u) := (pick_yes (r125 E) (valid E) h).trans (t124 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 125 = (s 3) := (pick_no (r125 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 126 = (0:ℝ) := (pick_yes (r126 E) (valid E) h).trans (n22 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 126 = (1:ℝ) := (pick_no (r126 E) (valid E) h).trans (n23 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 5359530355754517356790206554991612915712 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 26418406416225202973963165323088621568 k = true → prog.defR s u k := closed_sound (C := 26418406416225202973963165323088621568) (K := []) (N := [5]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l5 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) h.1.1.2.2.2.2.1))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 21 := dV h 21 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 104) (c := .gt) (a := 115) (b := 22) (x := 21) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 115 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 121 := dV h 121 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 110) (c := .gt) (a := 115) (b := 22) (x := 121) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 115 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 119 := dV h 119 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 111) (c := .gt) (a := 115) (b := 22) (x := 119) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 115 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 124 := dV h 124 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 113) (c := .gt) (a := 115) (b := 22) (x := 124) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 115 (by decide +kernel) (by decide +kernel)) (dU s u 22 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 126 (by decide +kernel) (by decide +kernel))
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
