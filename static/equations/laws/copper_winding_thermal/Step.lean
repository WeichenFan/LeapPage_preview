import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract copper_winding_thermal, SHA-256 33a11fb4b08bedf1820436a57a226fc9de6eb9cf78d70b8d0b6685fd4050ad78. `s j` are the states, `u k` the inputs:
(s 0) T
(s 1) R_elec
(s 2) P_joule
(s 3) Q_cool
(s 4) invalid
(u 0) C_th
(u 1) G_th
(u 2) Ta
(u 3) R0
(u 4) alpha_Cu
(u 5) dt
(u 6) I
-/

/-- R_w -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 3) * ((1:ℝ) + ((u 4) * ((s 0) - (5863/20:ℝ)))))
/-- P_j -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 6) ^ 2) * (c0 s u))
/-- Q_c -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((s 0) - (u 2)))
/-- next.T -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 5) * (((c1 s u) - (c2 s u)) / (u 0))))
/-- next.R_elec -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (c0 s u)
/-- next.P_joule -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- next.Q_cool -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (c2 s u)
def Ranges0 (s u : ℕ → ℝ) : Prop := ((200:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (550:ℝ)) ∧ ((1/2:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (100000:ℝ)) ∧ ((1/100:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (5000:ℝ)) ∧ ((200:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (450:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (500:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (3/500:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (100:ℝ)) ∧ ((-200:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (200:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ)) ∧ (((u 5) * (u 1)) ≤ (u 0)) ∧ ((((u 4) * (u 3)) * ((u 6) ^ 2)) < (u 1))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c3 s u), (c4 s u), (c5 s u), (c6 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 7, [
    .bin .mul 11 11,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4072526666666666 (5863) 20,
    .bin .sub 0 14,
    .bin .mul 9 15,
    .bin .add 13 16,
    .bin .mul 8 17,
    .bin .mul 12 18,
    .bin .sub 0 7,
    .bin .mul 6 20,
    .bin .sub 19 21,
    .una .rcp 5,
    .bin .mul 22 23,
    .bin .mul 10 24,
    .bin .add 0 25,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 27 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 28 29 13 29,
    .bin .sub 13 30,
    .lit 0x4081300000000000 (550) 1,
    .bin .sub 0 32,
    .ite .gt 33 29 29 31,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 35 5,
    .ite .gt 36 29 29 34,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 5 38,
    .ite .gt 39 29 29 37,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 41 6,
    .ite .gt 42 29 29 40,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 6 44,
    .ite .gt 45 29 29 43,
    .bin .sub 27 7,
    .ite .gt 47 29 29 46,
    .lit 0x407c200000000000 (450) 1,
    .bin .sub 7 49,
    .ite .gt 50 29 29 48,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 52 8,
    .ite .gt 53 29 29 51,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 8 55,
    .ite .gt 56 29 29 54,
    .bin .sub 52 9,
    .ite .gt 58 29 29 57,
    .lit 0x3f789374bc6a7efa (3) 500,
    .bin .sub 9 60,
    .ite .gt 61 29 29 59,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 63 10,
    .ite .gt 64 29 29 62,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 10 66,
    .ite .gt 67 29 29 65,
    .lit 0xc069000000000000 (-200) 1,
    .bin .sub 69 11,
    .ite .gt 70 29 29 68,
    .bin .sub 11 27,
    .ite .gt 72 29 29 71,
    .bin .mul 6 10,
    .bin .sub 74 5,
    .ite .gt 75 29 29 73,
    .bin .mul 8 9,
    .bin .mul 12 77,
    .bin .sub 6 78,
    .ite .gt 79 29 76 29,
    .una .abs 0,
    .una .abs 4,
    .bin .add 81 82,
    .una .abs 5,
    .bin .add 83 84,
    .una .abs 6,
    .bin .add 85 86,
    .una .abs 7,
    .bin .add 87 88,
    .una .abs 8,
    .bin .add 89 90,
    .una .abs 9,
    .bin .add 91 92,
    .una .abs 10,
    .bin .add 93 94,
    .una .abs 11,
    .bin .add 95 96,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 98 97,
    .ite .gt 99 29 13 29,
    .una .neg 4,
    .ite .gt 101 29 29 100,
    .ite .gt 4 29 29 102,
    .ite .gt 103 29 80 29,
    .ite .gt 104 29 26 0,
    .ite .gt 104 29 18 1,
    .ite .gt 104 29 19 2,
    .ite .gt 104 29 21 3,
    .ite .gt 104 29 29 13,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f789374bc6a7efa (3458764513820541) 576460752303423488,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464],
  [105, 106, 107, 108, 109], [⟨.ge, 0, 27⟩, ⟨.le, 0, 32⟩, ⟨.ge, 4, 29⟩, ⟨.le, 4, 29⟩, ⟨.ge, 5, 35⟩, ⟨.le, 5, 38⟩, ⟨.ge, 6, 110⟩, ⟨.le, 6, 44⟩, ⟨.ge, 7, 27⟩, ⟨.le, 7, 49⟩, ⟨.ge, 8, 111⟩, ⟨.le, 8, 55⟩, ⟨.ge, 9, 111⟩, ⟨.le, 9, 112⟩, ⟨.ge, 10, 113⟩, ⟨.le, 10, 66⟩, ⟨.ge, 11, 69⟩, ⟨.le, 11, 27⟩]⟩

def B0 : List Node := [.bin .mul 11 11, .lit 0x3ff0000000000000 (1) 1, .lit 0x4072526666666666 (5863) 20, .bin .sub 0 14, .bin .mul 9 15, .bin .add 13 16, .bin .mul 8 17, .bin .mul 12 18, .bin .sub 0 7, .bin .mul 6 20, .bin .sub 19 21, .una .rcp 5, .bin .mul 22 23, .bin .mul 10 24, .bin .add 0 25, .lit 0x4069000000000000 (200) 1, .bin .sub 27 0, .lit 0x0000000000000000 (0) 1, .ite .gt 28 29 13 29, .bin .sub 13 30, .lit 0x4081300000000000 (550) 1, .bin .sub 0 32, .ite .gt 33 29 29 31, .lit 0x3fe0000000000000 (1) 2, .bin .sub 35 5]
def B1 : List Node := [.ite .gt 36 29 29 34, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 5 38, .ite .gt 39 29 29 37, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 41 6, .ite .gt 42 29 29 40, .lit 0x40b3880000000000 (5000) 1, .bin .sub 6 44, .ite .gt 45 29 29 43, .bin .sub 27 7, .ite .gt 47 29 29 46, .lit 0x407c200000000000 (450) 1, .bin .sub 7 49, .ite .gt 50 29 29 48, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 52 8, .ite .gt 53 29 29 51, .lit 0x407f400000000000 (500) 1, .bin .sub 8 55, .ite .gt 56 29 29 54, .bin .sub 52 9, .ite .gt 58 29 29 57, .lit 0x3f789374bc6a7efa (3) 500, .bin .sub 9 60]
def B2 : List Node := [.ite .gt 61 29 29 59, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 63 10, .ite .gt 64 29 29 62, .lit 0x4059000000000000 (100) 1, .bin .sub 10 66, .ite .gt 67 29 29 65, .lit 0xc069000000000000 (-200) 1, .bin .sub 69 11, .ite .gt 70 29 29 68, .bin .sub 11 27, .ite .gt 72 29 29 71, .bin .mul 6 10, .bin .sub 74 5, .ite .gt 75 29 29 73, .bin .mul 8 9, .bin .mul 12 77, .bin .sub 6 78, .ite .gt 79 29 76 29, .una .abs 0, .una .abs 4, .bin .add 81 82, .una .abs 5, .bin .add 83 84, .una .abs 6]
def B3 : List Node := [.bin .add 85 86, .una .abs 7, .bin .add 87 88, .una .abs 8, .bin .add 89 90, .una .abs 9, .bin .add 91 92, .una .abs 10, .bin .add 93 94, .una .abs 11, .bin .add 95 96, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 98 97, .ite .gt 99 29 13 29, .una .neg 4, .ite .gt 101 29 29 100, .ite .gt 4 29 29 102, .ite .gt 103 29 80 29, .ite .gt 104 29 26 0, .ite .gt 104 29 18 1, .ite .gt 104 29 19 2, .ite .gt 104 29 21 3, .ite .gt 104 29 29 13, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976]
def B4 : List Node := [.lit 0x3f789374bc6a7efa (3458764513820541) 576460752303423488, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464]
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
theorem S0 (E : Eqs s u f) : f 12 = f 11 * f 11 ∧ f 13 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 14 = (((5863) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 15 = f 0 - f 14 ∧ f 16 = f 9 * f 15 ∧ f 17 = f 13 + f 16 ∧ f 18 = f 8 * f 17 ∧ f 19 = f 12 * f 18 ∧ f 20 = f 0 - f 7 ∧ f 21 = f 6 * f 20 ∧ f 22 = f 19 - f 21 ∧ f 23 = (f 5)⁻¹ ∧ f 24 = f 22 * f 23 ∧ f 25 = f 10 * f 24 ∧ f 26 = f 0 + f 25 ∧ f 27 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 28 = f 27 - f 0 ∧ f 29 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 30 = sel (f 29 < f 28) (f 13) (f 29) ∧ f 31 = f 13 - f 30 ∧ f 32 = (((550) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 33 = f 0 - f 32 ∧ f 34 = sel (f 29 < f 33) (f 29) (f 31) ∧ f 35 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 36 = f 35 - f 5 ∧ True := (k0 E).1
theorem r12 (E : Eqs s u f) : f 12 = f 11 * f 11 := (S0 E).1
theorem r13 (E : Eqs s u f) : f 13 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.1
theorem r14 (E : Eqs s u f) : f 14 = (((5863) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 0 - f 14 := (S0 E).2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 9 * f 15 := (S0 E).2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 13 + f 16 := (S0 E).2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 8 * f 17 := (S0 E).2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 12 * f 18 := (S0 E).2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 0 - f 7 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 6 * f 20 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 19 - f 21 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (f 5)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 22 * f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 10 * f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 0 + f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 27 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 29 < f 28) (f 13) (f 29) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 13 - f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (((550) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 0 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = sel (f 29 < f 33) (f 29) (f 31) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 35 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 37 = sel (f 29 < f 36) (f 29) (f 34) ∧ f 38 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 39 = f 5 - f 38 ∧ f 40 = sel (f 29 < f 39) (f 29) (f 37) ∧ f 41 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 42 = f 41 - f 6 ∧ f 43 = sel (f 29 < f 42) (f 29) (f 40) ∧ f 44 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = f 6 - f 44 ∧ f 46 = sel (f 29 < f 45) (f 29) (f 43) ∧ f 47 = f 27 - f 7 ∧ f 48 = sel (f 29 < f 47) (f 29) (f 46) ∧ f 49 = (((450) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = f 7 - f 49 ∧ f 51 = sel (f 29 < f 50) (f 29) (f 48) ∧ f 52 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 53 = f 52 - f 8 ∧ f 54 = sel (f 29 < f 53) (f 29) (f 51) ∧ f 55 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 56 = f 8 - f 55 ∧ f 57 = sel (f 29 < f 56) (f 29) (f 54) ∧ f 58 = f 52 - f 9 ∧ f 59 = sel (f 29 < f 58) (f 29) (f 57) ∧ f 60 = (((3) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) ∧ f 61 = f 9 - f 60 ∧ True := (k1 E).1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 29 < f 36) (f 29) (f 34) := (S1 E).1
theorem r38 (E : Eqs s u f) : f 38 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r39 (E : Eqs s u f) : f 39 = f 5 - f 38 := (S1 E).2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 29 < f 39) (f 29) (f 37) := (S1 E).2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 41 - f 6 := (S1 E).2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 29 < f 42) (f 29) (f 40) := (S1 E).2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 6 - f 44 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 29 < f 45) (f 29) (f 43) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 27 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 29 < f 47) (f 29) (f 46) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((450) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 7 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 29 < f 50) (f 29) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 52 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = sel (f 29 < f 53) (f 29) (f 51) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 8 - f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 29 < f 56) (f 29) (f 54) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 52 - f 9 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = sel (f 29 < f 58) (f 29) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = (((3) : ℤ) : ℝ) / ((500 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 9 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 62 = sel (f 29 < f 61) (f 29) (f 59) ∧ f 63 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 64 = f 63 - f 10 ∧ f 65 = sel (f 29 < f 64) (f 29) (f 62) ∧ f 66 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 67 = f 10 - f 66 ∧ f 68 = sel (f 29 < f 67) (f 29) (f 65) ∧ f 69 = (((-200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 70 = f 69 - f 11 ∧ f 71 = sel (f 29 < f 70) (f 29) (f 68) ∧ f 72 = f 11 - f 27 ∧ f 73 = sel (f 29 < f 72) (f 29) (f 71) ∧ f 74 = f 6 * f 10 ∧ f 75 = f 74 - f 5 ∧ f 76 = sel (f 29 < f 75) (f 29) (f 73) ∧ f 77 = f 8 * f 9 ∧ f 78 = f 12 * f 77 ∧ f 79 = f 6 - f 78 ∧ f 80 = sel (f 29 < f 79) (f 76) (f 29) ∧ f 81 = |f 0| ∧ f 82 = |f 4| ∧ f 83 = f 81 + f 82 ∧ f 84 = |f 5| ∧ f 85 = f 83 + f 84 ∧ f 86 = |f 6| ∧ True := (k2 E).1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 29 < f 61) (f 29) (f 59) := (S2 E).1
theorem r63 (E : Eqs s u f) : f 63 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S2 E).2.1
theorem r64 (E : Eqs s u f) : f 64 = f 63 - f 10 := (S2 E).2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 29 < f 64) (f 29) (f 62) := (S2 E).2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 10 - f 66 := (S2 E).2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 29 < f 67) (f 29) (f 65) := (S2 E).2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = (((-200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 69 - f 11 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 29 < f 70) (f 29) (f 68) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 11 - f 27 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 29 < f 72) (f 29) (f 71) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 6 * f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 74 - f 5 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 29 < f 75) (f 29) (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 8 * f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 12 * f 77 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 6 - f 78 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = sel (f 29 < f 79) (f 76) (f 29) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = |f 0| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = |f 4| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 81 + f 82 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = |f 5| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 83 + f 84 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = |f 6| := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 87 = f 85 + f 86 ∧ f 88 = |f 7| ∧ f 89 = f 87 + f 88 ∧ f 90 = |f 8| ∧ f 91 = f 89 + f 90 ∧ f 92 = |f 9| ∧ f 93 = f 91 + f 92 ∧ f 94 = |f 10| ∧ f 95 = f 93 + f 94 ∧ f 96 = |f 11| ∧ f 97 = f 95 + f 96 ∧ f 98 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 99 = f 98 - f 97 ∧ f 100 = sel (f 29 < f 99) (f 13) (f 29) ∧ f 101 = -f 4 ∧ f 102 = sel (f 29 < f 101) (f 29) (f 100) ∧ f 103 = sel (f 29 < f 4) (f 29) (f 102) ∧ f 104 = sel (f 29 < f 103) (f 80) (f 29) ∧ f 105 = sel (f 29 < f 104) (f 26) (f 0) ∧ f 106 = sel (f 29 < f 104) (f 18) (f 1) ∧ f 107 = sel (f 29 < f 104) (f 19) (f 2) ∧ f 108 = sel (f 29 < f 104) (f 21) (f 3) ∧ f 109 = sel (f 29 < f 104) (f 29) (f 13) ∧ f 110 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 111 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ True := (k3 E).1
theorem r87 (E : Eqs s u f) : f 87 = f 85 + f 86 := (S3 E).1
theorem r88 (E : Eqs s u f) : f 88 = |f 7| := (S3 E).2.1
theorem r89 (E : Eqs s u f) : f 89 = f 87 + f 88 := (S3 E).2.2.1
theorem r90 (E : Eqs s u f) : f 90 = |f 8| := (S3 E).2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 89 + f 90 := (S3 E).2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = |f 9| := (S3 E).2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 91 + f 92 := (S3 E).2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = |f 10| := (S3 E).2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 93 + f 94 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = |f 11| := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 95 + f 96 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 98 - f 97 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 29 < f 99) (f 13) (f 29) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = -f 4 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 29 < f 101) (f 29) (f 100) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = sel (f 29 < f 4) (f 29) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 29 < f 103) (f 80) (f 29) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 29 < f 104) (f 26) (f 0) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 29 < f 104) (f 18) (f 1) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 29 < f 104) (f 19) (f 2) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 29 < f 104) (f 21) (f 3) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = sel (f 29 < f 104) (f 29) (f 13) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 112 = (((3458764513820541) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 113 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ True := a4 E
theorem r112 (E : Eqs s u f) : f 112 = (((3458764513820541) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S4 E).1
theorem r113 (E : Eqs s u f) : f 113 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S4 E).2.1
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
theorem n13 (E : Eqs s u f) : f 13 = (1:ℝ) := lit_of (r13 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (5863/20:ℝ) := lit_of (r14 E) (by norm_num)
theorem n27 (E : Eqs s u f) : f 27 = (200:ℝ) := lit_of (r27 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (0:ℝ) := lit_of (r29 E) (by norm_num)
theorem n32 (E : Eqs s u f) : f 32 = (550:ℝ) := lit_of (r32 E) (by norm_num)
theorem n35 (E : Eqs s u f) : f 35 = (1/2:ℝ) := lit_of (r35 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (100000:ℝ) := lit_of (r38 E) (by norm_num)
theorem n41 (E : Eqs s u f) : f 41 = (1/100:ℝ) := lit_of (r41 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (5000:ℝ) := lit_of (r44 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (450:ℝ) := lit_of (r49 E) (by norm_num)
theorem n52 (E : Eqs s u f) : f 52 = (1/1000:ℝ) := lit_of (r52 E) (by norm_num)
theorem n55 (E : Eqs s u f) : f 55 = (500:ℝ) := lit_of (r55 E) (by norm_num)
theorem n60 (E : Eqs s u f) : f 60 = (3/500:ℝ) := lit_of (r60 E) (by norm_num)
theorem n63 (E : Eqs s u f) : f 63 = (1/10000:ℝ) := lit_of (r63 E) (by norm_num)
theorem n66 (E : Eqs s u f) : f 66 = (100:ℝ) := lit_of (r66 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (-200:ℝ) := lit_of (r69 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r98 E) (by norm_num)
theorem n110 (E : Eqs s u f) : f 110 = (5764607523034235/576460752303423488:ℝ) := lit_of (r110 E) (by norm_num)
theorem n111 (E : Eqs s u f) : f 111 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r111 E) (by norm_num)
theorem n112 (E : Eqs s u f) : f 112 = (3458764513820541/576460752303423488:ℝ) := lit_of (r112 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r113 E) (by norm_num)
def P30 (f : ℕ → ℝ) : Prop := (f 29 < f 28)
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_if (r30 E) (n13 E) (n29 E) Iff.rfl
def P31 (f : ℕ → ℝ) : Prop := ¬P30 f
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_not (r31 E) (n13 E) (b30 E)
def P34 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 33) ∧ P31 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_and_not (r34 E) Iff.rfl (n29 E) (b31 E)
def P37 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 36) ∧ P34 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_and_not (r37 E) Iff.rfl (n29 E) (b34 E)
def P40 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 39) ∧ P37 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_and_not (r40 E) Iff.rfl (n29 E) (b37 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 42) ∧ P40 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n29 E) (b40 E)
def P46 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 45) ∧ P43 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_and_not (r46 E) Iff.rfl (n29 E) (b43 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n29 E) (b46 E)
def P51 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 50) ∧ P48 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and_not (r51 E) Iff.rfl (n29 E) (b48 E)
def P54 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 53) ∧ P51 f
theorem b54 (E : Eqs s u f) : Says (f 54) (P54 f) := says_and_not (r54 E) Iff.rfl (n29 E) (b51 E)
def P57 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 56) ∧ P54 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n29 E) (b54 E)
def P59 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 58) ∧ P57 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and_not (r59 E) Iff.rfl (n29 E) (b57 E)
def P62 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 61) ∧ P59 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and_not (r62 E) Iff.rfl (n29 E) (b59 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 64) ∧ P62 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n29 E) (b62 E)
def P68 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 67) ∧ P65 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and_not (r68 E) Iff.rfl (n29 E) (b65 E)
def P71 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 70) ∧ P68 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and_not (r71 E) Iff.rfl (n29 E) (b68 E)
def P73 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 72) ∧ P71 f
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_and_not (r73 E) Iff.rfl (n29 E) (b71 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 75) ∧ P73 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n29 E) (b73 E)
def P80 (f : ℕ → ℝ) : Prop := (f 29 < f 79) ∧ P76 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_and (r80 E) Iff.rfl (b76 E) (n29 E)
def P100 (f : ℕ → ℝ) : Prop := (f 29 < f 99)
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_if (r100 E) (n13 E) (n29 E) Iff.rfl
def P102 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 101) ∧ P100 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n29 E) (b100 E)
def P103 (f : ℕ → ℝ) : Prop := ¬(f 29 < f 4) ∧ P102 f
theorem b103 (E : Eqs s u f) : Says (f 103) (P103 f) := says_and_not (r103 E) Iff.rfl (n29 E) (b102 E)
def P104 (f : ℕ → ℝ) : Prop := P103 f ∧ P80 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and (r104 E) ((gt_zero (n29 E) rfl).trans (says_pos (b103 E))) (b80 E) (n29 E)
def P109 (f : ℕ → ℝ) : Prop := ¬P104 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_unless (r109 E) (n29 E) (n13 E) ((gt_zero (n29 E) rfl).trans (says_pos (b104 E)))
theorem g0 (E : Eqs s u f) : ¬(f 29 < f 28) ↔ ((200:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r28 E) (n27 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 29 < f 33) ↔ ((s 0) ≤ (550:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r33 E) (l0 E) (n32 E))))
theorem g2 (E : Eqs s u f) : ¬(f 29 < f 36) ↔ ((1/2:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r36 E) (n35 E) (l5 E))))
theorem g3 (E : Eqs s u f) : ¬(f 29 < f 39) ↔ ((u 0) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r39 E) (l5 E) (n38 E))))
theorem g4 (E : Eqs s u f) : ¬(f 29 < f 42) ↔ ((1/100:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r42 E) (n41 E) (l6 E))))
theorem g5 (E : Eqs s u f) : ¬(f 29 < f 45) ↔ ((u 1) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r45 E) (l6 E) (n44 E))))
theorem g6 (E : Eqs s u f) : ¬(f 29 < f 47) ↔ ((200:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r47 E) (n27 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 29 < f 50) ↔ ((u 2) ≤ (450:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r50 E) (l7 E) (n49 E))))
theorem g8 (E : Eqs s u f) : ¬(f 29 < f 53) ↔ ((1/1000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r53 E) (n52 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 29 < f 56) ↔ ((u 3) ≤ (500:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r56 E) (l8 E) (n55 E))))
theorem g10 (E : Eqs s u f) : ¬(f 29 < f 58) ↔ ((1/1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r58 E) (n52 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 29 < f 61) ↔ ((u 4) ≤ (3/500:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r61 E) (l9 E) (n60 E))))
theorem g12 (E : Eqs s u f) : ¬(f 29 < f 64) ↔ ((1/10000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r64 E) (n63 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 29 < f 67) ↔ ((u 5) ≤ (100:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r67 E) (l10 E) (n66 E))))
theorem g14 (E : Eqs s u f) : ¬(f 29 < f 70) ↔ ((-200:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r70 E) (n69 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 29 < f 72) ↔ ((u 6) ≤ (200:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff (sub_of (r72 E) (l11 E) (n27 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g16 (E : Eqs s u f) : ¬(f 29 < f 101) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff ((neg_of (r101 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g17 (E : Eqs s u f) : ¬(f 29 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g18 (E : Eqs s u f) : ¬(f 29 < f 75) ↔ (((u 5) * (u 1)) ≤ (u 0)) := ((not_congr (gt_zero (n29 E) rfl)).trans (le_iff ((sub_of (r75 E) (mul_of (r74 E) (l6 E) (l10 E)) (l5 E)).trans (e2 (u 1) (u 5) (u 0)))))
noncomputable def p12 (s u : ℕ → ℝ) : ℝ := ((u 6) * (u 6))
theorem t12 (E : Eqs s u f) : f 12 = (p12 s u) := (mul_of (r12 E) (l11 E) (l11 E))
theorem e3 (x0 x1 x2 x3 : ℝ) : (x0 - ((x1 * x1) * (x2 * x3))) = (x0 - ((x3 * x2) * (x1 ^ 2))) := by field_identity
theorem g19 (E : Eqs s u f) : (f 29 < f 79) ↔ ((((u 4) * (u 3)) * ((u 6) ^ 2)) < (u 1)) := ((gt_zero (n29 E) rfl).trans (lt_iff ((sub_of (r79 E) (l6 E) (mul_of (r78 E) (t12 E) (mul_of (r77 E) (l8 E) (l9 E)))).trans (e3 (u 1) (u 6) (u 3) (u 4)))))
theorem m81 (E : Eqs s u f) (h : Valid s u) : f 81 ≤ (550:ℝ) := abs_le_of (r81 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m82 (E : Eqs s u f) (h : Valid s u) : f 82 ≤ (0:ℝ) := abs_le_of (r82 E) (l4 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m83 (E : Eqs s u f) (h : Valid s u) : f 83 ≤ (550:ℝ) := add_bound (r83 E) (m81 E h) (m82 E h) (by norm_num)
theorem m84 (E : Eqs s u f) (h : Valid s u) : f 84 ≤ (100000:ℝ) := abs_le_of (r84 E) (l5 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m85 (E : Eqs s u f) (h : Valid s u) : f 85 ≤ (100550:ℝ) := add_bound (r85 E) (m83 E h) (m84 E h) (by norm_num)
theorem m86 (E : Eqs s u f) (h : Valid s u) : f 86 ≤ (5000:ℝ) := abs_le_of (r86 E) (l6 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m87 (E : Eqs s u f) (h : Valid s u) : f 87 ≤ (105550:ℝ) := add_bound (r87 E) (m85 E h) (m86 E h) (by norm_num)
theorem m88 (E : Eqs s u f) (h : Valid s u) : f 88 ≤ (450:ℝ) := abs_le_of (r88 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m89 (E : Eqs s u f) (h : Valid s u) : f 89 ≤ (106000:ℝ) := add_bound (r89 E) (m87 E h) (m88 E h) (by norm_num)
theorem m90 (E : Eqs s u f) (h : Valid s u) : f 90 ≤ (500:ℝ) := abs_le_of (r90 E) (l8 E) h.1.2.1 h.1.2.2.1 (by norm_num) (by norm_num)
theorem m91 (E : Eqs s u f) (h : Valid s u) : f 91 ≤ (106500:ℝ) := add_bound (r91 E) (m89 E h) (m90 E h) (by norm_num)
theorem m92 (E : Eqs s u f) (h : Valid s u) : f 92 ≤ (3/500:ℝ) := abs_le_of (r92 E) (l9 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m93 (E : Eqs s u f) (h : Valid s u) : f 93 ≤ (53250003/500:ℝ) := add_bound (r93 E) (m91 E h) (m92 E h) (by norm_num)
theorem m94 (E : Eqs s u f) (h : Valid s u) : f 94 ≤ (100:ℝ) := abs_le_of (r94 E) (l10 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m95 (E : Eqs s u f) (h : Valid s u) : f 95 ≤ (53300003/500:ℝ) := add_bound (r95 E) (m93 E h) (m94 E h) (by norm_num)
theorem m96 (E : Eqs s u f) (h : Valid s u) : f 96 ≤ (200:ℝ) := abs_le_of (r96 E) (l11 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m97 (E : Eqs s u f) (h : Valid s u) : f 97 ≤ (53400003/500:ℝ) := add_bound (r97 E) (m95 E h) (m96 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P104 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q39) (And.intro ((g1 E).1 q38) (And.intro ((g2 E).1 q36) (And.intro ((g3 E).1 q34) (And.intro ((g4 E).1 q32) (And.intro ((g5 E).1 q30) (And.intro ((g6 E).1 q28) ((g7 E).1 q26)))))))) (And.intro ((g8 E).1 q24) (And.intro ((g9 E).1 q22) (And.intro ((g10 E).1 q20) (And.intro ((g11 E).1 q18) (And.intro ((g12 E).1 q16) (And.intro ((g13 E).1 q14) (And.intro ((g14 E).1 q12) ((g15 E).1 q10))))))))) (And.intro ((g16 E).1 q4) (And.intro ((g17 E).1 q2) (And.intro ((g18 E).1 q8) ((g19 E).1 q6)))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P104 f := by
  have v34 : P34 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v37 : P37 f := And.intro ((g2 E).2 h.1.1.2.2.1) v34
  have v40 : P40 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v37
  have v43 : P43 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v40
  have v46 : P46 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v43
  have v48 : P48 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v46
  have v51 : P51 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v48
  have v54 : P54 f := And.intro ((g8 E).2 h.1.2.1) v51
  have v57 : P57 f := And.intro ((g9 E).2 h.1.2.2.1) v54
  have v59 : P59 f := And.intro ((g10 E).2 h.1.2.2.2.1) v57
  have v62 : P62 f := And.intro ((g11 E).2 h.1.2.2.2.2.1) v59
  have v65 : P65 f := And.intro ((g12 E).2 h.1.2.2.2.2.2.1) v62
  have v68 : P68 f := And.intro ((g13 E).2 h.1.2.2.2.2.2.2.1) v65
  have v71 : P71 f := And.intro ((g14 E).2 h.1.2.2.2.2.2.2.2.1) v68
  have v73 : P73 f := And.intro ((g15 E).2 h.1.2.2.2.2.2.2.2.2) v71
  have v76 : P76 f := And.intro ((g18 E).2 h.2.2.2.1) v73
  have v80 : P80 f := And.intro ((g19 E).2 h.2.2.2.2) v76
  have v102 : P102 f := And.intro ((g16 E).2 h.2.1) ((gt_zero (n29 E) rfl).2 (fits (r99 E) (n98 E) (m97 E h) (by norm_num)))
  have v103 : P103 f := And.intro ((g17 E).2 h.2.2.1) v102
  have v104 : P104 f := And.intro v103 v80
  exact v104
theorem valid (E : Eqs s u f) : f 29 < f 104 ↔ Valid s u :=
  ((gt_zero (n29 E) rfl).trans (says_pos (b104 E))).trans ⟨back E, forth E⟩
theorem t18 (E : Eqs s u f) : f 18 = (c0 s u) := (mul_of (r18 E) (l8 E) (add_of (r17 E) (n13 E) (mul_of (r16 E) (l9 E) (sub_of (r15 E) (l0 E) (n14 E)))))
theorem e4 (x0 x1 : ℝ) : ((x0 * x0) * x1) = ((x0 ^ 2) * x1) := by field_identity
theorem t19 (E : Eqs s u f) : f 19 = (c1 s u) := ((mul_of (r19 E) (t12 E) (t18 E)).trans (e4 (u 6) (c0 s u)))
theorem t21 (E : Eqs s u f) : f 21 = (c2 s u) := (mul_of (r21 E) (l6 E) (sub_of (r20 E) (l0 E) (l7 E)))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2 - x3) * (x4⁻¹)))) = (x0 + (x1 * ((x2 - x3) / x4))) := by field_identity
theorem t26 (E : Eqs s u f) : f 26 = (c3 s u) := ((add_of (r26 E) (l0 E) (mul_of (r25 E) (l10 E) (mul_of (r24 E) (sub_of (r22 E) (t19 E) (t21 E)) (rcp_of (r23 E) (l5 E))))).trans (e5 (s 0) (u 5) (c1 s u) (c2 s u) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 105 = (c3 s u) := (pick_yes (r105 E) (valid E) h).trans (t26 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 105 = (s 0) := (pick_no (r105 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 106 = (c4 s u) := (pick_yes (r106 E) (valid E) h).trans (t18 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 106 = (s 1) := (pick_no (r106 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 107 = (c5 s u) := (pick_yes (r107 E) (valid E) h).trans (t19 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 107 = (s 2) := (pick_no (r107 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 108 = (c6 s u) := (pick_yes (r108 E) (valid E) h).trans (t21 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 108 = (s 3) := (pick_no (r108 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 109 = (0:ℝ) := (pick_yes (r109 E) (valid E) h).trans (n29 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 109 = (1:ℝ) := (pick_no (r109 E) (valid E) h).trans (n13 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 20728622614932007173274090688475136 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 134213632 k = true → prog.defR s u k := closed_sound (C := 134213632) (K := []) (N := [5]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l5 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2:ℝ)) h.1.1.2.2.1))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 26 := dV h 26 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 93) (c := .gt) (a := 104) (b := 29) (x := 26) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 104 (by decide +kernel) (by decide +kernel)) (dU s u 29 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 106 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 107 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 108 (by decide +kernel) (by decide +kernel))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 109 (by decide +kernel) (by decide +kernel))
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
