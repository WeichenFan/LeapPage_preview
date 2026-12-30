import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract thermoelectric_cooler, SHA-256 b4e6659fcec2177ead7f76b461539178854ba003eac2b86a9124ea3d6c5ac09f. `s j` are the states, `u k` the inputs:
(s 0) Tc
(s 1) Th
(s 2) Qc
(s 3) Pel
(s 4) invalid
(u 0) alpha
(u 1) R
(u 2) K
(u 3) Cc
(u 4) Ch
(u 5) G
(u 6) Q
(u 7) Ta
(u 8) dt
(u 9) I
-/

/-- Joule -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 9) ^ 2) * (u 1))
/-- Back -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 2) * ((s 1) - (s 0)))
/-- Pump -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((((u 0) * (s 0)) * (u 9)) - ((c0 s u) / (2:ℝ))) - (c1 s u))
/-- Reject -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((((u 0) * (s 1)) * (u 9)) + ((c0 s u) / (2:ℝ))) - (c1 s u))
/-- next.Tc -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 8) * (((u 6) - (c2 s u)) / (u 3))))
/-- next.Th -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 8) * (((c3 s u) - ((u 5) * ((s 1) - (u 7)))) / (u 4))))
/-- next.Qc -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.Pel -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((((u 0) * (u 9)) * ((s 1) - (s 0))) + (c0 s u))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((150:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (450:ℝ)) ∧ ((150:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (600:ℝ)) ∧ ((1/10000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/2:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (100:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/10000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (50:ℝ)) ∧ ((1/100:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (100000:ℝ)) ∧ ((1/100:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (100000:ℝ)) ∧ ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1000:ℝ)) ∧ ((200:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (400:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (10:ℝ)) ∧ ((0:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (50:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ)) ∧ (((u 8) * (((u 0) * (u 9)) + (u 2))) ≤ (u 3)) ∧ (((u 8) * (((u 2) + (u 5)) - ((u 0) * (u 9)))) ≤ (u 4)) ∧ (((u 2) ^ 2) ≤ ((((u 0) * (u 9)) + (u 2)) * (((u 2) + (u 5)) - ((u 0) * (u 9)))))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c4 s u), (c5 s u), (c6 s u), (c7 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 10, [
    .bin .mul 0 5,
    .bin .mul 14 15,
    .bin .mul 14 14,
    .bin .mul 6 17,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 18 19,
    .bin .sub 16 20,
    .bin .sub 1 0,
    .bin .mul 7 22,
    .bin .sub 21 23,
    .bin .sub 11 24,
    .una .rcp 8,
    .bin .mul 25 26,
    .bin .mul 13 27,
    .bin .add 0 28,
    .bin .mul 5 14,
    .lit 0x4062c00000000000 (150) 1,
    .bin .sub 31 0,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 32 33 34 33,
    .bin .sub 34 35,
    .lit 0x407c200000000000 (450) 1,
    .bin .sub 0 37,
    .ite .gt 38 33 33 36,
    .bin .sub 31 1,
    .ite .gt 40 33 33 39,
    .lit 0x4082c00000000000 (600) 1,
    .bin .sub 1 42,
    .ite .gt 43 33 33 41,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .sub 45 5,
    .ite .gt 46 33 33 44,
    .bin .sub 5 19,
    .ite .gt 48 33 33 47,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 50 6,
    .ite .gt 51 33 33 49,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 6 53,
    .ite .gt 54 33 33 52,
    .bin .sub 45 7,
    .ite .gt 56 33 33 55,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 7 58,
    .ite .gt 59 33 33 57,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 61 8,
    .ite .gt 62 33 33 60,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 8 64,
    .ite .gt 65 33 33 63,
    .bin .sub 61 9,
    .ite .gt 67 33 33 66,
    .bin .sub 9 64,
    .ite .gt 69 33 33 68,
    .una .neg 10,
    .ite .gt 71 33 33 70,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 10 73,
    .ite .gt 74 33 33 72,
    .una .neg 11,
    .ite .gt 76 33 33 75,
    .bin .sub 11 73,
    .ite .gt 78 33 33 77,
    .lit 0x4069000000000000 (200) 1,
    .bin .sub 80 12,
    .ite .gt 81 33 33 79,
    .lit 0x4079000000000000 (400) 1,
    .bin .sub 12 83,
    .ite .gt 84 33 33 82,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 86 13,
    .ite .gt 87 33 33 85,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 13 89,
    .ite .gt 90 33 33 88,
    .una .neg 14,
    .ite .gt 92 33 33 91,
    .bin .sub 14 58,
    .ite .gt 94 33 33 93,
    .bin .add 7 30,
    .bin .mul 13 96,
    .bin .sub 97 8,
    .ite .gt 98 33 33 95,
    .bin .add 7 10,
    .bin .sub 100 30,
    .bin .mul 13 101,
    .bin .sub 102 9,
    .ite .gt 103 33 33 99,
    .bin .mul 7 7,
    .bin .mul 96 101,
    .bin .sub 105 106,
    .ite .gt 107 33 33 104,
    .una .abs 0,
    .una .abs 1,
    .bin .add 109 110,
    .una .abs 4,
    .bin .add 111 112,
    .una .abs 5,
    .bin .add 113 114,
    .una .abs 6,
    .bin .add 115 116,
    .una .abs 7,
    .bin .add 117 118,
    .una .abs 8,
    .bin .add 119 120,
    .una .abs 9,
    .bin .add 121 122,
    .una .abs 10,
    .bin .add 123 124,
    .una .abs 11,
    .bin .add 125 126,
    .una .abs 12,
    .bin .add 127 128,
    .una .abs 13,
    .bin .add 129 130,
    .una .abs 14,
    .bin .add 131 132,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 134 133,
    .ite .gt 135 33 34 33,
    .una .neg 4,
    .ite .gt 137 33 33 136,
    .ite .gt 4 33 33 138,
    .ite .gt 139 33 108 33,
    .ite .gt 140 33 29 0,
    .bin .mul 1 5,
    .bin .mul 14 142,
    .bin .add 20 143,
    .bin .sub 144 23,
    .bin .sub 1 12,
    .bin .mul 10 146,
    .bin .sub 145 147,
    .una .rcp 9,
    .bin .mul 148 149,
    .bin .mul 13 150,
    .bin .add 1 151,
    .ite .gt 140 33 152 1,
    .ite .gt 140 33 24 2,
    .bin .mul 22 30,
    .bin .add 18 155,
    .ite .gt 140 33 156 3,
    .ite .gt 140 33 33 34,
    .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696],
  [141, 153, 154, 157, 158], [⟨.ge, 0, 31⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 42⟩, ⟨.ge, 4, 33⟩, ⟨.le, 4, 33⟩, ⟨.ge, 5, 159⟩, ⟨.le, 5, 19⟩, ⟨.ge, 6, 160⟩, ⟨.le, 6, 53⟩, ⟨.ge, 7, 159⟩, ⟨.le, 7, 58⟩, ⟨.ge, 8, 161⟩, ⟨.le, 8, 64⟩, ⟨.ge, 9, 161⟩, ⟨.le, 9, 64⟩, ⟨.ge, 10, 33⟩, ⟨.le, 10, 73⟩, ⟨.ge, 11, 33⟩, ⟨.le, 11, 73⟩, ⟨.ge, 12, 80⟩, ⟨.le, 12, 83⟩, ⟨.ge, 13, 162⟩, ⟨.le, 13, 89⟩, ⟨.ge, 14, 33⟩, ⟨.le, 14, 58⟩]⟩

def B0 : List Node := [.bin .mul 0 5, .bin .mul 14 15, .bin .mul 14 14, .bin .mul 6 17, .lit 0x3fe0000000000000 (1) 2, .bin .mul 18 19, .bin .sub 16 20, .bin .sub 1 0, .bin .mul 7 22, .bin .sub 21 23, .bin .sub 11 24, .una .rcp 8, .bin .mul 25 26, .bin .mul 13 27, .bin .add 0 28, .bin .mul 5 14, .lit 0x4062c00000000000 (150) 1, .bin .sub 31 0, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 32 33 34 33, .bin .sub 34 35, .lit 0x407c200000000000 (450) 1, .bin .sub 0 37, .ite .gt 38 33 33 36]
def B1 : List Node := [.bin .sub 31 1, .ite .gt 40 33 33 39, .lit 0x4082c00000000000 (600) 1, .bin .sub 1 42, .ite .gt 43 33 33 41, .lit 0x3f1a36e2eb1c432d (1) 10000, .bin .sub 45 5, .ite .gt 46 33 33 44, .bin .sub 5 19, .ite .gt 48 33 33 47, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 50 6, .ite .gt 51 33 33 49, .lit 0x4059000000000000 (100) 1, .bin .sub 6 53, .ite .gt 54 33 33 52, .bin .sub 45 7, .ite .gt 56 33 33 55, .lit 0x4049000000000000 (50) 1, .bin .sub 7 58, .ite .gt 59 33 33 57, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 61 8, .ite .gt 62 33 33 60, .lit 0x40f86a0000000000 (100000) 1]
def B2 : List Node := [.bin .sub 8 64, .ite .gt 65 33 33 63, .bin .sub 61 9, .ite .gt 67 33 33 66, .bin .sub 9 64, .ite .gt 69 33 33 68, .una .neg 10, .ite .gt 71 33 33 70, .lit 0x408f400000000000 (1000) 1, .bin .sub 10 73, .ite .gt 74 33 33 72, .una .neg 11, .ite .gt 76 33 33 75, .bin .sub 11 73, .ite .gt 78 33 33 77, .lit 0x4069000000000000 (200) 1, .bin .sub 80 12, .ite .gt 81 33 33 79, .lit 0x4079000000000000 (400) 1, .bin .sub 12 83, .ite .gt 84 33 33 82, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 86 13, .ite .gt 87 33 33 85, .lit 0x4024000000000000 (10) 1]
def B3 : List Node := [.bin .sub 13 89, .ite .gt 90 33 33 88, .una .neg 14, .ite .gt 92 33 33 91, .bin .sub 14 58, .ite .gt 94 33 33 93, .bin .add 7 30, .bin .mul 13 96, .bin .sub 97 8, .ite .gt 98 33 33 95, .bin .add 7 10, .bin .sub 100 30, .bin .mul 13 101, .bin .sub 102 9, .ite .gt 103 33 33 99, .bin .mul 7 7, .bin .mul 96 101, .bin .sub 105 106, .ite .gt 107 33 33 104, .una .abs 0, .una .abs 1, .bin .add 109 110, .una .abs 4, .bin .add 111 112, .una .abs 5]
def B4 : List Node := [.bin .add 113 114, .una .abs 6, .bin .add 115 116, .una .abs 7, .bin .add 117 118, .una .abs 8, .bin .add 119 120, .una .abs 9, .bin .add 121 122, .una .abs 10, .bin .add 123 124, .una .abs 11, .bin .add 125 126, .una .abs 12, .bin .add 127 128, .una .abs 13, .bin .add 129 130, .una .abs 14, .bin .add 131 132, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 134 133, .ite .gt 135 33 34 33, .una .neg 4, .ite .gt 137 33 33 136, .ite .gt 4 33 33 138]
def B5 : List Node := [.ite .gt 139 33 108 33, .ite .gt 140 33 29 0, .bin .mul 1 5, .bin .mul 14 142, .bin .add 20 143, .bin .sub 144 23, .bin .sub 1 12, .bin .mul 10 146, .bin .sub 145 147, .una .rcp 9, .bin .mul 148 149, .bin .mul 13 150, .bin .add 1 151, .ite .gt 140 33 152 1, .ite .gt 140 33 24 2, .bin .mul 22 30, .bin .add 18 155, .ite .gt 140 33 156 3, .ite .gt 140 33 33 34, .lit 0x3f1a36e2eb1c432d (7378697629483821) 73786976294838206464, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696]
def T5 : List Node := B5
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 5, f k = s k
  input : ∀ k < 10, f (5 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 15 = f 0 * f 5 ∧ f 16 = f 14 * f 15 ∧ f 17 = f 14 * f 14 ∧ f 18 = f 6 * f 17 ∧ f 19 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 20 = f 18 * f 19 ∧ f 21 = f 16 - f 20 ∧ f 22 = f 1 - f 0 ∧ f 23 = f 7 * f 22 ∧ f 24 = f 21 - f 23 ∧ f 25 = f 11 - f 24 ∧ f 26 = (f 8)⁻¹ ∧ f 27 = f 25 * f 26 ∧ f 28 = f 13 * f 27 ∧ f 29 = f 0 + f 28 ∧ f 30 = f 5 * f 14 ∧ f 31 = (((150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 32 = f 31 - f 0 ∧ f 33 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 34 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 35 = sel (f 33 < f 32) (f 34) (f 33) ∧ f 36 = f 34 - f 35 ∧ f 37 = (((450) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = f 0 - f 37 ∧ f 39 = sel (f 33 < f 38) (f 33) (f 36) ∧ True := (k0 E).1
theorem r15 (E : Eqs s u f) : f 15 = f 0 * f 5 := (S0 E).1
theorem r16 (E : Eqs s u f) : f 16 = f 14 * f 15 := (S0 E).2.1
theorem r17 (E : Eqs s u f) : f 17 = f 14 * f 14 := (S0 E).2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 6 * f 17 := (S0 E).2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 18 * f 19 := (S0 E).2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 16 - f 20 := (S0 E).2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 1 - f 0 := (S0 E).2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 7 * f 22 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 21 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 11 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (f 8)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 25 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 13 * f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 0 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 5 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (((150) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 31 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 33 < f 32) (f 34) (f 33) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 34 - f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((450) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 0 - f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 33 < f 38) (f 33) (f 36) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 40 = f 31 - f 1 ∧ f 41 = sel (f 33 < f 40) (f 33) (f 39) ∧ f 42 = (((600) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 43 = f 1 - f 42 ∧ f 44 = sel (f 33 < f 43) (f 33) (f 41) ∧ f 45 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ∧ f 46 = f 45 - f 5 ∧ f 47 = sel (f 33 < f 46) (f 33) (f 44) ∧ f 48 = f 5 - f 19 ∧ f 49 = sel (f 33 < f 48) (f 33) (f 47) ∧ f 50 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 51 = f 50 - f 6 ∧ f 52 = sel (f 33 < f 51) (f 33) (f 49) ∧ f 53 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 54 = f 6 - f 53 ∧ f 55 = sel (f 33 < f 54) (f 33) (f 52) ∧ f 56 = f 45 - f 7 ∧ f 57 = sel (f 33 < f 56) (f 33) (f 55) ∧ f 58 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 59 = f 7 - f 58 ∧ f 60 = sel (f 33 < f 59) (f 33) (f 57) ∧ f 61 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 62 = f 61 - f 8 ∧ f 63 = sel (f 33 < f 62) (f 33) (f 60) ∧ f 64 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k1 E).1
theorem r40 (E : Eqs s u f) : f 40 = f 31 - f 1 := (S1 E).1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 33 < f 40) (f 33) (f 39) := (S1 E).2.1
theorem r42 (E : Eqs s u f) : f 42 = (((600) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 1 - f 42 := (S1 E).2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 33 < f 43) (f 33) (f 41) := (S1 E).2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (((1) : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 45 - f 5 := (S1 E).2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 33 < f 46) (f 33) (f 44) := (S1 E).2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 5 - f 19 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 33 < f 48) (f 33) (f 47) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 50 - f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 33 < f 51) (f 33) (f 49) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 6 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 33 < f 54) (f 33) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 45 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 33 < f 56) (f 33) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 7 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 33 < f 59) (f 33) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 61 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = sel (f 33 < f 62) (f 33) (f 60) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 65 = f 8 - f 64 ∧ f 66 = sel (f 33 < f 65) (f 33) (f 63) ∧ f 67 = f 61 - f 9 ∧ f 68 = sel (f 33 < f 67) (f 33) (f 66) ∧ f 69 = f 9 - f 64 ∧ f 70 = sel (f 33 < f 69) (f 33) (f 68) ∧ f 71 = -f 10 ∧ f 72 = sel (f 33 < f 71) (f 33) (f 70) ∧ f 73 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 74 = f 10 - f 73 ∧ f 75 = sel (f 33 < f 74) (f 33) (f 72) ∧ f 76 = -f 11 ∧ f 77 = sel (f 33 < f 76) (f 33) (f 75) ∧ f 78 = f 11 - f 73 ∧ f 79 = sel (f 33 < f 78) (f 33) (f 77) ∧ f 80 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 81 = f 80 - f 12 ∧ f 82 = sel (f 33 < f 81) (f 33) (f 79) ∧ f 83 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = f 12 - f 83 ∧ f 85 = sel (f 33 < f 84) (f 33) (f 82) ∧ f 86 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 87 = f 86 - f 13 ∧ f 88 = sel (f 33 < f 87) (f 33) (f 85) ∧ f 89 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ True := (k2 E).1
theorem r65 (E : Eqs s u f) : f 65 = f 8 - f 64 := (S2 E).1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 33 < f 65) (f 33) (f 63) := (S2 E).2.1
theorem r67 (E : Eqs s u f) : f 67 = f 61 - f 9 := (S2 E).2.2.1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 33 < f 67) (f 33) (f 66) := (S2 E).2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 9 - f 64 := (S2 E).2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = sel (f 33 < f 69) (f 33) (f 68) := (S2 E).2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = -f 10 := (S2 E).2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 33 < f 71) (f 33) (f 70) := (S2 E).2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 10 - f 73 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 33 < f 74) (f 33) (f 72) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = -f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 33 < f 76) (f 33) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 11 - f 73 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 33 < f 78) (f 33) (f 77) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 80 - f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 33 < f 81) (f 33) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 12 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 33 < f 84) (f 33) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = f 86 - f 13 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 33 < f 87) (f 33) (f 85) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 90 = f 13 - f 89 ∧ f 91 = sel (f 33 < f 90) (f 33) (f 88) ∧ f 92 = -f 14 ∧ f 93 = sel (f 33 < f 92) (f 33) (f 91) ∧ f 94 = f 14 - f 58 ∧ f 95 = sel (f 33 < f 94) (f 33) (f 93) ∧ f 96 = f 7 + f 30 ∧ f 97 = f 13 * f 96 ∧ f 98 = f 97 - f 8 ∧ f 99 = sel (f 33 < f 98) (f 33) (f 95) ∧ f 100 = f 7 + f 10 ∧ f 101 = f 100 - f 30 ∧ f 102 = f 13 * f 101 ∧ f 103 = f 102 - f 9 ∧ f 104 = sel (f 33 < f 103) (f 33) (f 99) ∧ f 105 = f 7 * f 7 ∧ f 106 = f 96 * f 101 ∧ f 107 = f 105 - f 106 ∧ f 108 = sel (f 33 < f 107) (f 33) (f 104) ∧ f 109 = |f 0| ∧ f 110 = |f 1| ∧ f 111 = f 109 + f 110 ∧ f 112 = |f 4| ∧ f 113 = f 111 + f 112 ∧ f 114 = |f 5| ∧ True := (k3 E).1
theorem r90 (E : Eqs s u f) : f 90 = f 13 - f 89 := (S3 E).1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 33 < f 90) (f 33) (f 88) := (S3 E).2.1
theorem r92 (E : Eqs s u f) : f 92 = -f 14 := (S3 E).2.2.1
theorem r93 (E : Eqs s u f) : f 93 = sel (f 33 < f 92) (f 33) (f 91) := (S3 E).2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 14 - f 58 := (S3 E).2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = sel (f 33 < f 94) (f 33) (f 93) := (S3 E).2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = f 7 + f 30 := (S3 E).2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 13 * f 96 := (S3 E).2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 97 - f 8 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 33 < f 98) (f 33) (f 95) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 7 + f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 100 - f 30 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 13 * f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 102 - f 9 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 33 < f 103) (f 33) (f 99) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 7 * f 7 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 96 * f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 105 - f 106 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 33 < f 107) (f 33) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = |f 0| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = |f 1| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = f 109 + f 110 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = |f 4| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 111 + f 112 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = |f 5| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 115 = f 113 + f 114 ∧ f 116 = |f 6| ∧ f 117 = f 115 + f 116 ∧ f 118 = |f 7| ∧ f 119 = f 117 + f 118 ∧ f 120 = |f 8| ∧ f 121 = f 119 + f 120 ∧ f 122 = |f 9| ∧ f 123 = f 121 + f 122 ∧ f 124 = |f 10| ∧ f 125 = f 123 + f 124 ∧ f 126 = |f 11| ∧ f 127 = f 125 + f 126 ∧ f 128 = |f 12| ∧ f 129 = f 127 + f 128 ∧ f 130 = |f 13| ∧ f 131 = f 129 + f 130 ∧ f 132 = |f 14| ∧ f 133 = f 131 + f 132 ∧ f 134 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 135 = f 134 - f 133 ∧ f 136 = sel (f 33 < f 135) (f 34) (f 33) ∧ f 137 = -f 4 ∧ f 138 = sel (f 33 < f 137) (f 33) (f 136) ∧ f 139 = sel (f 33 < f 4) (f 33) (f 138) ∧ True := (k4 E).1
theorem r115 (E : Eqs s u f) : f 115 = f 113 + f 114 := (S4 E).1
theorem r116 (E : Eqs s u f) : f 116 = |f 6| := (S4 E).2.1
theorem r117 (E : Eqs s u f) : f 117 = f 115 + f 116 := (S4 E).2.2.1
theorem r118 (E : Eqs s u f) : f 118 = |f 7| := (S4 E).2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 117 + f 118 := (S4 E).2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = |f 8| := (S4 E).2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 119 + f 120 := (S4 E).2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = |f 9| := (S4 E).2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 121 + f 122 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = |f 10| := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 123 + f 124 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = |f 11| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 125 + f 126 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = |f 12| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 127 + f 128 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = |f 13| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 129 + f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = |f 14| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 131 + f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = f 134 - f 133 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 33 < f 135) (f 34) (f 33) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = -f 4 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 33 < f 137) (f 33) (f 136) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 33 < f 4) (f 33) (f 138) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 140 = sel (f 33 < f 139) (f 108) (f 33) ∧ f 141 = sel (f 33 < f 140) (f 29) (f 0) ∧ f 142 = f 1 * f 5 ∧ f 143 = f 14 * f 142 ∧ f 144 = f 20 + f 143 ∧ f 145 = f 144 - f 23 ∧ f 146 = f 1 - f 12 ∧ f 147 = f 10 * f 146 ∧ f 148 = f 145 - f 147 ∧ f 149 = (f 9)⁻¹ ∧ f 150 = f 148 * f 149 ∧ f 151 = f 13 * f 150 ∧ f 152 = f 1 + f 151 ∧ f 153 = sel (f 33 < f 140) (f 152) (f 1) ∧ f 154 = sel (f 33 < f 140) (f 24) (f 2) ∧ f 155 = f 22 * f 30 ∧ f 156 = f 18 + f 155 ∧ f 157 = sel (f 33 < f 140) (f 156) (f 3) ∧ f 158 = sel (f 33 < f 140) (f 33) (f 34) ∧ f 159 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) ∧ f 160 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 161 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ f 162 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ True := a5 E
theorem r140 (E : Eqs s u f) : f 140 = sel (f 33 < f 139) (f 108) (f 33) := (S5 E).1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 33 < f 140) (f 29) (f 0) := (S5 E).2.1
theorem r142 (E : Eqs s u f) : f 142 = f 1 * f 5 := (S5 E).2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 14 * f 142 := (S5 E).2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 20 + f 143 := (S5 E).2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 144 - f 23 := (S5 E).2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 1 - f 12 := (S5 E).2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 10 * f 146 := (S5 E).2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 145 - f 147 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = (f 9)⁻¹ := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 148 * f 149 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 13 * f 150 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 1 + f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 33 < f 140) (f 152) (f 1) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 33 < f 140) (f 24) (f 2) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 22 * f 30 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = f 18 + f 155 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = sel (f 33 < f 140) (f 156) (f 3) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 33 < f 140) (f 33) (f 34) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = (((7378697629483821) : ℤ) : ℝ) / ((73786976294838206464 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
theorem l12 (E : Eqs s u f) : f 12 = (u 7) := E.input 7 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 8) := E.input 8 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 9) := E.input 9 (by decide)
theorem n19 (E : Eqs s u f) : f 19 = (1/2:ℝ) := lit_of (r19 E) (by norm_num)
theorem n31 (E : Eqs s u f) : f 31 = (150:ℝ) := lit_of (r31 E) (by norm_num)
theorem n33 (E : Eqs s u f) : f 33 = (0:ℝ) := lit_of (r33 E) (by norm_num)
theorem n34 (E : Eqs s u f) : f 34 = (1:ℝ) := lit_of (r34 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (450:ℝ) := lit_of (r37 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (600:ℝ) := lit_of (r42 E) (by norm_num)
theorem n45 (E : Eqs s u f) : f 45 = (1/10000:ℝ) := lit_of (r45 E) (by norm_num)
theorem n50 (E : Eqs s u f) : f 50 = (1/1000:ℝ) := lit_of (r50 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (100:ℝ) := lit_of (r53 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (50:ℝ) := lit_of (r58 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1/100:ℝ) := lit_of (r61 E) (by norm_num)
theorem n64 (E : Eqs s u f) : f 64 = (100000:ℝ) := lit_of (r64 E) (by norm_num)
theorem n73 (E : Eqs s u f) : f 73 = (1000:ℝ) := lit_of (r73 E) (by norm_num)
theorem n80 (E : Eqs s u f) : f 80 = (200:ℝ) := lit_of (r80 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (400:ℝ) := lit_of (r83 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (1/1000000:ℝ) := lit_of (r86 E) (by norm_num)
theorem n89 (E : Eqs s u f) : f 89 = (10:ℝ) := lit_of (r89 E) (by norm_num)
theorem n134 (E : Eqs s u f) : f 134 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r134 E) (by norm_num)
theorem n159 (E : Eqs s u f) : f 159 = (7378697629483821/73786976294838206464:ℝ) := lit_of (r159 E) (by norm_num)
theorem n160 (E : Eqs s u f) : f 160 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r160 E) (by norm_num)
theorem n161 (E : Eqs s u f) : f 161 = (5764607523034235/576460752303423488:ℝ) := lit_of (r161 E) (by norm_num)
theorem n162 (E : Eqs s u f) : f 162 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r162 E) (by norm_num)
def P35 (f : ℕ → ℝ) : Prop := (f 33 < f 32)
theorem b35 (E : Eqs s u f) : Says (f 35) (P35 f) := says_if (r35 E) (n34 E) (n33 E) Iff.rfl
def P36 (f : ℕ → ℝ) : Prop := ¬P35 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_not (r36 E) (n34 E) (b35 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 38) ∧ P36 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n33 E) (b36 E)
def P41 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 40) ∧ P39 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n33 E) (b39 E)
def P44 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 43) ∧ P41 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and_not (r44 E) Iff.rfl (n33 E) (b41 E)
def P47 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 46) ∧ P44 f
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_and_not (r47 E) Iff.rfl (n33 E) (b44 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 48) ∧ P47 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n33 E) (b47 E)
def P52 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 51) ∧ P49 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_and_not (r52 E) Iff.rfl (n33 E) (b49 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 54) ∧ P52 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n33 E) (b52 E)
def P57 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 56) ∧ P55 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n33 E) (b55 E)
def P60 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 59) ∧ P57 f
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_and_not (r60 E) Iff.rfl (n33 E) (b57 E)
def P63 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 62) ∧ P60 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_and_not (r63 E) Iff.rfl (n33 E) (b60 E)
def P66 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 65) ∧ P63 f
theorem b66 (E : Eqs s u f) : Says (f 66) (P66 f) := says_and_not (r66 E) Iff.rfl (n33 E) (b63 E)
def P68 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 67) ∧ P66 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and_not (r68 E) Iff.rfl (n33 E) (b66 E)
def P70 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 69) ∧ P68 f
theorem b70 (E : Eqs s u f) : Says (f 70) (P70 f) := says_and_not (r70 E) Iff.rfl (n33 E) (b68 E)
def P72 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 71) ∧ P70 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and_not (r72 E) Iff.rfl (n33 E) (b70 E)
def P75 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 74) ∧ P72 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n33 E) (b72 E)
def P77 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 76) ∧ P75 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and_not (r77 E) Iff.rfl (n33 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 78) ∧ P77 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and_not (r79 E) Iff.rfl (n33 E) (b77 E)
def P82 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 81) ∧ P79 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and_not (r82 E) Iff.rfl (n33 E) (b79 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n33 E) (b82 E)
def P88 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 87) ∧ P85 f
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_and_not (r88 E) Iff.rfl (n33 E) (b85 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 90) ∧ P88 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n33 E) (b88 E)
def P93 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 92) ∧ P91 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_and_not (r93 E) Iff.rfl (n33 E) (b91 E)
def P95 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 94) ∧ P93 f
theorem b95 (E : Eqs s u f) : Says (f 95) (P95 f) := says_and_not (r95 E) Iff.rfl (n33 E) (b93 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 98) ∧ P95 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n33 E) (b95 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 103) ∧ P99 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n33 E) (b99 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 107) ∧ P104 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n33 E) (b104 E)
def P136 (f : ℕ → ℝ) : Prop := (f 33 < f 135)
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_if (r136 E) (n34 E) (n33 E) Iff.rfl
def P138 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 137) ∧ P136 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n33 E) (b136 E)
def P139 (f : ℕ → ℝ) : Prop := ¬(f 33 < f 4) ∧ P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and_not (r139 E) Iff.rfl (n33 E) (b138 E)
def P140 (f : ℕ → ℝ) : Prop := P139 f ∧ P108 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and (r140 E) ((gt_zero (n33 E) rfl).trans (says_pos (b139 E))) (b108 E) (n33 E)
def P158 (f : ℕ → ℝ) : Prop := ¬P140 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_unless (r158 E) (n33 E) (n34 E) ((gt_zero (n33 E) rfl).trans (says_pos (b140 E)))
theorem g0 (E : Eqs s u f) : ¬(f 33 < f 32) ↔ ((150:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r32 E) (n31 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 33 < f 38) ↔ ((s 0) ≤ (450:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r38 E) (l0 E) (n37 E))))
theorem g2 (E : Eqs s u f) : ¬(f 33 < f 40) ↔ ((150:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r40 E) (n31 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 33 < f 43) ↔ ((s 1) ≤ (600:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r43 E) (l1 E) (n42 E))))
theorem g4 (E : Eqs s u f) : ¬(f 33 < f 46) ↔ ((1/10000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r46 E) (n45 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 33 < f 48) ↔ ((u 0) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r48 E) (l5 E) (n19 E))))
theorem g6 (E : Eqs s u f) : ¬(f 33 < f 51) ↔ ((1/1000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r51 E) (n50 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 33 < f 54) ↔ ((u 1) ≤ (100:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r54 E) (l6 E) (n53 E))))
theorem g8 (E : Eqs s u f) : ¬(f 33 < f 56) ↔ ((1/10000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r56 E) (n45 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 33 < f 59) ↔ ((u 2) ≤ (50:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r59 E) (l7 E) (n58 E))))
theorem g10 (E : Eqs s u f) : ¬(f 33 < f 62) ↔ ((1/100:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r62 E) (n61 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 33 < f 65) ↔ ((u 3) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r65 E) (l8 E) (n64 E))))
theorem g12 (E : Eqs s u f) : ¬(f 33 < f 67) ↔ ((1/100:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r67 E) (n61 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 33 < f 69) ↔ ((u 4) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r69 E) (l9 E) (n64 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g14 (E : Eqs s u f) : ¬(f 33 < f 71) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r71 E) (l10 E)).trans (e0 (u 5)))))
theorem g15 (E : Eqs s u f) : ¬(f 33 < f 74) ↔ ((u 5) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r74 E) (l10 E) (n73 E))))
theorem g16 (E : Eqs s u f) : ¬(f 33 < f 76) ↔ ((0:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r76 E) (l11 E)).trans (e0 (u 6)))))
theorem g17 (E : Eqs s u f) : ¬(f 33 < f 78) ↔ ((u 6) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r78 E) (l11 E) (n73 E))))
theorem g18 (E : Eqs s u f) : ¬(f 33 < f 81) ↔ ((200:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r81 E) (n80 E) (l12 E))))
theorem g19 (E : Eqs s u f) : ¬(f 33 < f 84) ↔ ((u 7) ≤ (400:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r84 E) (l12 E) (n83 E))))
theorem g20 (E : Eqs s u f) : ¬(f 33 < f 87) ↔ ((1/1000000:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r87 E) (n86 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 33 < f 90) ↔ ((u 8) ≤ (10:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r90 E) (l13 E) (n89 E))))
theorem g22 (E : Eqs s u f) : ¬(f 33 < f 92) ↔ ((0:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r92 E) (l14 E)).trans (e0 (u 9)))))
theorem g23 (E : Eqs s u f) : ¬(f 33 < f 94) ↔ ((u 9) ≤ (50:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r94 E) (l14 E) (n58 E))))
theorem g24 (E : Eqs s u f) : ¬(f 33 < f 137) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((neg_of (r137 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g25 (E : Eqs s u f) : ¬(f 33 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
noncomputable def p30 (s u : ℕ → ℝ) : ℝ := ((u 0) * (u 9))
theorem t30 (E : Eqs s u f) : f 30 = (p30 s u) := (mul_of (r30 E) (l5 E) (l14 E))
noncomputable def p96 (s u : ℕ → ℝ) : ℝ := ((u 2) + (p30 s u))
theorem t96 (E : Eqs s u f) : f 96 = (p96 s u) := (add_of (r96 E) (l7 E) (t30 E))
theorem e2 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * (x1 + (x2 * x3))) - x4) = ((x0 * ((x2 * x3) + x1)) - x4) := by field_identity
theorem g26 (E : Eqs s u f) : ¬(f 33 < f 98) ↔ (((u 8) * (((u 0) * (u 9)) + (u 2))) ≤ (u 3)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((sub_of (r98 E) (mul_of (r97 E) (l13 E) (t96 E)) (l8 E)).trans (e2 (u 8) (u 2) (u 0) (u 9) (u 3)))))
noncomputable def p101 (s u : ℕ → ℝ) : ℝ := (((u 2) + (u 5)) - (p30 s u))
theorem t101 (E : Eqs s u f) : f 101 = (p101 s u) := (sub_of (r101 E) (add_of (r100 E) (l7 E) (l10 E)) (t30 E))
theorem g27 (E : Eqs s u f) : ¬(f 33 < f 103) ↔ (((u 8) * (((u 2) + (u 5)) - ((u 0) * (u 9)))) ≤ (u 4)) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff (sub_of (r103 E) (mul_of (r102 E) (l13 E) (t101 E)) (l9 E))))
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 * x0) - ((x0 + (x1 * x2)) * ((x0 + x3) - (x1 * x2)))) = ((x0 ^ 2) - (((x1 * x2) + x0) * ((x0 + x3) - (x1 * x2)))) := by field_identity
theorem g28 (E : Eqs s u f) : ¬(f 33 < f 107) ↔ (((u 2) ^ 2) ≤ ((((u 0) * (u 9)) + (u 2)) * (((u 2) + (u 5)) - ((u 0) * (u 9))))) := ((not_congr (gt_zero (n33 E) rfl)).trans (le_iff ((sub_of (r107 E) (mul_of (r105 E) (l7 E) (l7 E)) (mul_of (r106 E) (t96 E) (t101 E))).trans (e3 (u 2) (u 0) (u 9) (u 5)))))
theorem m109 (E : Eqs s u f) (h : Valid s u) : f 109 ≤ (450:ℝ) := abs_le_of (r109 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m110 (E : Eqs s u f) (h : Valid s u) : f 110 ≤ (600:ℝ) := abs_le_of (r110 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m111 (E : Eqs s u f) (h : Valid s u) : f 111 ≤ (1050:ℝ) := add_bound (r111 E) (m109 E h) (m110 E h) (by norm_num)
theorem m112 (E : Eqs s u f) (h : Valid s u) : f 112 ≤ (0:ℝ) := abs_le_of (r112 E) (l4 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m113 (E : Eqs s u f) (h : Valid s u) : f 113 ≤ (1050:ℝ) := add_bound (r113 E) (m111 E h) (m112 E h) (by norm_num)
theorem m114 (E : Eqs s u f) (h : Valid s u) : f 114 ≤ (1/2:ℝ) := abs_le_of (r114 E) (l5 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m115 (E : Eqs s u f) (h : Valid s u) : f 115 ≤ (2101/2:ℝ) := add_bound (r115 E) (m113 E h) (m114 E h) (by norm_num)
theorem m116 (E : Eqs s u f) (h : Valid s u) : f 116 ≤ (100:ℝ) := abs_le_of (r116 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m117 (E : Eqs s u f) (h : Valid s u) : f 117 ≤ (2301/2:ℝ) := add_bound (r117 E) (m115 E h) (m116 E h) (by norm_num)
theorem m118 (E : Eqs s u f) (h : Valid s u) : f 118 ≤ (50:ℝ) := abs_le_of (r118 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (2401/2:ℝ) := add_bound (r119 E) (m117 E h) (m118 E h) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (100000:ℝ) := abs_le_of (r120 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m121 (E : Eqs s u f) (h : Valid s u) : f 121 ≤ (202401/2:ℝ) := add_bound (r121 E) (m119 E h) (m120 E h) (by norm_num)
theorem m122 (E : Eqs s u f) (h : Valid s u) : f 122 ≤ (100000:ℝ) := abs_le_of (r122 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m123 (E : Eqs s u f) (h : Valid s u) : f 123 ≤ (402401/2:ℝ) := add_bound (r123 E) (m121 E h) (m122 E h) (by norm_num)
theorem m124 (E : Eqs s u f) (h : Valid s u) : f 124 ≤ (1000:ℝ) := abs_le_of (r124 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m125 (E : Eqs s u f) (h : Valid s u) : f 125 ≤ (404401/2:ℝ) := add_bound (r125 E) (m123 E h) (m124 E h) (by norm_num)
theorem m126 (E : Eqs s u f) (h : Valid s u) : f 126 ≤ (1000:ℝ) := abs_le_of (r126 E) (l11 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m127 (E : Eqs s u f) (h : Valid s u) : f 127 ≤ (406401/2:ℝ) := add_bound (r127 E) (m125 E h) (m126 E h) (by norm_num)
theorem m128 (E : Eqs s u f) (h : Valid s u) : f 128 ≤ (400:ℝ) := abs_le_of (r128 E) (l12 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m129 (E : Eqs s u f) (h : Valid s u) : f 129 ≤ (407201/2:ℝ) := add_bound (r129 E) (m127 E h) (m128 E h) (by norm_num)
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (10:ℝ) := abs_le_of (r130 E) (l13 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m131 (E : Eqs s u f) (h : Valid s u) : f 131 ≤ (407221/2:ℝ) := add_bound (r131 E) (m129 E h) (m130 E h) (by norm_num)
theorem m132 (E : Eqs s u f) (h : Valid s u) : f 132 ≤ (50:ℝ) := abs_le_of (r132 E) (l14 E) h.1.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m133 (E : Eqs s u f) (h : Valid s u) : f 133 ≤ (407321/2:ℝ) := add_bound (r133 E) (m131 E h) (m132 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P140 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q57) (And.intro ((g1 E).1 q56) (And.intro ((g2 E).1 q54) (And.intro ((g3 E).1 q52) (And.intro ((g4 E).1 q50) (And.intro ((g5 E).1 q48) (And.intro ((g6 E).1 q46) ((g7 E).1 q44)))))))) (And.intro (And.intro ((g8 E).1 q42) (And.intro ((g9 E).1 q40) (And.intro ((g10 E).1 q38) (And.intro ((g11 E).1 q36) (And.intro ((g12 E).1 q34) (And.intro ((g13 E).1 q32) (And.intro ((g14 E).1 q30) ((g15 E).1 q28)))))))) (And.intro ((g16 E).1 q26) (And.intro ((g17 E).1 q24) (And.intro ((g18 E).1 q22) (And.intro ((g19 E).1 q20) (And.intro ((g20 E).1 q18) (And.intro ((g21 E).1 q16) (And.intro ((g22 E).1 q14) ((g23 E).1 q12)))))))))) (And.intro ((g24 E).1 q4) (And.intro ((g25 E).1 q2) (And.intro ((g26 E).1 q10) (And.intro ((g27 E).1 q8) ((g28 E).1 q6))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P140 f := by
  have v39 : P39 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v41 : P41 f := And.intro ((g2 E).2 h.1.1.2.2.1) v39
  have v44 : P44 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v41
  have v47 : P47 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v44
  have v49 : P49 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v47
  have v52 : P52 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v49
  have v55 : P55 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v52
  have v57 : P57 f := And.intro ((g8 E).2 h.1.2.1.1) v55
  have v60 : P60 f := And.intro ((g9 E).2 h.1.2.1.2.1) v57
  have v63 : P63 f := And.intro ((g10 E).2 h.1.2.1.2.2.1) v60
  have v66 : P66 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) v63
  have v68 : P68 f := And.intro ((g12 E).2 h.1.2.1.2.2.2.2.1) v66
  have v70 : P70 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) v68
  have v72 : P72 f := And.intro ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1) v70
  have v75 : P75 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) v72
  have v77 : P77 f := And.intro ((g16 E).2 h.1.2.2.1) v75
  have v79 : P79 f := And.intro ((g17 E).2 h.1.2.2.2.1) v77
  have v82 : P82 f := And.intro ((g18 E).2 h.1.2.2.2.2.1) v79
  have v85 : P85 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) v82
  have v88 : P88 f := And.intro ((g20 E).2 h.1.2.2.2.2.2.2.1) v85
  have v91 : P91 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2.1) v88
  have v93 : P93 f := And.intro ((g22 E).2 h.1.2.2.2.2.2.2.2.2.1) v91
  have v95 : P95 f := And.intro ((g23 E).2 h.1.2.2.2.2.2.2.2.2.2) v93
  have v99 : P99 f := And.intro ((g26 E).2 h.2.2.2.1) v95
  have v104 : P104 f := And.intro ((g27 E).2 h.2.2.2.2.1) v99
  have v108 : P108 f := And.intro ((g28 E).2 h.2.2.2.2.2) v104
  have v138 : P138 f := And.intro ((g24 E).2 h.2.1) ((gt_zero (n33 E) rfl).2 (fits (r135 E) (n134 E) (m133 E h) (by norm_num)))
  have v139 : P139 f := And.intro ((g25 E).2 h.2.2.1) v138
  have v140 : P140 f := And.intro v139 v108
  exact v140
theorem valid (E : Eqs s u f) : f 33 < f 140 ↔ Valid s u :=
  ((gt_zero (n33 E) rfl).trans (says_pos (b140 E))).trans ⟨back E, forth E⟩
theorem e4 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = ((x1 ^ 2) * x0) := by field_identity
theorem t18 (E : Eqs s u f) : f 18 = (c0 s u) := ((mul_of (r18 E) (l6 E) (mul_of (r17 E) (l14 E) (l14 E))).trans (e4 (u 1) (u 9)))
noncomputable def p20 (s u : ℕ → ℝ) : ℝ := ((c0 s u) * (1/2:ℝ))
theorem t20 (E : Eqs s u f) : f 20 = (p20 s u) := (mul_of (r20 E) (t18 E) (n19 E))
noncomputable def p22 (s u : ℕ → ℝ) : ℝ := ((s 1) - (s 0))
theorem t22 (E : Eqs s u f) : f 22 = (p22 s u) := (sub_of (r22 E) (l1 E) (l0 E))
theorem t23 (E : Eqs s u f) : f 23 = (c1 s u) := (mul_of (r23 E) (l7 E) (t22 E))
theorem e5 (x0 x1 x2 x3 x4 : ℝ) : (((x0 * (x1 * x2)) - (x3 * (1/2:ℝ))) - x4) = ((((x2 * x1) * x0) - (x3 / (2:ℝ))) - x4) := by field_identity
theorem t24 (E : Eqs s u f) : f 24 = (c2 s u) := ((sub_of (r24 E) (sub_of (r21 E) (mul_of (r16 E) (l14 E) (mul_of (r15 E) (l0 E) (l5 E))) (t20 E)) (t23 E)).trans (e5 (u 9) (s 0) (u 0) (c0 s u) (c1 s u)))
theorem e6 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2 - x3) * (x4⁻¹)))) = (x0 + (x1 * ((x2 - x3) / x4))) := by field_identity
theorem t29 (E : Eqs s u f) : f 29 = (c4 s u) := ((add_of (r29 E) (l0 E) (mul_of (r28 E) (l13 E) (mul_of (r27 E) (sub_of (r25 E) (l11 E) (t24 E)) (rcp_of (r26 E) (l8 E))))).trans (e6 (s 0) (u 8) (u 6) (c2 s u) (u 3)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 141 = (c4 s u) := (pick_yes (r141 E) (valid E) h).trans (t29 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 141 = (s 0) := (pick_no (r141 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e7 (x0 x1 x2 x3 x4 : ℝ) : (((x0 * (1/2:ℝ)) + (x1 * (x2 * x3))) - x4) = ((((x3 * x2) * x1) + (x0 / (2:ℝ))) - x4) := by field_identity
theorem t145 (E : Eqs s u f) : f 145 = (c3 s u) := ((sub_of (r145 E) (add_of (r144 E) (t20 E) (mul_of (r143 E) (l14 E) (mul_of (r142 E) (l1 E) (l5 E)))) (t23 E)).trans (e7 (c0 s u) (u 9) (s 1) (u 0) (c1 s u)))
theorem e8 (x0 x1 x2 x3 x4 x5 : ℝ) : (x0 + (x1 * ((x2 - (x3 * (x0 - x4))) * (x5⁻¹)))) = (x0 + (x1 * ((x2 - (x3 * (x0 - x4))) / x5))) := by field_identity
theorem t152 (E : Eqs s u f) : f 152 = (c5 s u) := ((add_of (r152 E) (l1 E) (mul_of (r151 E) (l13 E) (mul_of (r150 E) (sub_of (r148 E) (t145 E) (mul_of (r147 E) (l10 E) (sub_of (r146 E) (l1 E) (l12 E)))) (rcp_of (r149 E) (l9 E))))).trans (e8 (s 1) (u 8) (c3 s u) (u 5) (u 7) (u 4)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 153 = (c5 s u) := (pick_yes (r153 E) (valid E) h).trans (t152 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 153 = (s 1) := (pick_no (r153 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 154 = (c6 s u) := (pick_yes (r154 E) (valid E) h).trans (t24 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 154 = (s 2) := (pick_no (r154 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e9 (x0 x1 x2 x3 x4 : ℝ) : (x0 + ((x1 - x2) * (x3 * x4))) = (((x3 * x4) * (x1 - x2)) + x0) := by field_identity
theorem t156 (E : Eqs s u f) : f 156 = (c7 s u) := ((add_of (r156 E) (t18 E) (mul_of (r155 E) (t22 E) (t30 E))).trans (e9 (c0 s u) (s 1) (s 0) (u 0) (u 9)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 157 = (c7 s u) := (pick_yes (r157 E) (valid E) h).trans (t156 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 157 = (s 3) := (pick_no (r157 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 158 = (0:ℝ) := (pick_yes (r158 E) (valid E) h).trans (n33 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 158 = (1:ℝ) := (pick_no (r158 E) (valid E) h).trans (n34 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 11669887971817131151145182537239012901587332857856 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 11412406355348046392680903826027799001759186944 k = true → prog.defR s u k := closed_sound (C := 11412406355348046392680903826027799001759186944) (K := []) (N := [8, 9]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.2.2.1))) (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100:ℝ)) h.1.2.1.2.2.2.2.1))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 29 := dV h 29 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 126) (c := .gt) (a := 140) (b := 33) (x := 29) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 140 (by decide +kernel) (by decide +kernel)) (dU s u 33 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 152 := dV h 152 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 138) (c := .gt) (a := 140) (b := 33) (x := 152) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 140 (by decide +kernel) (by decide +kernel)) (dU s u 33 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 154 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 157 (by decide +kernel) (by decide +kernel))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 158 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 5 10 4 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 4 then 1 else s j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 5 10 4 Valid next := judged

#print axioms verdict
