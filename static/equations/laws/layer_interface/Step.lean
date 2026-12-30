import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract layer_interface, SHA-256 fe5ef04bfd116b6d07981b46b79c2a3cc57566f663c6880de13ad6de43fd5ded. `s j` are the states, `u k` the inputs:
(s 0) heat_rate
(s 1) junction
(s 2) invalid
(u 0) area
(u 1) da
(u 2) db
(u 3) ka
(u 4) kb
(u 5) left
(u 6) right
-/

/-- ra -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 1) / (u 3))
/-- rb -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 2) / (u 4))
/-- next.heat_rate -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) * ((u 5) - (u 6))) / ((c0 s u) + (c1 s u)))
/-- next.junction -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((((u 5) * (c1 s u)) + ((u 6) * (c0 s u))) / ((c0 s u) + (c1 s u)))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/4:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/4:ℝ)) ∧ ((1/50:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (10:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/50:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (10:ℝ)) ∧ ((250:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (500:ℝ)) ∧ ((250:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (500:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c2 s u), (c3 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 7, [
    .bin .sub 8 9,
    .bin .mul 3 10,
    .una .rcp 6,
    .bin .mul 4 12,
    .una .rcp 7,
    .bin .mul 5 14,
    .bin .add 13 15,
    .una .rcp 16,
    .bin .mul 11 17,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 19 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 20 21 22 21,
    .bin .sub 22 23,
    .bin .sub 3 22,
    .ite .gt 25 21 21 24,
    .bin .sub 19 4,
    .ite .gt 27 21 21 26,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 4 29,
    .ite .gt 30 21 21 28,
    .bin .sub 19 5,
    .ite .gt 32 21 21 31,
    .bin .sub 5 29,
    .ite .gt 34 21 21 33,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 36 6,
    .ite .gt 37 21 21 35,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 6 39,
    .ite .gt 40 21 21 38,
    .bin .sub 36 7,
    .ite .gt 42 21 21 41,
    .bin .sub 7 39,
    .ite .gt 44 21 21 43,
    .lit 0x406f400000000000 (250) 1,
    .bin .sub 46 8,
    .ite .gt 47 21 21 45,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 8 49,
    .ite .gt 50 21 21 48,
    .bin .sub 46 9,
    .ite .gt 52 21 21 51,
    .bin .sub 9 49,
    .ite .gt 54 21 21 53,
    .una .abs 2,
    .una .abs 3,
    .bin .add 56 57,
    .una .abs 4,
    .bin .add 58 59,
    .una .abs 5,
    .bin .add 60 61,
    .una .abs 6,
    .bin .add 62 63,
    .una .abs 7,
    .bin .add 64 65,
    .una .abs 8,
    .bin .add 66 67,
    .una .abs 9,
    .bin .add 68 69,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 71 70,
    .ite .gt 72 21 22 21,
    .una .neg 2,
    .ite .gt 74 21 21 73,
    .ite .gt 2 21 21 75,
    .ite .gt 76 21 55 21,
    .ite .gt 77 21 18 0,
    .bin .mul 8 15,
    .bin .mul 9 13,
    .bin .add 79 80,
    .bin .mul 17 81,
    .ite .gt 77 21 82 1,
    .ite .gt 77 21 21 22,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744],
  [78, 83, 84], [⟨.ge, 2, 21⟩, ⟨.le, 2, 21⟩, ⟨.ge, 3, 85⟩, ⟨.le, 3, 22⟩, ⟨.ge, 4, 85⟩, ⟨.le, 4, 29⟩, ⟨.ge, 5, 85⟩, ⟨.le, 5, 29⟩, ⟨.ge, 6, 86⟩, ⟨.le, 6, 39⟩, ⟨.ge, 7, 86⟩, ⟨.le, 7, 39⟩, ⟨.ge, 8, 46⟩, ⟨.le, 8, 49⟩, ⟨.ge, 9, 46⟩, ⟨.le, 9, 49⟩]⟩

def B0 : List Node := [.bin .sub 8 9, .bin .mul 3 10, .una .rcp 6, .bin .mul 4 12, .una .rcp 7, .bin .mul 5 14, .bin .add 13 15, .una .rcp 16, .bin .mul 11 17, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 19 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 20 21 22 21, .bin .sub 22 23, .bin .sub 3 22, .ite .gt 25 21 21 24, .bin .sub 19 4, .ite .gt 27 21 21 26, .lit 0x3fd0000000000000 (1) 4, .bin .sub 4 29, .ite .gt 30 21 21 28, .bin .sub 19 5, .ite .gt 32 21 21 31, .bin .sub 5 29]
def B1 : List Node := [.ite .gt 34 21 21 33, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 36 6, .ite .gt 37 21 21 35, .lit 0x4024000000000000 (10) 1, .bin .sub 6 39, .ite .gt 40 21 21 38, .bin .sub 36 7, .ite .gt 42 21 21 41, .bin .sub 7 39, .ite .gt 44 21 21 43, .lit 0x406f400000000000 (250) 1, .bin .sub 46 8, .ite .gt 47 21 21 45, .lit 0x407f400000000000 (500) 1, .bin .sub 8 49, .ite .gt 50 21 21 48, .bin .sub 46 9, .ite .gt 52 21 21 51, .bin .sub 9 49, .ite .gt 54 21 21 53, .una .abs 2, .una .abs 3, .bin .add 56 57, .una .abs 4]
def B2 : List Node := [.bin .add 58 59, .una .abs 5, .bin .add 60 61, .una .abs 6, .bin .add 62 63, .una .abs 7, .bin .add 64 65, .una .abs 8, .bin .add 66 67, .una .abs 9, .bin .add 68 69, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 71 70, .ite .gt 72 21 22 21, .una .neg 2, .ite .gt 74 21 21 73, .ite .gt 2 21 21 75, .ite .gt 76 21 55 21, .ite .gt 77 21 18 0, .bin .mul 8 15, .bin .mul 9 13, .bin .add 79 80, .bin .mul 17 81, .ite .gt 77 21 82 1, .ite .gt 77 21 21 22]
def B3 : List Node := [.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744]
def T3 : List Node := B3
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 3, f k = s k
  input : ∀ k < 7, f (3 + k) = u k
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
theorem S0 (E : Eqs s u f) : f 10 = f 8 - f 9 ∧ f 11 = f 3 * f 10 ∧ f 12 = (f 6)⁻¹ ∧ f 13 = f 4 * f 12 ∧ f 14 = (f 7)⁻¹ ∧ f 15 = f 5 * f 14 ∧ f 16 = f 13 + f 15 ∧ f 17 = (f 16)⁻¹ ∧ f 18 = f 11 * f 17 ∧ f 19 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 20 = f 19 - f 3 ∧ f 21 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = sel (f 21 < f 20) (f 22) (f 21) ∧ f 24 = f 22 - f 23 ∧ f 25 = f 3 - f 22 ∧ f 26 = sel (f 21 < f 25) (f 21) (f 24) ∧ f 27 = f 19 - f 4 ∧ f 28 = sel (f 21 < f 27) (f 21) (f 26) ∧ f 29 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 30 = f 4 - f 29 ∧ f 31 = sel (f 21 < f 30) (f 21) (f 28) ∧ f 32 = f 19 - f 5 ∧ f 33 = sel (f 21 < f 32) (f 21) (f 31) ∧ f 34 = f 5 - f 29 ∧ True := (k0 E).1
theorem r10 (E : Eqs s u f) : f 10 = f 8 - f 9 := (S0 E).1
theorem r11 (E : Eqs s u f) : f 11 = f 3 * f 10 := (S0 E).2.1
theorem r12 (E : Eqs s u f) : f 12 = (f 6)⁻¹ := (S0 E).2.2.1
theorem r13 (E : Eqs s u f) : f 13 = f 4 * f 12 := (S0 E).2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (f 7)⁻¹ := (S0 E).2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 5 * f 14 := (S0 E).2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 13 + f 15 := (S0 E).2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (f 16)⁻¹ := (S0 E).2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 11 * f 17 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 19 - f 3 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = sel (f 21 < f 20) (f 22) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 22 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 3 - f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = sel (f 21 < f 25) (f 21) (f 24) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 19 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 21 < f 27) (f 21) (f 26) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 4 - f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 21 < f 30) (f 21) (f 28) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 19 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 21 < f 32) (f 21) (f 31) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 5 - f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 35 = sel (f 21 < f 34) (f 21) (f 33) ∧ f 36 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 37 = f 36 - f 6 ∧ f 38 = sel (f 21 < f 37) (f 21) (f 35) ∧ f 39 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 40 = f 6 - f 39 ∧ f 41 = sel (f 21 < f 40) (f 21) (f 38) ∧ f 42 = f 36 - f 7 ∧ f 43 = sel (f 21 < f 42) (f 21) (f 41) ∧ f 44 = f 7 - f 39 ∧ f 45 = sel (f 21 < f 44) (f 21) (f 43) ∧ f 46 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 47 = f 46 - f 8 ∧ f 48 = sel (f 21 < f 47) (f 21) (f 45) ∧ f 49 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 50 = f 8 - f 49 ∧ f 51 = sel (f 21 < f 50) (f 21) (f 48) ∧ f 52 = f 46 - f 9 ∧ f 53 = sel (f 21 < f 52) (f 21) (f 51) ∧ f 54 = f 9 - f 49 ∧ f 55 = sel (f 21 < f 54) (f 21) (f 53) ∧ f 56 = |f 2| ∧ f 57 = |f 3| ∧ f 58 = f 56 + f 57 ∧ f 59 = |f 4| ∧ True := (k1 E).1
theorem r35 (E : Eqs s u f) : f 35 = sel (f 21 < f 34) (f 21) (f 33) := (S1 E).1
theorem r36 (E : Eqs s u f) : f 36 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S1 E).2.1
theorem r37 (E : Eqs s u f) : f 37 = f 36 - f 6 := (S1 E).2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 21 < f 37) (f 21) (f 35) := (S1 E).2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 6 - f 39 := (S1 E).2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 21 < f 40) (f 21) (f 38) := (S1 E).2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 36 - f 7 := (S1 E).2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 21 < f 42) (f 21) (f 41) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 7 - f 39 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 21 < f 44) (f 21) (f 43) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 46 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 21 < f 47) (f 21) (f 45) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 8 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 21 < f 50) (f 21) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 46 - f 9 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 21 < f 52) (f 21) (f 51) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 9 - f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 21 < f 54) (f 21) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = |f 2| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = |f 3| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = f 56 + f 57 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = |f 4| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 60 = f 58 + f 59 ∧ f 61 = |f 5| ∧ f 62 = f 60 + f 61 ∧ f 63 = |f 6| ∧ f 64 = f 62 + f 63 ∧ f 65 = |f 7| ∧ f 66 = f 64 + f 65 ∧ f 67 = |f 8| ∧ f 68 = f 66 + f 67 ∧ f 69 = |f 9| ∧ f 70 = f 68 + f 69 ∧ f 71 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 72 = f 71 - f 70 ∧ f 73 = sel (f 21 < f 72) (f 22) (f 21) ∧ f 74 = -f 2 ∧ f 75 = sel (f 21 < f 74) (f 21) (f 73) ∧ f 76 = sel (f 21 < f 2) (f 21) (f 75) ∧ f 77 = sel (f 21 < f 76) (f 55) (f 21) ∧ f 78 = sel (f 21 < f 77) (f 18) (f 0) ∧ f 79 = f 8 * f 15 ∧ f 80 = f 9 * f 13 ∧ f 81 = f 79 + f 80 ∧ f 82 = f 17 * f 81 ∧ f 83 = sel (f 21 < f 77) (f 82) (f 1) ∧ f 84 = sel (f 21 < f 77) (f 21) (f 22) ∧ True := (k2 E).1
theorem r60 (E : Eqs s u f) : f 60 = f 58 + f 59 := (S2 E).1
theorem r61 (E : Eqs s u f) : f 61 = |f 5| := (S2 E).2.1
theorem r62 (E : Eqs s u f) : f 62 = f 60 + f 61 := (S2 E).2.2.1
theorem r63 (E : Eqs s u f) : f 63 = |f 6| := (S2 E).2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 62 + f 63 := (S2 E).2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = |f 7| := (S2 E).2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 64 + f 65 := (S2 E).2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = |f 8| := (S2 E).2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 66 + f 67 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = |f 9| := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 68 + f 69 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 71 - f 70 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 21 < f 72) (f 22) (f 21) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = -f 2 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 21 < f 74) (f 21) (f 73) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 21 < f 2) (f 21) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 21 < f 76) (f 55) (f 21) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 21 < f 77) (f 18) (f 0) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 8 * f 15 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 9 * f 13 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 79 + f 80 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 17 * f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 21 < f 77) (f 82) (f 1) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 21 < f 77) (f 21) (f 22) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 85 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 86 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := a3 E
theorem r85 (E : Eqs s u f) : f 85 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S3 E).1
theorem r86 (E : Eqs s u f) : f 86 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S3 E).2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 3) := E.input 3 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 4) := E.input 4 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 5) := E.input 5 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 6) := E.input 6 (by decide)
theorem n19 (E : Eqs s u f) : f 19 = (1/1000:ℝ) := lit_of (r19 E) (by norm_num)
theorem n21 (E : Eqs s u f) : f 21 = (0:ℝ) := lit_of (r21 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (1:ℝ) := lit_of (r22 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (1/4:ℝ) := lit_of (r29 E) (by norm_num)
theorem n36 (E : Eqs s u f) : f 36 = (1/50:ℝ) := lit_of (r36 E) (by norm_num)
theorem n39 (E : Eqs s u f) : f 39 = (10:ℝ) := lit_of (r39 E) (by norm_num)
theorem n46 (E : Eqs s u f) : f 46 = (250:ℝ) := lit_of (r46 E) (by norm_num)
theorem n49 (E : Eqs s u f) : f 49 = (500:ℝ) := lit_of (r49 E) (by norm_num)
theorem n71 (E : Eqs s u f) : f 71 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r71 E) (by norm_num)
theorem n85 (E : Eqs s u f) : f 85 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r85 E) (by norm_num)
theorem n86 (E : Eqs s u f) : f 86 = (5764607523034235/288230376151711744:ℝ) := lit_of (r86 E) (by norm_num)
def P23 (f : ℕ → ℝ) : Prop := (f 21 < f 20)
theorem b23 (E : Eqs s u f) : Says (f 23) (P23 f) := says_if (r23 E) (n22 E) (n21 E) Iff.rfl
def P24 (f : ℕ → ℝ) : Prop := ¬P23 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_not (r24 E) (n22 E) (b23 E)
def P26 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 25) ∧ P24 f
theorem b26 (E : Eqs s u f) : Says (f 26) (P26 f) := says_and_not (r26 E) Iff.rfl (n21 E) (b24 E)
def P28 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 27) ∧ P26 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n21 E) (b26 E)
def P31 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 30) ∧ P28 f
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_and_not (r31 E) Iff.rfl (n21 E) (b28 E)
def P33 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 32) ∧ P31 f
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_and_not (r33 E) Iff.rfl (n21 E) (b31 E)
def P35 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 34) ∧ P33 f
theorem b35 (E : Eqs s u f) : Says (f 35) (P35 f) := says_and_not (r35 E) Iff.rfl (n21 E) (b33 E)
def P38 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 37) ∧ P35 f
theorem b38 (E : Eqs s u f) : Says (f 38) (P38 f) := says_and_not (r38 E) Iff.rfl (n21 E) (b35 E)
def P41 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 40) ∧ P38 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n21 E) (b38 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 42) ∧ P41 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n21 E) (b41 E)
def P45 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 44) ∧ P43 f
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_and_not (r45 E) Iff.rfl (n21 E) (b43 E)
def P48 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 47) ∧ P45 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n21 E) (b45 E)
def P51 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 50) ∧ P48 f
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_and_not (r51 E) Iff.rfl (n21 E) (b48 E)
def P53 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 52) ∧ P51 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_and_not (r53 E) Iff.rfl (n21 E) (b51 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 54) ∧ P53 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n21 E) (b53 E)
def P73 (f : ℕ → ℝ) : Prop := (f 21 < f 72)
theorem b73 (E : Eqs s u f) : Says (f 73) (P73 f) := says_if (r73 E) (n22 E) (n21 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 74) ∧ P73 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n21 E) (b73 E)
def P76 (f : ℕ → ℝ) : Prop := ¬(f 21 < f 2) ∧ P75 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and_not (r76 E) Iff.rfl (n21 E) (b75 E)
def P77 (f : ℕ → ℝ) : Prop := P76 f ∧ P55 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and (r77 E) ((gt_zero (n21 E) rfl).trans (says_pos (b76 E))) (b55 E) (n21 E)
def P84 (f : ℕ → ℝ) : Prop := ¬P77 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_unless (r84 E) (n21 E) (n22 E) ((gt_zero (n21 E) rfl).trans (says_pos (b77 E)))
theorem g0 (E : Eqs s u f) : ¬(f 21 < f 20) ↔ ((1/1000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r20 E) (n19 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 21 < f 25) ↔ ((u 0) ≤ (1:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r25 E) (l3 E) (n22 E))))
theorem g2 (E : Eqs s u f) : ¬(f 21 < f 27) ↔ ((1/1000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r27 E) (n19 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 21 < f 30) ↔ ((u 1) ≤ (1/4:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r30 E) (l4 E) (n29 E))))
theorem g4 (E : Eqs s u f) : ¬(f 21 < f 32) ↔ ((1/1000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r32 E) (n19 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 21 < f 34) ↔ ((u 2) ≤ (1/4:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r34 E) (l5 E) (n29 E))))
theorem g6 (E : Eqs s u f) : ¬(f 21 < f 37) ↔ ((1/50:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r37 E) (n36 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 21 < f 40) ↔ ((u 3) ≤ (10:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r40 E) (l6 E) (n39 E))))
theorem g8 (E : Eqs s u f) : ¬(f 21 < f 42) ↔ ((1/50:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r42 E) (n36 E) (l7 E))))
theorem g9 (E : Eqs s u f) : ¬(f 21 < f 44) ↔ ((u 4) ≤ (10:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r44 E) (l7 E) (n39 E))))
theorem g10 (E : Eqs s u f) : ¬(f 21 < f 47) ↔ ((250:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r47 E) (n46 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 21 < f 50) ↔ ((u 5) ≤ (500:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r50 E) (l8 E) (n49 E))))
theorem g12 (E : Eqs s u f) : ¬(f 21 < f 52) ↔ ((250:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r52 E) (n46 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 21 < f 54) ↔ ((u 6) ≤ (500:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff (sub_of (r54 E) (l9 E) (n49 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g14 (E : Eqs s u f) : ¬(f 21 < f 74) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((neg_of (r74 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g15 (E : Eqs s u f) : ¬(f 21 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n21 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m56 (E : Eqs s u f) (h : Valid s u) : f 56 ≤ (0:ℝ) := abs_le_of (r56 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m57 (E : Eqs s u f) (h : Valid s u) : f 57 ≤ (1:ℝ) := abs_le_of (r57 E) (l3 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m58 (E : Eqs s u f) (h : Valid s u) : f 58 ≤ (1:ℝ) := add_bound (r58 E) (m56 E h) (m57 E h) (by norm_num)
theorem m59 (E : Eqs s u f) (h : Valid s u) : f 59 ≤ (1/4:ℝ) := abs_le_of (r59 E) (l4 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m60 (E : Eqs s u f) (h : Valid s u) : f 60 ≤ (5/4:ℝ) := add_bound (r60 E) (m58 E h) (m59 E h) (by norm_num)
theorem m61 (E : Eqs s u f) (h : Valid s u) : f 61 ≤ (1/4:ℝ) := abs_le_of (r61 E) (l5 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m62 (E : Eqs s u f) (h : Valid s u) : f 62 ≤ (3/2:ℝ) := add_bound (r62 E) (m60 E h) (m61 E h) (by norm_num)
theorem m63 (E : Eqs s u f) (h : Valid s u) : f 63 ≤ (10:ℝ) := abs_le_of (r63 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m64 (E : Eqs s u f) (h : Valid s u) : f 64 ≤ (23/2:ℝ) := add_bound (r64 E) (m62 E h) (m63 E h) (by norm_num)
theorem m65 (E : Eqs s u f) (h : Valid s u) : f 65 ≤ (10:ℝ) := abs_le_of (r65 E) (l7 E) h.1.2.1 h.1.2.2.1 (by norm_num) (by norm_num)
theorem m66 (E : Eqs s u f) (h : Valid s u) : f 66 ≤ (43/2:ℝ) := add_bound (r66 E) (m64 E h) (m65 E h) (by norm_num)
theorem m67 (E : Eqs s u f) (h : Valid s u) : f 67 ≤ (500:ℝ) := abs_le_of (r67 E) (l8 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m68 (E : Eqs s u f) (h : Valid s u) : f 68 ≤ (1043/2:ℝ) := add_bound (r68 E) (m66 E h) (m67 E h) (by norm_num)
theorem m69 (E : Eqs s u f) (h : Valid s u) : f 69 ≤ (500:ℝ) := abs_le_of (r69 E) (l9 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m70 (E : Eqs s u f) (h : Valid s u) : f 70 ≤ (2043/2:ℝ) := add_bound (r70 E) (m68 E h) (m69 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P77 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q31) (And.intro ((g1 E).1 q30) (And.intro ((g2 E).1 q28) (And.intro ((g3 E).1 q26) (And.intro ((g4 E).1 q24) (And.intro ((g5 E).1 q22) (And.intro ((g6 E).1 q20) ((g7 E).1 q18)))))))) (And.intro ((g8 E).1 q16) (And.intro ((g9 E).1 q14) (And.intro ((g10 E).1 q12) (And.intro ((g11 E).1 q10) (And.intro ((g12 E).1 q8) ((g13 E).1 q6))))))) (And.intro ((g14 E).1 q4) ((g15 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P77 f := by
  have v26 : P26 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v28 : P28 f := And.intro ((g2 E).2 h.1.1.2.2.1) v26
  have v31 : P31 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v28
  have v33 : P33 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v31
  have v35 : P35 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v33
  have v38 : P38 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v35
  have v41 : P41 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v38
  have v43 : P43 f := And.intro ((g8 E).2 h.1.2.1) v41
  have v45 : P45 f := And.intro ((g9 E).2 h.1.2.2.1) v43
  have v48 : P48 f := And.intro ((g10 E).2 h.1.2.2.2.1) v45
  have v51 : P51 f := And.intro ((g11 E).2 h.1.2.2.2.2.1) v48
  have v53 : P53 f := And.intro ((g12 E).2 h.1.2.2.2.2.2.1) v51
  have v55 : P55 f := And.intro ((g13 E).2 h.1.2.2.2.2.2.2) v53
  have v75 : P75 f := And.intro ((g14 E).2 h.2.1) ((gt_zero (n21 E) rfl).2 (fits (r72 E) (n71 E) (m70 E h) (by norm_num)))
  have v76 : P76 f := And.intro ((g15 E).2 h.2.2) v75
  have v77 : P77 f := And.intro v76 v55
  exact v77
theorem valid (E : Eqs s u f) : f 21 < f 77 ↔ Valid s u :=
  ((gt_zero (n21 E) rfl).trans (says_pos (b77 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t13 (E : Eqs s u f) : f 13 = (c0 s u) := ((mul_of (r13 E) (l4 E) (rcp_of (r12 E) (l6 E))).trans (e2 (u 1) (u 3)))
theorem t15 (E : Eqs s u f) : f 15 = (c1 s u) := ((mul_of (r15 E) (l5 E) (rcp_of (r14 E) (l7 E))).trans (e2 (u 2) (u 4)))
noncomputable def p17 (s u : ℕ → ℝ) : ℝ := (((c0 s u) + (c1 s u))⁻¹)
theorem t17 (E : Eqs s u f) : f 17 = (p17 s u) := (rcp_of (r17 E) (add_of (r16 E) (t13 E) (t15 E)))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * (x1 - x2)) * ((x3 + x4)⁻¹)) = ((x0 * (x1 - x2)) / (x3 + x4)) := by field_identity
theorem t18 (E : Eqs s u f) : f 18 = (c2 s u) := ((mul_of (r18 E) (mul_of (r11 E) (l3 E) (sub_of (r10 E) (l8 E) (l9 E))) (t17 E)).trans (e3 (u 0) (u 5) (u 6) (c0 s u) (c1 s u)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 78 = (c2 s u) := (pick_yes (r78 E) (valid E) h).trans (t18 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 78 = (s 0) := (pick_no (r78 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 x2 x3 : ℝ) : (((x0 + x1)⁻¹) * ((x2 * x1) + (x3 * x0))) = (((x2 * x1) + (x3 * x0)) / (x0 + x1)) := by field_identity
theorem t82 (E : Eqs s u f) : f 82 = (c3 s u) := ((mul_of (r82 E) (t17 E) (add_of (r81 E) (mul_of (r79 E) (l8 E) (t15 E)) (mul_of (r80 E) (l9 E) (t13 E)))).trans (e4 (c0 s u) (c1 s u) (u 5) (u 6)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 83 = (c3 s u) := (pick_yes (r83 E) (valid E) h).trans (t82 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 83 = (s 1) := (pick_no (r83 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 84 = (0:ℝ) := (pick_yes (r84 E) (valid E) h).trans (n21 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 84 = (1:ℝ) := (pick_no (r84 E) (valid E) h).trans (n22 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 135701923251742124860247040 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 9066943647109718810819584 k = true → prog.defR s u k := closed_sound (C := 9066943647109718810819584) (K := []) (N := [6, 7, 16]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l6 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.1.2.2.2.2.2.2.1))) (And.intro (ne_of (l7 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.1))) (And.intro (ne_of (add_of (r16 (eqs s u)) (t13 (eqs s u)) (t15 (eqs s u))) (LT.lt.ne' (add_pos (show (0:ℝ) < (c0 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.1.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.1.2.2.2.2.2.2.1))) (show (0:ℝ) < (c1 s u) from (div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.1.2.2.2.2.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/50:ℝ)) h.1.2.1)))))) trivial))) trivial
theorem V0 (h : Valid s u) : prog.defR s u 18 := dV h 18 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 68) (c := .gt) (a := 77) (b := 21) (x := 18) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 77 (by decide +kernel) (by decide +kernel)) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 82 := dV h 82 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 73) (c := .gt) (a := 77) (b := 21) (x := 82) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 77 (by decide +kernel) (by decide +kernel)) (dU s u 21 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 84 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 3 7 2 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 3) (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 2 then 1 else s j) (n := 3) (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 3) (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 3 7 2 Valid next := judged

#print axioms verdict
