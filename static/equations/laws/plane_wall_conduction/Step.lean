import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract plane_wall_conduction, SHA-256 2a3a83bd38fe7ce01e210b1eb136260e71771af25777daf8b26d131bc1af713a. `s j` are the states, `u k` the inputs:
(s 0) flux
(s 1) heat_rate
(s 2) conductance
(s 3) invalid
(u 0) area
(u 1) depth
(u 2) conductivity
(u 3) left
(u 4) right
-/

/-- next.flux -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 2) * ((u 3) - (u 4))) / (u 1))
/-- next.heat_rate -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((((u 0) * (u 2)) * ((u 3) - (u 4))) / (u 1))
/-- next.conductance -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) * (u 2)) / (u 1))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1/4:ℝ)) ∧ ((1/50:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (10:ℝ)) ∧ ((250:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (500:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((250:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (500:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (c2 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨4, 5, [
    .bin .sub 7 8,
    .bin .mul 6 9,
    .una .rcp 5,
    .bin .mul 10 11,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 13 4,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 14 15 16 15,
    .bin .sub 16 17,
    .bin .sub 4 16,
    .ite .gt 19 15 15 18,
    .bin .sub 13 5,
    .ite .gt 21 15 15 20,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 5 23,
    .ite .gt 24 15 15 22,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 26 6,
    .ite .gt 27 15 15 25,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 6 29,
    .ite .gt 30 15 15 28,
    .lit 0x406f400000000000 (250) 1,
    .bin .sub 32 7,
    .ite .gt 33 15 15 31,
    .lit 0x407f400000000000 (500) 1,
    .bin .sub 7 35,
    .ite .gt 36 15 15 34,
    .bin .sub 32 8,
    .ite .gt 38 15 15 37,
    .bin .sub 8 35,
    .ite .gt 40 15 15 39,
    .una .abs 3,
    .una .abs 4,
    .bin .add 42 43,
    .una .abs 5,
    .bin .add 44 45,
    .una .abs 6,
    .bin .add 46 47,
    .una .abs 7,
    .bin .add 48 49,
    .una .abs 8,
    .bin .add 50 51,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 53 52,
    .ite .gt 54 15 16 15,
    .una .neg 3,
    .ite .gt 56 15 15 55,
    .ite .gt 3 15 15 57,
    .ite .gt 58 15 41 15,
    .ite .gt 59 15 12 0,
    .bin .mul 4 6,
    .bin .mul 9 61,
    .bin .mul 11 62,
    .ite .gt 59 15 63 1,
    .bin .mul 11 61,
    .ite .gt 59 15 65 2,
    .ite .gt 59 15 15 16,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744],
  [60, 64, 66, 67], [⟨.ge, 3, 15⟩, ⟨.le, 3, 15⟩, ⟨.ge, 4, 68⟩, ⟨.le, 4, 16⟩, ⟨.ge, 5, 68⟩, ⟨.le, 5, 23⟩, ⟨.ge, 6, 69⟩, ⟨.le, 6, 29⟩, ⟨.ge, 7, 32⟩, ⟨.le, 7, 35⟩, ⟨.ge, 8, 32⟩, ⟨.le, 8, 35⟩]⟩

def B0 : List Node := [.bin .sub 7 8, .bin .mul 6 9, .una .rcp 5, .bin .mul 10 11, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 13 4, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 14 15 16 15, .bin .sub 16 17, .bin .sub 4 16, .ite .gt 19 15 15 18, .bin .sub 13 5, .ite .gt 21 15 15 20, .lit 0x3fd0000000000000 (1) 4, .bin .sub 5 23, .ite .gt 24 15 15 22, .lit 0x3f947ae147ae147b (1) 50, .bin .sub 26 6, .ite .gt 27 15 15 25, .lit 0x4024000000000000 (10) 1, .bin .sub 6 29, .ite .gt 30 15 15 28, .lit 0x406f400000000000 (250) 1, .bin .sub 32 7]
def B1 : List Node := [.ite .gt 33 15 15 31, .lit 0x407f400000000000 (500) 1, .bin .sub 7 35, .ite .gt 36 15 15 34, .bin .sub 32 8, .ite .gt 38 15 15 37, .bin .sub 8 35, .ite .gt 40 15 15 39, .una .abs 3, .una .abs 4, .bin .add 42 43, .una .abs 5, .bin .add 44 45, .una .abs 6, .bin .add 46 47, .una .abs 7, .bin .add 48 49, .una .abs 8, .bin .add 50 51, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 53 52, .ite .gt 54 15 16 15, .una .neg 3, .ite .gt 56 15 15 55, .ite .gt 3 15 15 57]
def B2 : List Node := [.ite .gt 58 15 41 15, .ite .gt 59 15 12 0, .bin .mul 4 6, .bin .mul 9 61, .bin .mul 11 62, .ite .gt 59 15 63 1, .bin .mul 11 61, .ite .gt 59 15 65 2, .ite .gt 59 15 15 16, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744]
def T2 : List Node := B2
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 4, f k = s k
  input : ∀ k < 5, f (4 + k) = u k
  rows : Rows f T0 9
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 9 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 9 ∧ Rows f T1 34 := rows_append B0 T1 9 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 34 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 34 ∧ Rows f T2 59 := rows_append B1 T2 34 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 59 := (k1 E).2
theorem S0 (E : Eqs s u f) : f 9 = f 7 - f 8 ∧ f 10 = f 6 * f 9 ∧ f 11 = (f 5)⁻¹ ∧ f 12 = f 10 * f 11 ∧ f 13 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 14 = f 13 - f 4 ∧ f 15 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 16 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 17 = sel (f 15 < f 14) (f 16) (f 15) ∧ f 18 = f 16 - f 17 ∧ f 19 = f 4 - f 16 ∧ f 20 = sel (f 15 < f 19) (f 15) (f 18) ∧ f 21 = f 13 - f 5 ∧ f 22 = sel (f 15 < f 21) (f 15) (f 20) ∧ f 23 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 24 = f 5 - f 23 ∧ f 25 = sel (f 15 < f 24) (f 15) (f 22) ∧ f 26 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 27 = f 26 - f 6 ∧ f 28 = sel (f 15 < f 27) (f 15) (f 25) ∧ f 29 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 30 = f 6 - f 29 ∧ f 31 = sel (f 15 < f 30) (f 15) (f 28) ∧ f 32 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 33 = f 32 - f 7 ∧ True := (k0 E).1
theorem r9 (E : Eqs s u f) : f 9 = f 7 - f 8 := (S0 E).1
theorem r10 (E : Eqs s u f) : f 10 = f 6 * f 9 := (S0 E).2.1
theorem r11 (E : Eqs s u f) : f 11 = (f 5)⁻¹ := (S0 E).2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 10 * f 11 := (S0 E).2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = f 13 - f 4 := (S0 E).2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = sel (f 15 < f 14) (f 16) (f 15) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 16 - f 17 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 4 - f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = sel (f 15 < f 19) (f 15) (f 18) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 13 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 15 < f 21) (f 15) (f 20) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 5 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = sel (f 15 < f 24) (f 15) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 15 < f 27) (f 15) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 6 - f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = sel (f 15 < f 30) (f 15) (f 28) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = (((250) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 32 - f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 34 = sel (f 15 < f 33) (f 15) (f 31) ∧ f 35 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 36 = f 7 - f 35 ∧ f 37 = sel (f 15 < f 36) (f 15) (f 34) ∧ f 38 = f 32 - f 8 ∧ f 39 = sel (f 15 < f 38) (f 15) (f 37) ∧ f 40 = f 8 - f 35 ∧ f 41 = sel (f 15 < f 40) (f 15) (f 39) ∧ f 42 = |f 3| ∧ f 43 = |f 4| ∧ f 44 = f 42 + f 43 ∧ f 45 = |f 5| ∧ f 46 = f 44 + f 45 ∧ f 47 = |f 6| ∧ f 48 = f 46 + f 47 ∧ f 49 = |f 7| ∧ f 50 = f 48 + f 49 ∧ f 51 = |f 8| ∧ f 52 = f 50 + f 51 ∧ f 53 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 54 = f 53 - f 52 ∧ f 55 = sel (f 15 < f 54) (f 16) (f 15) ∧ f 56 = -f 3 ∧ f 57 = sel (f 15 < f 56) (f 15) (f 55) ∧ f 58 = sel (f 15 < f 3) (f 15) (f 57) ∧ True := (k1 E).1
theorem r34 (E : Eqs s u f) : f 34 = sel (f 15 < f 33) (f 15) (f 31) := (S1 E).1
theorem r35 (E : Eqs s u f) : f 35 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r36 (E : Eqs s u f) : f 36 = f 7 - f 35 := (S1 E).2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 15 < f 36) (f 15) (f 34) := (S1 E).2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 32 - f 8 := (S1 E).2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 15 < f 38) (f 15) (f 37) := (S1 E).2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 8 - f 35 := (S1 E).2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 15 < f 40) (f 15) (f 39) := (S1 E).2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = |f 3| := (S1 E).2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = |f 4| := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 42 + f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = |f 5| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 44 + f 45 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = |f 6| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 46 + f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = |f 7| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 48 + f 49 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = |f 8| := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 50 + f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 53 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 15 < f 54) (f 16) (f 15) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = -f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 15 < f 56) (f 15) (f 55) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 15 < f 3) (f 15) (f 57) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 59 = sel (f 15 < f 58) (f 41) (f 15) ∧ f 60 = sel (f 15 < f 59) (f 12) (f 0) ∧ f 61 = f 4 * f 6 ∧ f 62 = f 9 * f 61 ∧ f 63 = f 11 * f 62 ∧ f 64 = sel (f 15 < f 59) (f 63) (f 1) ∧ f 65 = f 11 * f 61 ∧ f 66 = sel (f 15 < f 59) (f 65) (f 2) ∧ f 67 = sel (f 15 < f 59) (f 15) (f 16) ∧ f 68 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 69 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := a2 E
theorem r59 (E : Eqs s u f) : f 59 = sel (f 15 < f 58) (f 41) (f 15) := (S2 E).1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 15 < f 59) (f 12) (f 0) := (S2 E).2.1
theorem r61 (E : Eqs s u f) : f 61 = f 4 * f 6 := (S2 E).2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 9 * f 61 := (S2 E).2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 11 * f 62 := (S2 E).2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 15 < f 59) (f 63) (f 1) := (S2 E).2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 11 * f 61 := (S2 E).2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = sel (f 15 < f 59) (f 65) (f 2) := (S2 E).2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 15 < f 59) (f 15) (f 16) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 0) := E.input 0 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 1) := E.input 1 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 2) := E.input 2 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 3) := E.input 3 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 4) := E.input 4 (by decide)
theorem n13 (E : Eqs s u f) : f 13 = (1/1000:ℝ) := lit_of (r13 E) (by norm_num)
theorem n15 (E : Eqs s u f) : f 15 = (0:ℝ) := lit_of (r15 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (1:ℝ) := lit_of (r16 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (1/4:ℝ) := lit_of (r23 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (1/50:ℝ) := lit_of (r26 E) (by norm_num)
theorem n29 (E : Eqs s u f) : f 29 = (10:ℝ) := lit_of (r29 E) (by norm_num)
theorem n32 (E : Eqs s u f) : f 32 = (250:ℝ) := lit_of (r32 E) (by norm_num)
theorem n35 (E : Eqs s u f) : f 35 = (500:ℝ) := lit_of (r35 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r53 E) (by norm_num)
theorem n68 (E : Eqs s u f) : f 68 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r68 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (5764607523034235/288230376151711744:ℝ) := lit_of (r69 E) (by norm_num)
def P17 (f : ℕ → ℝ) : Prop := (f 15 < f 14)
theorem b17 (E : Eqs s u f) : Says (f 17) (P17 f) := says_if (r17 E) (n16 E) (n15 E) Iff.rfl
def P18 (f : ℕ → ℝ) : Prop := ¬P17 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_not (r18 E) (n16 E) (b17 E)
def P20 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 19) ∧ P18 f
theorem b20 (E : Eqs s u f) : Says (f 20) (P20 f) := says_and_not (r20 E) Iff.rfl (n15 E) (b18 E)
def P22 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 21) ∧ P20 f
theorem b22 (E : Eqs s u f) : Says (f 22) (P22 f) := says_and_not (r22 E) Iff.rfl (n15 E) (b20 E)
def P25 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 24) ∧ P22 f
theorem b25 (E : Eqs s u f) : Says (f 25) (P25 f) := says_and_not (r25 E) Iff.rfl (n15 E) (b22 E)
def P28 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 27) ∧ P25 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n15 E) (b25 E)
def P31 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 30) ∧ P28 f
theorem b31 (E : Eqs s u f) : Says (f 31) (P31 f) := says_and_not (r31 E) Iff.rfl (n15 E) (b28 E)
def P34 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 33) ∧ P31 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_and_not (r34 E) Iff.rfl (n15 E) (b31 E)
def P37 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 36) ∧ P34 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_and_not (r37 E) Iff.rfl (n15 E) (b34 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 38) ∧ P37 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n15 E) (b37 E)
def P41 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 40) ∧ P39 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n15 E) (b39 E)
def P55 (f : ℕ → ℝ) : Prop := (f 15 < f 54)
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_if (r55 E) (n16 E) (n15 E) Iff.rfl
def P57 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 56) ∧ P55 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and_not (r57 E) Iff.rfl (n15 E) (b55 E)
def P58 (f : ℕ → ℝ) : Prop := ¬(f 15 < f 3) ∧ P57 f
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_and_not (r58 E) Iff.rfl (n15 E) (b57 E)
def P59 (f : ℕ → ℝ) : Prop := P58 f ∧ P41 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_and (r59 E) ((gt_zero (n15 E) rfl).trans (says_pos (b58 E))) (b41 E) (n15 E)
def P67 (f : ℕ → ℝ) : Prop := ¬P59 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_unless (r67 E) (n15 E) (n16 E) ((gt_zero (n15 E) rfl).trans (says_pos (b59 E)))
theorem g0 (E : Eqs s u f) : ¬(f 15 < f 14) ↔ ((1/1000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r14 E) (n13 E) (l4 E))))
theorem g1 (E : Eqs s u f) : ¬(f 15 < f 19) ↔ ((u 0) ≤ (1:ℝ)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r19 E) (l4 E) (n16 E))))
theorem g2 (E : Eqs s u f) : ¬(f 15 < f 21) ↔ ((1/1000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r21 E) (n13 E) (l5 E))))
theorem g3 (E : Eqs s u f) : ¬(f 15 < f 24) ↔ ((u 1) ≤ (1/4:ℝ)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r24 E) (l5 E) (n23 E))))
theorem g4 (E : Eqs s u f) : ¬(f 15 < f 27) ↔ ((1/50:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r27 E) (n26 E) (l6 E))))
theorem g5 (E : Eqs s u f) : ¬(f 15 < f 30) ↔ ((u 2) ≤ (10:ℝ)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r30 E) (l6 E) (n29 E))))
theorem g6 (E : Eqs s u f) : ¬(f 15 < f 33) ↔ ((250:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r33 E) (n32 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 15 < f 36) ↔ ((u 3) ≤ (500:ℝ)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r36 E) (l7 E) (n35 E))))
theorem g8 (E : Eqs s u f) : ¬(f 15 < f 38) ↔ ((250:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r38 E) (n32 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 15 < f 40) ↔ ((u 4) ≤ (500:ℝ)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff (sub_of (r40 E) (l8 E) (n35 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g10 (E : Eqs s u f) : ¬(f 15 < f 56) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff ((neg_of (r56 E) (l3 E)).trans (e0 (s 3)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g11 (E : Eqs s u f) : ¬(f 15 < f 3) ↔ ((s 3) ≤ (0:ℝ)) := ((not_congr (gt_zero (n15 E) rfl)).trans (le_iff ((l3 E).trans (e1 (s 3)))))
theorem m42 (E : Eqs s u f) (h : Valid s u) : f 42 ≤ (0:ℝ) := abs_le_of (r42 E) (l3 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m43 (E : Eqs s u f) (h : Valid s u) : f 43 ≤ (1:ℝ) := abs_le_of (r43 E) (l4 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m44 (E : Eqs s u f) (h : Valid s u) : f 44 ≤ (1:ℝ) := add_bound (r44 E) (m42 E h) (m43 E h) (by norm_num)
theorem m45 (E : Eqs s u f) (h : Valid s u) : f 45 ≤ (1/4:ℝ) := abs_le_of (r45 E) (l5 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m46 (E : Eqs s u f) (h : Valid s u) : f 46 ≤ (5/4:ℝ) := add_bound (r46 E) (m44 E h) (m45 E h) (by norm_num)
theorem m47 (E : Eqs s u f) (h : Valid s u) : f 47 ≤ (10:ℝ) := abs_le_of (r47 E) (l6 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m48 (E : Eqs s u f) (h : Valid s u) : f 48 ≤ (45/4:ℝ) := add_bound (r48 E) (m46 E h) (m47 E h) (by norm_num)
theorem m49 (E : Eqs s u f) (h : Valid s u) : f 49 ≤ (500:ℝ) := abs_le_of (r49 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m50 (E : Eqs s u f) (h : Valid s u) : f 50 ≤ (2045/4:ℝ) := add_bound (r50 E) (m48 E h) (m49 E h) (by norm_num)
theorem m51 (E : Eqs s u f) (h : Valid s u) : f 51 ≤ (500:ℝ) := abs_le_of (r51 E) (l8 E) h.1.2.1 h.1.2.2 (by norm_num) (by norm_num)
theorem m52 (E : Eqs s u f) (h : Valid s u) : f 52 ≤ (4045/4:ℝ) := add_bound (r52 E) (m50 E h) (m51 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P59 f) : Valid s u := by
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
  exact (And.intro (And.intro (And.intro ((g0 E).1 q23) (And.intro ((g1 E).1 q22) (And.intro ((g2 E).1 q20) (And.intro ((g3 E).1 q18) (And.intro ((g4 E).1 q16) (And.intro ((g5 E).1 q14) (And.intro ((g6 E).1 q12) ((g7 E).1 q10)))))))) (And.intro ((g8 E).1 q8) ((g9 E).1 q6))) (And.intro ((g10 E).1 q4) ((g11 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P59 f := by
  have v20 : P20 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v22 : P22 f := And.intro ((g2 E).2 h.1.1.2.2.1) v20
  have v25 : P25 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v22
  have v28 : P28 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v25
  have v31 : P31 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v28
  have v34 : P34 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v31
  have v37 : P37 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v34
  have v39 : P39 f := And.intro ((g8 E).2 h.1.2.1) v37
  have v41 : P41 f := And.intro ((g9 E).2 h.1.2.2) v39
  have v57 : P57 f := And.intro ((g10 E).2 h.2.1) ((gt_zero (n15 E) rfl).2 (fits (r54 E) (n53 E) (m52 E h) (by norm_num)))
  have v58 : P58 f := And.intro ((g11 E).2 h.2.2) v57
  have v59 : P59 f := And.intro v58 v41
  exact v59
theorem valid (E : Eqs s u f) : f 15 < f 59 ↔ Valid s u :=
  ((gt_zero (n15 E) rfl).trans (says_pos (b59 E))).trans ⟨back E, forth E⟩
noncomputable def p9 (s u : ℕ → ℝ) : ℝ := ((u 3) - (u 4))
theorem t9 (E : Eqs s u f) : f 9 = (p9 s u) := (sub_of (r9 E) (l7 E) (l8 E))
noncomputable def p11 (s u : ℕ → ℝ) : ℝ := ((u 1)⁻¹)
theorem t11 (E : Eqs s u f) : f 11 = (p11 s u) := (rcp_of (r11 E) (l5 E))
theorem e2 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 - x2)) * (x3⁻¹)) = ((x0 * (x1 - x2)) / x3) := by field_identity
theorem t12 (E : Eqs s u f) : f 12 = (c0 s u) := ((mul_of (r12 E) (mul_of (r10 E) (l6 E) (t9 E)) (t11 E)).trans (e2 (u 2) (u 3) (u 4) (u 1)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 60 = (c0 s u) := (pick_yes (r60 E) (valid E) h).trans (t12 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 60 = (s 0) := (pick_no (r60 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 3 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p61 (s u : ℕ → ℝ) : ℝ := ((u 0) * (u 2))
theorem t61 (E : Eqs s u f) : f 61 = (p61 s u) := (mul_of (r61 E) (l4 E) (l6 E))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : ((x0⁻¹) * ((x1 - x2) * (x3 * x4))) = (((x3 * x4) * (x1 - x2)) / x0) := by field_identity
theorem t63 (E : Eqs s u f) : f 63 = (c1 s u) := ((mul_of (r63 E) (t11 E) (mul_of (r62 E) (t9 E) (t61 E))).trans (e3 (u 1) (u 3) (u 4) (u 0) (u 2)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 64 = (c1 s u) := (pick_yes (r64 E) (valid E) h).trans (t63 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 64 = (s 1) := (pick_no (r64 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 3 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 x2 : ℝ) : ((x0⁻¹) * (x1 * x2)) = ((x1 * x2) / x0) := by field_identity
theorem t65 (E : Eqs s u f) : f 65 = (c2 s u) := ((mul_of (r65 E) (t11 E) (t61 E)).trans (e4 (u 1) (u 0) (u 2)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 66 = (c2 s u) := (pick_yes (r66 E) (valid E) h).trans (t65 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 66 = (s 2) := (pick_no (r66 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 3 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 67 = (0:ℝ) := (pick_yes (r67 E) (valid E) h).trans (n15 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 67 = (1:ℝ) := (pick_no (r67 E) (valid E) h).trans (n16 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 3 then 1 else s 3 := (w3 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1041088118659982812672 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 53034389211914968576 k = true → prog.defR s u k := closed_sound (C := 53034389211914968576) (K := []) (N := [5]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l5 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000:ℝ)) h.1.1.2.2.1))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 12 := dV h 12 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 51) (c := .gt) (a := 59) (b := 15) (x := 12) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 59 (by decide +kernel) (by decide +kernel)) (dU s u 15 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 63 := dV h 63 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 55) (c := .gt) (a := 59) (b := 15) (x := 63) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 59 (by decide +kernel) (by decide +kernel)) (dU s u 15 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 65 := dV h 65 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 57) (c := .gt) (a := 59) (b := 15) (x := 65) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 59 (by decide +kernel) (by decide +kernel)) (dU s u 15 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 67 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 4 5 3 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 3 then 1 else s j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 4 5 3 Valid next := judged

#print axioms verdict
