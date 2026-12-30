import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract supersonic_mach_envelope, SHA-256 dbaac9eb18f207a8e3ce8d87ad7597e023191de537f6229ce880f4370c5594f8. `s j` are the states, `u k` the inputs:
(s 0) sine
(s 1) tangent
(s 2) invalid
(u 0) sound_speed
(u 1) age
(u 2) source_speed
-/

/-- next.sine -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) / (u 2))
/-- next.tangent -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 1) * (Real.sqrt (((u 2) - (u 0)) * ((u 2) + (u 0)))))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((300:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (360:ℝ)) ∧ ((1/8:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (2:ℝ)) ∧ ((400:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (800:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 3, [
    .una .rcp 5,
    .bin .mul 3 6,
    .lit 0x4072c00000000000 (300) 1,
    .bin .sub 8 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 9 10 11 10,
    .bin .sub 11 12,
    .lit 0x4076800000000000 (360) 1,
    .bin .sub 3 14,
    .ite .gt 15 10 10 13,
    .lit 0x3fc0000000000000 (1) 8,
    .bin .sub 17 4,
    .ite .gt 18 10 10 16,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 4 20,
    .ite .gt 21 10 10 19,
    .lit 0x4079000000000000 (400) 1,
    .bin .sub 23 5,
    .ite .gt 24 10 10 22,
    .lit 0x4089000000000000 (800) 1,
    .bin .sub 5 26,
    .ite .gt 27 10 10 25,
    .una .abs 2,
    .una .abs 3,
    .bin .add 29 30,
    .una .abs 4,
    .bin .add 31 32,
    .una .abs 5,
    .bin .add 33 34,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 36 35,
    .ite .gt 37 10 11 10,
    .una .neg 2,
    .ite .gt 39 10 10 38,
    .ite .gt 2 10 10 40,
    .ite .gt 41 10 28 10,
    .ite .gt 42 10 7 0,
    .bin .sub 5 3,
    .bin .add 3 5,
    .bin .mul 44 45,
    .una .sqrt 46,
    .bin .mul 4 47,
    .ite .gt 42 10 48 1,
    .ite .gt 42 10 10 11],
  [43, 49, 50], [⟨.ge, 2, 10⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 8⟩, ⟨.le, 3, 14⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 20⟩, ⟨.ge, 5, 23⟩, ⟨.le, 5, 26⟩]⟩

def B0 : List Node := [.una .rcp 5, .bin .mul 3 6, .lit 0x4072c00000000000 (300) 1, .bin .sub 8 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 9 10 11 10, .bin .sub 11 12, .lit 0x4076800000000000 (360) 1, .bin .sub 3 14, .ite .gt 15 10 10 13, .lit 0x3fc0000000000000 (1) 8, .bin .sub 17 4, .ite .gt 18 10 10 16, .lit 0x4000000000000000 (2) 1, .bin .sub 4 20, .ite .gt 21 10 10 19, .lit 0x4079000000000000 (400) 1, .bin .sub 23 5, .ite .gt 24 10 10 22, .lit 0x4089000000000000 (800) 1, .bin .sub 5 26, .ite .gt 27 10 10 25, .una .abs 2, .una .abs 3]
def B1 : List Node := [.bin .add 29 30, .una .abs 4, .bin .add 31 32, .una .abs 5, .bin .add 33 34, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 36 35, .ite .gt 37 10 11 10, .una .neg 2, .ite .gt 39 10 10 38, .ite .gt 2 10 10 40, .ite .gt 41 10 28 10, .ite .gt 42 10 7 0, .bin .sub 5 3, .bin .add 3 5, .bin .mul 44 45, .una .sqrt 46, .bin .mul 4 47, .ite .gt 42 10 48 1, .ite .gt 42 10 10 11]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 3, f k = s k
  input : ∀ k < 3, f (3 + k) = u k
  rows : Rows f T0 6
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 6 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 6 ∧ Rows f T1 31 := rows_append B0 T1 6 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 31 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 6 = (f 5)⁻¹ ∧ f 7 = f 3 * f 6 ∧ f 8 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 9 = f 8 - f 3 ∧ f 10 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 12 = sel (f 10 < f 9) (f 11) (f 10) ∧ f 13 = f 11 - f 12 ∧ f 14 = (((360) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = f 3 - f 14 ∧ f 16 = sel (f 10 < f 15) (f 10) (f 13) ∧ f 17 = (((1) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) ∧ f 18 = f 17 - f 4 ∧ f 19 = sel (f 10 < f 18) (f 10) (f 16) ∧ f 20 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 21 = f 4 - f 20 ∧ f 22 = sel (f 10 < f 21) (f 10) (f 19) ∧ f 23 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 24 = f 23 - f 5 ∧ f 25 = sel (f 10 < f 24) (f 10) (f 22) ∧ f 26 = (((800) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 5 - f 26 ∧ f 28 = sel (f 10 < f 27) (f 10) (f 25) ∧ f 29 = |f 2| ∧ f 30 = |f 3| ∧ True := (k0 E).1
theorem r6 (E : Eqs s u f) : f 6 = (f 5)⁻¹ := (S0 E).1
theorem r7 (E : Eqs s u f) : f 7 = f 3 * f 6 := (S0 E).2.1
theorem r8 (E : Eqs s u f) : f 8 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r9 (E : Eqs s u f) : f 9 = f 8 - f 3 := (S0 E).2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = sel (f 10 < f 9) (f 11) (f 10) := (S0 E).2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = f 11 - f 12 := (S0 E).2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((360) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 3 - f 14 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = sel (f 10 < f 15) (f 10) (f 13) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (((1) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 17 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = sel (f 10 < f 18) (f 10) (f 16) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 4 - f 20 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = sel (f 10 < f 21) (f 10) (f 19) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 23 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = sel (f 10 < f 24) (f 10) (f 22) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((800) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 5 - f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 10 < f 27) (f 10) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = |f 2| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = |f 3| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 31 = f 29 + f 30 ∧ f 32 = |f 4| ∧ f 33 = f 31 + f 32 ∧ f 34 = |f 5| ∧ f 35 = f 33 + f 34 ∧ f 36 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 37 = f 36 - f 35 ∧ f 38 = sel (f 10 < f 37) (f 11) (f 10) ∧ f 39 = -f 2 ∧ f 40 = sel (f 10 < f 39) (f 10) (f 38) ∧ f 41 = sel (f 10 < f 2) (f 10) (f 40) ∧ f 42 = sel (f 10 < f 41) (f 28) (f 10) ∧ f 43 = sel (f 10 < f 42) (f 7) (f 0) ∧ f 44 = f 5 - f 3 ∧ f 45 = f 3 + f 5 ∧ f 46 = f 44 * f 45 ∧ f 47 = √(f 46) ∧ f 48 = f 4 * f 47 ∧ f 49 = sel (f 10 < f 42) (f 48) (f 1) ∧ f 50 = sel (f 10 < f 42) (f 10) (f 11) ∧ True := a1 E
theorem r31 (E : Eqs s u f) : f 31 = f 29 + f 30 := (S1 E).1
theorem r32 (E : Eqs s u f) : f 32 = |f 4| := (S1 E).2.1
theorem r33 (E : Eqs s u f) : f 33 = f 31 + f 32 := (S1 E).2.2.1
theorem r34 (E : Eqs s u f) : f 34 = |f 5| := (S1 E).2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 33 + f 34 := (S1 E).2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 36 - f 35 := (S1 E).2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 10 < f 37) (f 11) (f 10) := (S1 E).2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 10 < f 39) (f 10) (f 38) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 10 < f 2) (f 10) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 10 < f 41) (f 28) (f 10) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 10 < f 42) (f 7) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 5 - f 3 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 3 + f 5 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 44 * f 45 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = √(f 46) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 4 * f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 10 < f 42) (f 48) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 10 < f 42) (f 10) (f 11) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem n8 (E : Eqs s u f) : f 8 = (300:ℝ) := lit_of (r8 E) (by norm_num)
theorem n10 (E : Eqs s u f) : f 10 = (0:ℝ) := lit_of (r10 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (1:ℝ) := lit_of (r11 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (360:ℝ) := lit_of (r14 E) (by norm_num)
theorem n17 (E : Eqs s u f) : f 17 = (1/8:ℝ) := lit_of (r17 E) (by norm_num)
theorem n20 (E : Eqs s u f) : f 20 = (2:ℝ) := lit_of (r20 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (400:ℝ) := lit_of (r23 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (800:ℝ) := lit_of (r26 E) (by norm_num)
theorem n36 (E : Eqs s u f) : f 36 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r36 E) (by norm_num)
def P12 (f : ℕ → ℝ) : Prop := (f 10 < f 9)
theorem b12 (E : Eqs s u f) : Says (f 12) (P12 f) := says_if (r12 E) (n11 E) (n10 E) Iff.rfl
def P13 (f : ℕ → ℝ) : Prop := ¬P12 f
theorem b13 (E : Eqs s u f) : Says (f 13) (P13 f) := says_not (r13 E) (n11 E) (b12 E)
def P16 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 15) ∧ P13 f
theorem b16 (E : Eqs s u f) : Says (f 16) (P16 f) := says_and_not (r16 E) Iff.rfl (n10 E) (b13 E)
def P19 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 18) ∧ P16 f
theorem b19 (E : Eqs s u f) : Says (f 19) (P19 f) := says_and_not (r19 E) Iff.rfl (n10 E) (b16 E)
def P22 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 21) ∧ P19 f
theorem b22 (E : Eqs s u f) : Says (f 22) (P22 f) := says_and_not (r22 E) Iff.rfl (n10 E) (b19 E)
def P25 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 24) ∧ P22 f
theorem b25 (E : Eqs s u f) : Says (f 25) (P25 f) := says_and_not (r25 E) Iff.rfl (n10 E) (b22 E)
def P28 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 27) ∧ P25 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n10 E) (b25 E)
def P38 (f : ℕ → ℝ) : Prop := (f 10 < f 37)
theorem b38 (E : Eqs s u f) : Says (f 38) (P38 f) := says_if (r38 E) (n11 E) (n10 E) Iff.rfl
def P40 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 39) ∧ P38 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_and_not (r40 E) Iff.rfl (n10 E) (b38 E)
def P41 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 2) ∧ P40 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n10 E) (b40 E)
def P42 (f : ℕ → ℝ) : Prop := P41 f ∧ P28 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and (r42 E) ((gt_zero (n10 E) rfl).trans (says_pos (b41 E))) (b28 E) (n10 E)
def P50 (f : ℕ → ℝ) : Prop := ¬P42 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_unless (r50 E) (n10 E) (n11 E) ((gt_zero (n10 E) rfl).trans (says_pos (b42 E)))
theorem g0 (E : Eqs s u f) : ¬(f 10 < f 9) ↔ ((300:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r9 E) (n8 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 10 < f 15) ↔ ((u 0) ≤ (360:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r15 E) (l3 E) (n14 E))))
theorem g2 (E : Eqs s u f) : ¬(f 10 < f 18) ↔ ((1/8:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r18 E) (n17 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 10 < f 21) ↔ ((u 1) ≤ (2:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r21 E) (l4 E) (n20 E))))
theorem g4 (E : Eqs s u f) : ¬(f 10 < f 24) ↔ ((400:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r24 E) (n23 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 10 < f 27) ↔ ((u 2) ≤ (800:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r27 E) (l5 E) (n26 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 10 < f 39) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff ((neg_of (r39 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 10 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m29 (E : Eqs s u f) (h : Valid s u) : f 29 ≤ (0:ℝ) := abs_le_of (r29 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m30 (E : Eqs s u f) (h : Valid s u) : f 30 ≤ (360:ℝ) := abs_le_of (r30 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (360:ℝ) := add_bound (r31 E) (m29 E h) (m30 E h) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (2:ℝ) := abs_le_of (r32 E) (l4 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (362:ℝ) := add_bound (r33 E) (m31 E h) (m32 E h) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (800:ℝ) := abs_le_of (r34 E) (l5 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m35 (E : Eqs s u f) (h : Valid s u) : f 35 ≤ (1162:ℝ) := add_bound (r35 E) (m33 E h) (m34 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P42 f) : Valid s u := by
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
  exact (And.intro (And.intro ((g0 E).1 q15) (And.intro ((g1 E).1 q14) (And.intro ((g2 E).1 q12) (And.intro ((g3 E).1 q10) (And.intro ((g4 E).1 q8) ((g5 E).1 q6)))))) (And.intro ((g6 E).1 q4) ((g7 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P42 f := by
  have v16 : P16 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v19 : P19 f := And.intro ((g2 E).2 h.1.2.2.1) v16
  have v22 : P22 f := And.intro ((g3 E).2 h.1.2.2.2.1) v19
  have v25 : P25 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v22
  have v28 : P28 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v25
  have v40 : P40 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n10 E) rfl).2 (fits (r37 E) (n36 E) (m35 E h) (by norm_num)))
  have v41 : P41 f := And.intro ((g7 E).2 h.2.2) v40
  have v42 : P42 f := And.intro v41 v28
  exact v42
theorem valid (E : Eqs s u f) : f 10 < f 42 ↔ Valid s u :=
  ((gt_zero (n10 E) rfl).trans (says_pos (b42 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t7 (E : Eqs s u f) : f 7 = (c0 s u) := ((mul_of (r7 E) (l3 E) (rcp_of (r6 E) (l5 E))).trans (e2 (u 0) (u 2)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 43 = (c0 s u) := (pick_yes (r43 E) (valid E) h).trans (t7 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 43 = (s 0) := (pick_no (r43 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 : ℝ) : ((x0 - x1) * (x1 + x0)) = ((x0 - x1) * (x0 + x1)) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (Real.sqrt (((u 2) - (u 0)) * ((u 2) + (u 0)))) := (sqrt_of (r47 E) ((mul_of (r46 E) (sub_of (r44 E) (l5 E) (l3 E)) (add_of (r45 E) (l3 E) (l5 E))).trans (e3 (u 2) (u 0))))
theorem t48 (E : Eqs s u f) : f 48 = (c1 s u) := (mul_of (r48 E) (l4 E) (t47 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 49 = (c1 s u) := (pick_yes (r49 E) (valid E) h).trans (t48 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 49 = (s 1) := (pick_no (r49 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 50 = (0:ℝ) := (pick_yes (r50 E) (valid E) h).trans (n10 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 50 = (1:ℝ) := (pick_no (r50 E) (valid E) h).trans (n11 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1257841302175488 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem e4 (x0 x1 : ℝ) (h0 : (300:ℝ) ≤ x1) (h1 : x1 ≤ (360:ℝ)) (h2 : (400:ℝ) ≤ x0) (h3 : x0 ≤ (800:ℝ)) : (0:ℝ) < (x0 - x1) := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), sq_nonneg (x0 * x0), sq_nonneg (x0 * x1), sq_nonneg (x1 * x1), sq_nonneg (x0 - x1)]
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 545357767377088 k = true → prog.defR s u k := closed_sound (C := 545357767377088) (K := []) (N := [5]) (R := [46]) wf (by decide +kernel) trivial (And.intro (ne_of (l5 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (400:ℝ)) h.1.2.2.2.2.1))) trivial) (And.intro (nn_of (mul_of (r46 (eqs s u)) (sub_of (r44 (eqs s u)) (l5 (eqs s u)) (l3 (eqs s u))) (add_of (r45 (eqs s u)) (l3 (eqs s u)) (l5 (eqs s u)))) (le_of_lt (mul_pos (e4 (u 2) (u 0) h.1.1 h.1.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2) (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (300:ℝ)) h.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (400:ℝ)) h.1.2.2.2.2.1))))) trivial)
theorem V0 (h : Valid s u) : prog.defR s u 7 := dV h 7 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 37) (c := .gt) (a := 42) (b := 10) (x := 7) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 42 (by decide +kernel) (by decide +kernel)) (dU s u 10 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 48 := dV h 48 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 43) (c := .gt) (a := 42) (b := 10) (x := 48) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 42 (by decide +kernel) (by decide +kernel)) (dU s u 10 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 50 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 3 3 2 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 3) (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 2 then 1 else s j) (n := 3) (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 3) (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 3 3 2 Valid next := judged

#print axioms verdict
