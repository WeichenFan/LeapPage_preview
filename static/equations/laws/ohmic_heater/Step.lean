import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract ohmic_heater, SHA-256 d8ca291b7301ad0c1fe79e2b1e2cce6180dd1960fd2319b3597c8989396a68ad. `s j` are the states, `u k` the inputs:
(s 0) drop
(s 1) power
(s 2) work
(s 3) invalid
(u 0) resistance
(u 1) duration
(u 2) current
-/

/-- next.drop -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 0) * (u 2))
/-- next.power -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((u 0) * ((u 2) ^ 2))
/-- next.work -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 0) * ((u 2) ^ 2)) * (u 1))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1000:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (10:ℝ)) ∧ ((-10:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (10:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (c2 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨4, 3, [
    .bin .mul 4 6,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 8 4,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 9 10 8 10,
    .bin .sub 8 11,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 4 13,
    .ite .gt 14 10 10 12,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 16 5,
    .ite .gt 17 10 10 15,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 5 19,
    .ite .gt 20 10 10 18,
    .lit 0xc024000000000000 (-10) 1,
    .bin .sub 22 6,
    .ite .gt 23 10 10 21,
    .bin .sub 6 19,
    .ite .gt 25 10 10 24,
    .una .abs 3,
    .una .abs 4,
    .bin .add 27 28,
    .una .abs 5,
    .bin .add 29 30,
    .una .abs 6,
    .bin .add 31 32,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 34 33,
    .ite .gt 35 10 8 10,
    .una .neg 3,
    .ite .gt 37 10 10 36,
    .ite .gt 3 10 10 38,
    .ite .gt 39 10 26 10,
    .ite .gt 40 10 7 0,
    .bin .mul 6 6,
    .bin .mul 4 42,
    .ite .gt 40 10 43 1,
    .bin .mul 5 43,
    .ite .gt 40 10 45 2,
    .ite .gt 40 10 10 8,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976],
  [41, 44, 46, 47], [⟨.ge, 3, 10⟩, ⟨.le, 3, 10⟩, ⟨.ge, 4, 8⟩, ⟨.le, 4, 13⟩, ⟨.ge, 5, 48⟩, ⟨.le, 5, 19⟩, ⟨.ge, 6, 22⟩, ⟨.le, 6, 19⟩]⟩

def B0 : List Node := [.bin .mul 4 6, .lit 0x3ff0000000000000 (1) 1, .bin .sub 8 4, .lit 0x0000000000000000 (0) 1, .ite .gt 9 10 8 10, .bin .sub 8 11, .lit 0x408f400000000000 (1000) 1, .bin .sub 4 13, .ite .gt 14 10 10 12, .lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 16 5, .ite .gt 17 10 10 15, .lit 0x4024000000000000 (10) 1, .bin .sub 5 19, .ite .gt 20 10 10 18, .lit 0xc024000000000000 (-10) 1, .bin .sub 22 6, .ite .gt 23 10 10 21, .bin .sub 6 19, .ite .gt 25 10 10 24, .una .abs 3, .una .abs 4, .bin .add 27 28, .una .abs 5, .bin .add 29 30]
def B1 : List Node := [.una .abs 6, .bin .add 31 32, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 34 33, .ite .gt 35 10 8 10, .una .neg 3, .ite .gt 37 10 10 36, .ite .gt 3 10 10 38, .ite .gt 39 10 26 10, .ite .gt 40 10 7 0, .bin .mul 6 6, .bin .mul 4 42, .ite .gt 40 10 43 1, .bin .mul 5 43, .ite .gt 40 10 45 2, .ite .gt 40 10 10 8, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 4, f k = s k
  input : ∀ k < 3, f (4 + k) = u k
  rows : Rows f T0 7
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 7 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 7 ∧ Rows f T1 32 := rows_append B0 T1 7 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 32 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 7 = f 4 * f 6 ∧ f 8 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 9 = f 8 - f 4 ∧ f 10 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 11 = sel (f 10 < f 9) (f 8) (f 10) ∧ f 12 = f 8 - f 11 ∧ f 13 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 14 = f 4 - f 13 ∧ f 15 = sel (f 10 < f 14) (f 10) (f 12) ∧ f 16 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 17 = f 16 - f 5 ∧ f 18 = sel (f 10 < f 17) (f 10) (f 15) ∧ f 19 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = f 5 - f 19 ∧ f 21 = sel (f 10 < f 20) (f 10) (f 18) ∧ f 22 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = f 22 - f 6 ∧ f 24 = sel (f 10 < f 23) (f 10) (f 21) ∧ f 25 = f 6 - f 19 ∧ f 26 = sel (f 10 < f 25) (f 10) (f 24) ∧ f 27 = |f 3| ∧ f 28 = |f 4| ∧ f 29 = f 27 + f 28 ∧ f 30 = |f 5| ∧ f 31 = f 29 + f 30 ∧ True := (k0 E).1
theorem r7 (E : Eqs s u f) : f 7 = f 4 * f 6 := (S0 E).1
theorem r8 (E : Eqs s u f) : f 8 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.1
theorem r9 (E : Eqs s u f) : f 9 = f 8 - f 4 := (S0 E).2.2.1
theorem r10 (E : Eqs s u f) : f 10 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = sel (f 10 < f 9) (f 8) (f 10) := (S0 E).2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 8 - f 11 := (S0 E).2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = f 4 - f 13 := (S0 E).2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = sel (f 10 < f 14) (f 10) (f 12) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 16 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = sel (f 10 < f 17) (f 10) (f 15) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 5 - f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 10 < f 20) (f 10) (f 18) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 22 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 10 < f 23) (f 10) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 6 - f 19 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = sel (f 10 < f 25) (f 10) (f 24) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = |f 3| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = |f 4| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 27 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = |f 5| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 29 + f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 32 = |f 6| ∧ f 33 = f 31 + f 32 ∧ f 34 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 35 = f 34 - f 33 ∧ f 36 = sel (f 10 < f 35) (f 8) (f 10) ∧ f 37 = -f 3 ∧ f 38 = sel (f 10 < f 37) (f 10) (f 36) ∧ f 39 = sel (f 10 < f 3) (f 10) (f 38) ∧ f 40 = sel (f 10 < f 39) (f 26) (f 10) ∧ f 41 = sel (f 10 < f 40) (f 7) (f 0) ∧ f 42 = f 6 * f 6 ∧ f 43 = f 4 * f 42 ∧ f 44 = sel (f 10 < f 40) (f 43) (f 1) ∧ f 45 = f 5 * f 43 ∧ f 46 = sel (f 10 < f 40) (f 45) (f 2) ∧ f 47 = sel (f 10 < f 40) (f 10) (f 8) ∧ f 48 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ True := a1 E
theorem r32 (E : Eqs s u f) : f 32 = |f 6| := (S1 E).1
theorem r33 (E : Eqs s u f) : f 33 = f 31 + f 32 := (S1 E).2.1
theorem r34 (E : Eqs s u f) : f 34 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 34 - f 33 := (S1 E).2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 10 < f 35) (f 8) (f 10) := (S1 E).2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = -f 3 := (S1 E).2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = sel (f 10 < f 37) (f 10) (f 36) := (S1 E).2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 10 < f 3) (f 10) (f 38) := (S1 E).2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 10 < f 39) (f 26) (f 10) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 10 < f 40) (f 7) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 6 * f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 4 * f 42 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 10 < f 40) (f 43) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 5 * f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 10 < f 40) (f 45) (f 2) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 10 < f 40) (f 10) (f 8) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 0) := E.input 0 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 1) := E.input 1 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 2) := E.input 2 (by decide)
theorem n8 (E : Eqs s u f) : f 8 = (1:ℝ) := lit_of (r8 E) (by norm_num)
theorem n10 (E : Eqs s u f) : f 10 = (0:ℝ) := lit_of (r10 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (1000:ℝ) := lit_of (r13 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (1/1000:ℝ) := lit_of (r16 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (10:ℝ) := lit_of (r19 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (-10:ℝ) := lit_of (r22 E) (by norm_num)
theorem n34 (E : Eqs s u f) : f 34 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r34 E) (by norm_num)
theorem n48 (E : Eqs s u f) : f 48 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r48 E) (by norm_num)
def P11 (f : ℕ → ℝ) : Prop := (f 10 < f 9)
theorem b11 (E : Eqs s u f) : Says (f 11) (P11 f) := says_if (r11 E) (n8 E) (n10 E) Iff.rfl
def P12 (f : ℕ → ℝ) : Prop := ¬P11 f
theorem b12 (E : Eqs s u f) : Says (f 12) (P12 f) := says_not (r12 E) (n8 E) (b11 E)
def P15 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 14) ∧ P12 f
theorem b15 (E : Eqs s u f) : Says (f 15) (P15 f) := says_and_not (r15 E) Iff.rfl (n10 E) (b12 E)
def P18 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 17) ∧ P15 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_and_not (r18 E) Iff.rfl (n10 E) (b15 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 20) ∧ P18 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n10 E) (b18 E)
def P24 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 23) ∧ P21 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_and_not (r24 E) Iff.rfl (n10 E) (b21 E)
def P26 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 25) ∧ P24 f
theorem b26 (E : Eqs s u f) : Says (f 26) (P26 f) := says_and_not (r26 E) Iff.rfl (n10 E) (b24 E)
def P36 (f : ℕ → ℝ) : Prop := (f 10 < f 35)
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_if (r36 E) (n8 E) (n10 E) Iff.rfl
def P38 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 37) ∧ P36 f
theorem b38 (E : Eqs s u f) : Says (f 38) (P38 f) := says_and_not (r38 E) Iff.rfl (n10 E) (b36 E)
def P39 (f : ℕ → ℝ) : Prop := ¬(f 10 < f 3) ∧ P38 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n10 E) (b38 E)
def P40 (f : ℕ → ℝ) : Prop := P39 f ∧ P26 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_and (r40 E) ((gt_zero (n10 E) rfl).trans (says_pos (b39 E))) (b26 E) (n10 E)
def P47 (f : ℕ → ℝ) : Prop := ¬P40 f
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_unless (r47 E) (n10 E) (n8 E) ((gt_zero (n10 E) rfl).trans (says_pos (b40 E)))
theorem g0 (E : Eqs s u f) : ¬(f 10 < f 9) ↔ ((1:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r9 E) (n8 E) (l4 E))))
theorem g1 (E : Eqs s u f) : ¬(f 10 < f 14) ↔ ((u 0) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r14 E) (l4 E) (n13 E))))
theorem g2 (E : Eqs s u f) : ¬(f 10 < f 17) ↔ ((1/1000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r17 E) (n16 E) (l5 E))))
theorem g3 (E : Eqs s u f) : ¬(f 10 < f 20) ↔ ((u 1) ≤ (10:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r20 E) (l5 E) (n19 E))))
theorem g4 (E : Eqs s u f) : ¬(f 10 < f 23) ↔ ((-10:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r23 E) (n22 E) (l6 E))))
theorem g5 (E : Eqs s u f) : ¬(f 10 < f 25) ↔ ((u 2) ≤ (10:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff (sub_of (r25 E) (l6 E) (n19 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 10 < f 37) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff ((neg_of (r37 E) (l3 E)).trans (e0 (s 3)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 10 < f 3) ↔ ((s 3) ≤ (0:ℝ)) := ((not_congr (gt_zero (n10 E) rfl)).trans (le_iff ((l3 E).trans (e1 (s 3)))))
theorem m27 (E : Eqs s u f) (h : Valid s u) : f 27 ≤ (0:ℝ) := abs_le_of (r27 E) (l3 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m28 (E : Eqs s u f) (h : Valid s u) : f 28 ≤ (1000:ℝ) := abs_le_of (r28 E) (l4 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m29 (E : Eqs s u f) (h : Valid s u) : f 29 ≤ (1000:ℝ) := add_bound (r29 E) (m27 E h) (m28 E h) (by norm_num)
theorem m30 (E : Eqs s u f) (h : Valid s u) : f 30 ≤ (10:ℝ) := abs_le_of (r30 E) (l5 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (1010:ℝ) := add_bound (r31 E) (m29 E h) (m30 E h) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (10:ℝ) := abs_le_of (r32 E) (l6 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (1020:ℝ) := add_bound (r33 E) (m31 E h) (m32 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P40 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P40 f := by
  have v15 : P15 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v18 : P18 f := And.intro ((g2 E).2 h.1.2.2.1) v15
  have v21 : P21 f := And.intro ((g3 E).2 h.1.2.2.2.1) v18
  have v24 : P24 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v21
  have v26 : P26 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v24
  have v38 : P38 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n10 E) rfl).2 (fits (r35 E) (n34 E) (m33 E h) (by norm_num)))
  have v39 : P39 f := And.intro ((g7 E).2 h.2.2) v38
  have v40 : P40 f := And.intro v39 v26
  exact v40
theorem valid (E : Eqs s u f) : f 10 < f 40 ↔ Valid s u :=
  ((gt_zero (n10 E) rfl).trans (says_pos (b40 E))).trans ⟨back E, forth E⟩
theorem t7 (E : Eqs s u f) : f 7 = (c0 s u) := (mul_of (r7 E) (l4 E) (l6 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 41 = (c0 s u) := (pick_yes (r41 E) (valid E) h).trans (t7 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 41 = (s 0) := (pick_no (r41 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 3 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e2 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t43 (E : Eqs s u f) : f 43 = (c1 s u) := ((mul_of (r43 E) (l4 E) (mul_of (r42 E) (l6 E) (l6 E))).trans (e2 (u 0) (u 2)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 44 = (c1 s u) := (pick_yes (r44 E) (valid E) h).trans (t43 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 44 = (s 1) := (pick_no (r44 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 3 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 x2 : ℝ) : (x0 * (x1 * (x2 ^ 2))) = ((x1 * (x2 ^ 2)) * x0) := by field_identity
theorem t45 (E : Eqs s u f) : f 45 = (c2 s u) := ((mul_of (r45 E) (l5 E) (t43 E)).trans (e3 (u 1) (u 0) (u 2)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 46 = (c2 s u) := (pick_yes (r46 E) (valid E) h).trans (t45 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 46 = (s 2) := (pick_no (r46 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 3 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 47 = (0:ℝ) := (pick_yes (r47 E) (valid E) h).trans (n10 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 47 = (1:ℝ) := (pick_no (r47 E) (valid E) h).trans (n8 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 3 then 1 else s 3 := (w3 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 562949953421184 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := (dU s u 41 (by decide +kernel) (by decide +kernel))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 44 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 46 (by decide +kernel) (by decide +kernel))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 47 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 4 3 3 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 3 then 1 else s j) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 4) (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 4 3 3 Valid next := judged

#print axioms verdict
