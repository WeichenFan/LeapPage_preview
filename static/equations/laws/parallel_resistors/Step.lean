import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract parallel_resistors, SHA-256 1a8c490775f7bf468f90e9aea07270b89f2acbc4d0d36dc4a5e242aa403962bc. `s j` are the states, `u k` the inputs:
(s 0) equivalent
(s 1) total
(s 2) first
(s 3) second
(s 4) invalid
(u 0) ra
(u 1) rb
(u 2) voltage
-/

/-- next.equivalent -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 0) * (u 1)) / ((u 0) + (u 1)))
/-- next.total -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 2) / (u 0)) + ((u 2) / (u 1)))
/-- next.first -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 2) / (u 0))
/-- next.second -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((u 2) / (u 1))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1000:ℝ)) ∧ ((1:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1000:ℝ)) ∧ ((-48:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (48:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (c2 s u), (c3 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨5, 3, [
    .bin .mul 5 6,
    .bin .add 5 6,
    .una .rcp 9,
    .bin .mul 8 10,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 12 5,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 13 14 12 14,
    .bin .sub 12 15,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 5 17,
    .ite .gt 18 14 14 16,
    .bin .sub 12 6,
    .ite .gt 20 14 14 19,
    .bin .sub 6 17,
    .ite .gt 22 14 14 21,
    .lit 0x4048000000000000 (48) 1,
    .lit 0xc048000000000000 (-48) 1,
    .bin .sub 25 7,
    .ite .gt 26 14 14 23,
    .bin .sub 7 24,
    .ite .gt 28 14 14 27,
    .una .abs 4,
    .una .abs 5,
    .bin .add 30 31,
    .una .abs 6,
    .bin .add 32 33,
    .una .abs 7,
    .bin .add 34 35,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 37 36,
    .ite .gt 38 14 12 14,
    .una .neg 4,
    .ite .gt 40 14 14 39,
    .ite .gt 4 14 14 41,
    .ite .gt 42 14 29 14,
    .ite .gt 43 14 11 0,
    .una .rcp 5,
    .bin .mul 7 45,
    .una .rcp 6,
    .bin .mul 7 47,
    .bin .add 46 48,
    .ite .gt 43 14 49 1,
    .ite .gt 43 14 46 2,
    .ite .gt 43 14 48 3,
    .ite .gt 43 14 14 12],
  [44, 50, 51, 52, 53], [⟨.ge, 4, 14⟩, ⟨.le, 4, 14⟩, ⟨.ge, 5, 12⟩, ⟨.le, 5, 17⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 17⟩, ⟨.ge, 7, 25⟩, ⟨.le, 7, 24⟩]⟩

def B0 : List Node := [.bin .mul 5 6, .bin .add 5 6, .una .rcp 9, .bin .mul 8 10, .lit 0x3ff0000000000000 (1) 1, .bin .sub 12 5, .lit 0x0000000000000000 (0) 1, .ite .gt 13 14 12 14, .bin .sub 12 15, .lit 0x408f400000000000 (1000) 1, .bin .sub 5 17, .ite .gt 18 14 14 16, .bin .sub 12 6, .ite .gt 20 14 14 19, .bin .sub 6 17, .ite .gt 22 14 14 21, .lit 0x4048000000000000 (48) 1, .lit 0xc048000000000000 (-48) 1, .bin .sub 25 7, .ite .gt 26 14 14 23, .bin .sub 7 24, .ite .gt 28 14 14 27, .una .abs 4, .una .abs 5, .bin .add 30 31]
def B1 : List Node := [.una .abs 6, .bin .add 32 33, .una .abs 7, .bin .add 34 35, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 37 36, .ite .gt 38 14 12 14, .una .neg 4, .ite .gt 40 14 14 39, .ite .gt 4 14 14 41, .ite .gt 42 14 29 14, .ite .gt 43 14 11 0, .una .rcp 5, .bin .mul 7 45, .una .rcp 6, .bin .mul 7 47, .bin .add 46 48, .ite .gt 43 14 49 1, .ite .gt 43 14 46 2, .ite .gt 43 14 48 3, .ite .gt 43 14 14 12]
def T1 : List Node := B1
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 5, f k = s k
  input : ∀ k < 3, f (5 + k) = u k
  rows : Rows f T0 8
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 8 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 8 ∧ Rows f T1 33 := rows_append B0 T1 8 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 33 := (k0 E).2
theorem S0 (E : Eqs s u f) : f 8 = f 5 * f 6 ∧ f 9 = f 5 + f 6 ∧ f 10 = (f 9)⁻¹ ∧ f 11 = f 8 * f 10 ∧ f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = f 12 - f 5 ∧ f 14 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = sel (f 14 < f 13) (f 12) (f 14) ∧ f 16 = f 12 - f 15 ∧ f 17 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 18 = f 5 - f 17 ∧ f 19 = sel (f 14 < f 18) (f 14) (f 16) ∧ f 20 = f 12 - f 6 ∧ f 21 = sel (f 14 < f 20) (f 14) (f 19) ∧ f 22 = f 6 - f 17 ∧ f 23 = sel (f 14 < f 22) (f 14) (f 21) ∧ f 24 = (((48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 25 = (((-48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = f 25 - f 7 ∧ f 27 = sel (f 14 < f 26) (f 14) (f 23) ∧ f 28 = f 7 - f 24 ∧ f 29 = sel (f 14 < f 28) (f 14) (f 27) ∧ f 30 = |f 4| ∧ f 31 = |f 5| ∧ f 32 = f 30 + f 31 ∧ True := (k0 E).1
theorem r8 (E : Eqs s u f) : f 8 = f 5 * f 6 := (S0 E).1
theorem r9 (E : Eqs s u f) : f 9 = f 5 + f 6 := (S0 E).2.1
theorem r10 (E : Eqs s u f) : f 10 = (f 9)⁻¹ := (S0 E).2.2.1
theorem r11 (E : Eqs s u f) : f 11 = f 8 * f 10 := (S0 E).2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = f 12 - f 5 := (S0 E).2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = sel (f 14 < f 13) (f 12) (f 14) := (S0 E).2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 12 - f 15 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 5 - f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = sel (f 14 < f 18) (f 14) (f 16) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 12 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 14 < f 20) (f 14) (f 19) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 6 - f 17 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = sel (f 14 < f 22) (f 14) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((-48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 25 - f 7 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 14 < f 26) (f 14) (f 23) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 7 - f 24 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = sel (f 14 < f 28) (f 14) (f 27) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = |f 4| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = |f 5| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 30 + f 31 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 33 = |f 6| ∧ f 34 = f 32 + f 33 ∧ f 35 = |f 7| ∧ f 36 = f 34 + f 35 ∧ f 37 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 38 = f 37 - f 36 ∧ f 39 = sel (f 14 < f 38) (f 12) (f 14) ∧ f 40 = -f 4 ∧ f 41 = sel (f 14 < f 40) (f 14) (f 39) ∧ f 42 = sel (f 14 < f 4) (f 14) (f 41) ∧ f 43 = sel (f 14 < f 42) (f 29) (f 14) ∧ f 44 = sel (f 14 < f 43) (f 11) (f 0) ∧ f 45 = (f 5)⁻¹ ∧ f 46 = f 7 * f 45 ∧ f 47 = (f 6)⁻¹ ∧ f 48 = f 7 * f 47 ∧ f 49 = f 46 + f 48 ∧ f 50 = sel (f 14 < f 43) (f 49) (f 1) ∧ f 51 = sel (f 14 < f 43) (f 46) (f 2) ∧ f 52 = sel (f 14 < f 43) (f 48) (f 3) ∧ f 53 = sel (f 14 < f 43) (f 14) (f 12) ∧ True := a1 E
theorem r33 (E : Eqs s u f) : f 33 = |f 6| := (S1 E).1
theorem r34 (E : Eqs s u f) : f 34 = f 32 + f 33 := (S1 E).2.1
theorem r35 (E : Eqs s u f) : f 35 = |f 7| := (S1 E).2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 34 + f 35 := (S1 E).2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 37 - f 36 := (S1 E).2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 14 < f 38) (f 12) (f 14) := (S1 E).2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = -f 4 := (S1 E).2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 14 < f 40) (f 14) (f 39) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 14 < f 4) (f 14) (f 41) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 14 < f 42) (f 29) (f 14) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 14 < f 43) (f 11) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = (f 5)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 7 * f 45 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (f 6)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 7 * f 47 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 46 + f 48 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 14 < f 43) (f 49) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 14 < f 43) (f 46) (f 2) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 14 < f 43) (f 48) (f 3) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = sel (f 14 < f 43) (f 14) (f 12) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 0) := E.input 0 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 1) := E.input 1 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 2) := E.input 2 (by decide)
theorem n12 (E : Eqs s u f) : f 12 = (1:ℝ) := lit_of (r12 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (0:ℝ) := lit_of (r14 E) (by norm_num)
theorem n17 (E : Eqs s u f) : f 17 = (1000:ℝ) := lit_of (r17 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (48:ℝ) := lit_of (r24 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (-48:ℝ) := lit_of (r25 E) (by norm_num)
theorem n37 (E : Eqs s u f) : f 37 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r37 E) (by norm_num)
def P15 (f : ℕ → ℝ) : Prop := (f 14 < f 13)
theorem b15 (E : Eqs s u f) : Says (f 15) (P15 f) := says_if (r15 E) (n12 E) (n14 E) Iff.rfl
def P16 (f : ℕ → ℝ) : Prop := ¬P15 f
theorem b16 (E : Eqs s u f) : Says (f 16) (P16 f) := says_not (r16 E) (n12 E) (b15 E)
def P19 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 18) ∧ P16 f
theorem b19 (E : Eqs s u f) : Says (f 19) (P19 f) := says_and_not (r19 E) Iff.rfl (n14 E) (b16 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 20) ∧ P19 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n14 E) (b19 E)
def P23 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 22) ∧ P21 f
theorem b23 (E : Eqs s u f) : Says (f 23) (P23 f) := says_and_not (r23 E) Iff.rfl (n14 E) (b21 E)
def P27 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 26) ∧ P23 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_and_not (r27 E) Iff.rfl (n14 E) (b23 E)
def P29 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 28) ∧ P27 f
theorem b29 (E : Eqs s u f) : Says (f 29) (P29 f) := says_and_not (r29 E) Iff.rfl (n14 E) (b27 E)
def P39 (f : ℕ → ℝ) : Prop := (f 14 < f 38)
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_if (r39 E) (n12 E) (n14 E) Iff.rfl
def P41 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 40) ∧ P39 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and_not (r41 E) Iff.rfl (n14 E) (b39 E)
def P42 (f : ℕ → ℝ) : Prop := ¬(f 14 < f 4) ∧ P41 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n14 E) (b41 E)
def P43 (f : ℕ → ℝ) : Prop := P42 f ∧ P29 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and (r43 E) ((gt_zero (n14 E) rfl).trans (says_pos (b42 E))) (b29 E) (n14 E)
def P53 (f : ℕ → ℝ) : Prop := ¬P43 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_unless (r53 E) (n14 E) (n12 E) ((gt_zero (n14 E) rfl).trans (says_pos (b43 E)))
theorem g0 (E : Eqs s u f) : ¬(f 14 < f 13) ↔ ((1:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r13 E) (n12 E) (l5 E))))
theorem g1 (E : Eqs s u f) : ¬(f 14 < f 18) ↔ ((u 0) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r18 E) (l5 E) (n17 E))))
theorem g2 (E : Eqs s u f) : ¬(f 14 < f 20) ↔ ((1:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r20 E) (n12 E) (l6 E))))
theorem g3 (E : Eqs s u f) : ¬(f 14 < f 22) ↔ ((u 1) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r22 E) (l6 E) (n17 E))))
theorem g4 (E : Eqs s u f) : ¬(f 14 < f 26) ↔ ((-48:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r26 E) (n25 E) (l7 E))))
theorem g5 (E : Eqs s u f) : ¬(f 14 < f 28) ↔ ((u 2) ≤ (48:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff (sub_of (r28 E) (l7 E) (n24 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 14 < f 40) ↔ ((0:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff ((neg_of (r40 E) (l4 E)).trans (e0 (s 4)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 14 < f 4) ↔ ((s 4) ≤ (0:ℝ)) := ((not_congr (gt_zero (n14 E) rfl)).trans (le_iff ((l4 E).trans (e1 (s 4)))))
theorem m30 (E : Eqs s u f) (h : Valid s u) : f 30 ≤ (0:ℝ) := abs_le_of (r30 E) (l4 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (1000:ℝ) := abs_le_of (r31 E) (l5 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (1000:ℝ) := add_bound (r32 E) (m30 E h) (m31 E h) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (1000:ℝ) := abs_le_of (r33 E) (l6 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (2000:ℝ) := add_bound (r34 E) (m32 E h) (m33 E h) (by norm_num)
theorem m35 (E : Eqs s u f) (h : Valid s u) : f 35 ≤ (48:ℝ) := abs_le_of (r35 E) (l7 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m36 (E : Eqs s u f) (h : Valid s u) : f 36 ≤ (2048:ℝ) := add_bound (r36 E) (m34 E h) (m35 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P43 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P43 f := by
  have v19 : P19 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v21 : P21 f := And.intro ((g2 E).2 h.1.2.2.1) v19
  have v23 : P23 f := And.intro ((g3 E).2 h.1.2.2.2.1) v21
  have v27 : P27 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v23
  have v29 : P29 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v27
  have v41 : P41 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n14 E) rfl).2 (fits (r38 E) (n37 E) (m36 E h) (by norm_num)))
  have v42 : P42 f := And.intro ((g7 E).2 h.2.2) v41
  have v43 : P43 f := And.intro v42 v29
  exact v43
theorem valid (E : Eqs s u f) : f 14 < f 43 ↔ Valid s u :=
  ((gt_zero (n14 E) rfl).trans (says_pos (b43 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : ((x0 * x1) * ((x0 + x1)⁻¹)) = ((x0 * x1) / (x0 + x1)) := by field_identity
theorem t11 (E : Eqs s u f) : f 11 = (c0 s u) := ((mul_of (r11 E) (mul_of (r8 E) (l5 E) (l6 E)) (rcp_of (r10 E) (add_of (r9 E) (l5 E) (l6 E)))).trans (e2 (u 0) (u 1)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 44 = (c0 s u) := (pick_yes (r44 E) (valid E) h).trans (t11 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 44 = (s 0) := (pick_no (r44 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 4 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t46 (E : Eqs s u f) : f 46 = (c2 s u) := ((mul_of (r46 E) (l7 E) (rcp_of (r45 E) (l5 E))).trans (e3 (u 2) (u 0)))
theorem t48 (E : Eqs s u f) : f 48 = (c3 s u) := ((mul_of (r48 E) (l7 E) (rcp_of (r47 E) (l6 E))).trans (e3 (u 2) (u 1)))
theorem t49 (E : Eqs s u f) : f 49 = (c1 s u) := (add_of (r49 E) (t46 E) (t48 E))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 50 = (c1 s u) := (pick_yes (r50 E) (valid E) h).trans (t49 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 50 = (s 1) := (pick_no (r50 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 4 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 51 = (c2 s u) := (pick_yes (r51 E) (valid E) h).trans (t46 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 51 = (s 2) := (pick_no (r51 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 4 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 52 = (c3 s u) := (pick_yes (r52 E) (valid E) h).trans (t48 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 52 = (s 3) := (pick_no (r52 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 4 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 53 = (0:ℝ) := (pick_yes (r53 E) (valid E) h).trans (n14 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 53 = (1:ℝ) := (pick_no (r53 E) (valid E) h).trans (n12 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 4 then 1 else s 4 := (w4 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 9024791440782080 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1090715534757632 k = true → prog.defR s u k := closed_sound (C := 1090715534757632) (K := []) (N := [5, 6, 9]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l5 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.1))) (And.intro (ne_of (l6 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1))) (And.intro (ne_of (add_of (r9 (eqs s u)) (l5 (eqs s u)) (l6 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1)))) trivial))) trivial
theorem V0 (h : Valid s u) : prog.defR s u 11 := dV h 11 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 36) (c := .gt) (a := 43) (b := 14) (x := 11) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 43 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 49 := dV h 49 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 42) (c := .gt) (a := 43) (b := 14) (x := 49) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 43 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 46 := dV h 46 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 43) (c := .gt) (a := 43) (b := 14) (x := 46) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 43 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 48 := dV h 48 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 44) (c := .gt) (a := 43) (b := 14) (x := 48) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 43 (by decide +kernel) (by decide +kernel)) (dU s u 14 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 53 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 5 3 4 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 4 then 1 else s j) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 5) (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 5 3 4 Valid next := judged

#print axioms verdict
