import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract voltage_divider, SHA-256 871fe5d2b1eb0ae5ee3d2ea27660e7c02f6d1ab598d9a415708dedf1dc446d49. `s j` are the states, `u k` the inputs:
(s 0) current
(s 1) midpoint
(s 2) upper_drop
(s 3) invalid
(u 0) upper
(u 1) lower
(u 2) voltage
-/

/-- next.current -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 2) / ((u 0) + (u 1)))
/-- next.midpoint -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 2) * (u 1)) / ((u 0) + (u 1)))
/-- next.upper_drop -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((u 2) * (u 0)) / ((u 0) + (u 1)))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1000:ℝ)) ∧ ((1:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1000:ℝ)) ∧ ((-48:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (48:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (c2 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨4, 3, [
    .bin .add 4 5,
    .una .rcp 7,
    .bin .mul 6 8,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 10 4,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 11 12 10 12,
    .bin .sub 10 13,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 4 15,
    .ite .gt 16 12 12 14,
    .bin .sub 10 5,
    .ite .gt 18 12 12 17,
    .bin .sub 5 15,
    .ite .gt 20 12 12 19,
    .lit 0x4048000000000000 (48) 1,
    .lit 0xc048000000000000 (-48) 1,
    .bin .sub 23 6,
    .ite .gt 24 12 12 21,
    .bin .sub 6 22,
    .ite .gt 26 12 12 25,
    .una .abs 3,
    .una .abs 4,
    .bin .add 28 29,
    .una .abs 5,
    .bin .add 30 31,
    .una .abs 6,
    .bin .add 32 33,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 35 34,
    .ite .gt 36 12 10 12,
    .una .neg 3,
    .ite .gt 38 12 12 37,
    .ite .gt 3 12 12 39,
    .ite .gt 40 12 27 12,
    .ite .gt 41 12 9 0,
    .bin .mul 5 6,
    .bin .mul 8 43,
    .ite .gt 41 12 44 1,
    .bin .mul 4 6,
    .bin .mul 8 46,
    .ite .gt 41 12 47 2,
    .ite .gt 41 12 12 10],
  [42, 45, 48, 49], [⟨.ge, 3, 12⟩, ⟨.le, 3, 12⟩, ⟨.ge, 4, 10⟩, ⟨.le, 4, 15⟩, ⟨.ge, 5, 10⟩, ⟨.le, 5, 15⟩, ⟨.ge, 6, 23⟩, ⟨.le, 6, 22⟩]⟩

def B0 : List Node := [.bin .add 4 5, .una .rcp 7, .bin .mul 6 8, .lit 0x3ff0000000000000 (1) 1, .bin .sub 10 4, .lit 0x0000000000000000 (0) 1, .ite .gt 11 12 10 12, .bin .sub 10 13, .lit 0x408f400000000000 (1000) 1, .bin .sub 4 15, .ite .gt 16 12 12 14, .bin .sub 10 5, .ite .gt 18 12 12 17, .bin .sub 5 15, .ite .gt 20 12 12 19, .lit 0x4048000000000000 (48) 1, .lit 0xc048000000000000 (-48) 1, .bin .sub 23 6, .ite .gt 24 12 12 21, .bin .sub 6 22, .ite .gt 26 12 12 25, .una .abs 3, .una .abs 4, .bin .add 28 29, .una .abs 5]
def B1 : List Node := [.bin .add 30 31, .una .abs 6, .bin .add 32 33, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 35 34, .ite .gt 36 12 10 12, .una .neg 3, .ite .gt 38 12 12 37, .ite .gt 3 12 12 39, .ite .gt 40 12 27 12, .ite .gt 41 12 9 0, .bin .mul 5 6, .bin .mul 8 43, .ite .gt 41 12 44 1, .bin .mul 4 6, .bin .mul 8 46, .ite .gt 41 12 47 2, .ite .gt 41 12 12 10]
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
theorem S0 (E : Eqs s u f) : f 7 = f 4 + f 5 ∧ f 8 = (f 7)⁻¹ ∧ f 9 = f 6 * f 8 ∧ f 10 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 11 = f 10 - f 4 ∧ f 12 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = sel (f 12 < f 11) (f 10) (f 12) ∧ f 14 = f 10 - f 13 ∧ f 15 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 16 = f 4 - f 15 ∧ f 17 = sel (f 12 < f 16) (f 12) (f 14) ∧ f 18 = f 10 - f 5 ∧ f 19 = sel (f 12 < f 18) (f 12) (f 17) ∧ f 20 = f 5 - f 15 ∧ f 21 = sel (f 12 < f 20) (f 12) (f 19) ∧ f 22 = (((48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = (((-48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 24 = f 23 - f 6 ∧ f 25 = sel (f 12 < f 24) (f 12) (f 21) ∧ f 26 = f 6 - f 22 ∧ f 27 = sel (f 12 < f 26) (f 12) (f 25) ∧ f 28 = |f 3| ∧ f 29 = |f 4| ∧ f 30 = f 28 + f 29 ∧ f 31 = |f 5| ∧ True := (k0 E).1
theorem r7 (E : Eqs s u f) : f 7 = f 4 + f 5 := (S0 E).1
theorem r8 (E : Eqs s u f) : f 8 = (f 7)⁻¹ := (S0 E).2.1
theorem r9 (E : Eqs s u f) : f 9 = f 6 * f 8 := (S0 E).2.2.1
theorem r10 (E : Eqs s u f) : f 10 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = f 10 - f 4 := (S0 E).2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = sel (f 12 < f 11) (f 10) (f 12) := (S0 E).2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = f 10 - f 13 := (S0 E).2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 4 - f 15 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = sel (f 12 < f 16) (f 12) (f 14) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = f 10 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = sel (f 12 < f 18) (f 12) (f 17) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 5 - f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 12 < f 20) (f 12) (f 19) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((-48) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 23 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = sel (f 12 < f 24) (f 12) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 6 - f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 12 < f 26) (f 12) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = |f 3| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = |f 4| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 28 + f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = |f 5| := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 32 = f 30 + f 31 ∧ f 33 = |f 6| ∧ f 34 = f 32 + f 33 ∧ f 35 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 36 = f 35 - f 34 ∧ f 37 = sel (f 12 < f 36) (f 10) (f 12) ∧ f 38 = -f 3 ∧ f 39 = sel (f 12 < f 38) (f 12) (f 37) ∧ f 40 = sel (f 12 < f 3) (f 12) (f 39) ∧ f 41 = sel (f 12 < f 40) (f 27) (f 12) ∧ f 42 = sel (f 12 < f 41) (f 9) (f 0) ∧ f 43 = f 5 * f 6 ∧ f 44 = f 8 * f 43 ∧ f 45 = sel (f 12 < f 41) (f 44) (f 1) ∧ f 46 = f 4 * f 6 ∧ f 47 = f 8 * f 46 ∧ f 48 = sel (f 12 < f 41) (f 47) (f 2) ∧ f 49 = sel (f 12 < f 41) (f 12) (f 10) ∧ True := a1 E
theorem r32 (E : Eqs s u f) : f 32 = f 30 + f 31 := (S1 E).1
theorem r33 (E : Eqs s u f) : f 33 = |f 6| := (S1 E).2.1
theorem r34 (E : Eqs s u f) : f 34 = f 32 + f 33 := (S1 E).2.2.1
theorem r35 (E : Eqs s u f) : f 35 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 35 - f 34 := (S1 E).2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 12 < f 36) (f 10) (f 12) := (S1 E).2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = -f 3 := (S1 E).2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 12 < f 38) (f 12) (f 37) := (S1 E).2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 12 < f 3) (f 12) (f 39) := (S1 E).2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = sel (f 12 < f 40) (f 27) (f 12) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 12 < f 41) (f 9) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 5 * f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 8 * f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 12 < f 41) (f 44) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 4 * f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 8 * f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 12 < f 41) (f 47) (f 2) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 12 < f 41) (f 12) (f 10) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 0) := E.input 0 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 1) := E.input 1 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 2) := E.input 2 (by decide)
theorem n10 (E : Eqs s u f) : f 10 = (1:ℝ) := lit_of (r10 E) (by norm_num)
theorem n12 (E : Eqs s u f) : f 12 = (0:ℝ) := lit_of (r12 E) (by norm_num)
theorem n15 (E : Eqs s u f) : f 15 = (1000:ℝ) := lit_of (r15 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (48:ℝ) := lit_of (r22 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (-48:ℝ) := lit_of (r23 E) (by norm_num)
theorem n35 (E : Eqs s u f) : f 35 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r35 E) (by norm_num)
def P13 (f : ℕ → ℝ) : Prop := (f 12 < f 11)
theorem b13 (E : Eqs s u f) : Says (f 13) (P13 f) := says_if (r13 E) (n10 E) (n12 E) Iff.rfl
def P14 (f : ℕ → ℝ) : Prop := ¬P13 f
theorem b14 (E : Eqs s u f) : Says (f 14) (P14 f) := says_not (r14 E) (n10 E) (b13 E)
def P17 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 16) ∧ P14 f
theorem b17 (E : Eqs s u f) : Says (f 17) (P17 f) := says_and_not (r17 E) Iff.rfl (n12 E) (b14 E)
def P19 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 18) ∧ P17 f
theorem b19 (E : Eqs s u f) : Says (f 19) (P19 f) := says_and_not (r19 E) Iff.rfl (n12 E) (b17 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 20) ∧ P19 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n12 E) (b19 E)
def P25 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 24) ∧ P21 f
theorem b25 (E : Eqs s u f) : Says (f 25) (P25 f) := says_and_not (r25 E) Iff.rfl (n12 E) (b21 E)
def P27 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 26) ∧ P25 f
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_and_not (r27 E) Iff.rfl (n12 E) (b25 E)
def P37 (f : ℕ → ℝ) : Prop := (f 12 < f 36)
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_if (r37 E) (n10 E) (n12 E) Iff.rfl
def P39 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 38) ∧ P37 f
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_and_not (r39 E) Iff.rfl (n12 E) (b37 E)
def P40 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 3) ∧ P39 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_and_not (r40 E) Iff.rfl (n12 E) (b39 E)
def P41 (f : ℕ → ℝ) : Prop := P40 f ∧ P27 f
theorem b41 (E : Eqs s u f) : Says (f 41) (P41 f) := says_and (r41 E) ((gt_zero (n12 E) rfl).trans (says_pos (b40 E))) (b27 E) (n12 E)
def P49 (f : ℕ → ℝ) : Prop := ¬P41 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_unless (r49 E) (n12 E) (n10 E) ((gt_zero (n12 E) rfl).trans (says_pos (b41 E)))
theorem g0 (E : Eqs s u f) : ¬(f 12 < f 11) ↔ ((1:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r11 E) (n10 E) (l4 E))))
theorem g1 (E : Eqs s u f) : ¬(f 12 < f 16) ↔ ((u 0) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r16 E) (l4 E) (n15 E))))
theorem g2 (E : Eqs s u f) : ¬(f 12 < f 18) ↔ ((1:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r18 E) (n10 E) (l5 E))))
theorem g3 (E : Eqs s u f) : ¬(f 12 < f 20) ↔ ((u 1) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r20 E) (l5 E) (n15 E))))
theorem g4 (E : Eqs s u f) : ¬(f 12 < f 24) ↔ ((-48:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r24 E) (n23 E) (l6 E))))
theorem g5 (E : Eqs s u f) : ¬(f 12 < f 26) ↔ ((u 2) ≤ (48:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r26 E) (l6 E) (n22 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 12 < f 38) ↔ ((0:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff ((neg_of (r38 E) (l3 E)).trans (e0 (s 3)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 12 < f 3) ↔ ((s 3) ≤ (0:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff ((l3 E).trans (e1 (s 3)))))
theorem m28 (E : Eqs s u f) (h : Valid s u) : f 28 ≤ (0:ℝ) := abs_le_of (r28 E) (l3 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m29 (E : Eqs s u f) (h : Valid s u) : f 29 ≤ (1000:ℝ) := abs_le_of (r29 E) (l4 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m30 (E : Eqs s u f) (h : Valid s u) : f 30 ≤ (1000:ℝ) := add_bound (r30 E) (m28 E h) (m29 E h) (by norm_num)
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (1000:ℝ) := abs_le_of (r31 E) (l5 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (2000:ℝ) := add_bound (r32 E) (m30 E h) (m31 E h) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (48:ℝ) := abs_le_of (r33 E) (l6 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (2048:ℝ) := add_bound (r34 E) (m32 E h) (m33 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P41 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P41 f := by
  have v17 : P17 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v19 : P19 f := And.intro ((g2 E).2 h.1.2.2.1) v17
  have v21 : P21 f := And.intro ((g3 E).2 h.1.2.2.2.1) v19
  have v25 : P25 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v21
  have v27 : P27 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v25
  have v39 : P39 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n12 E) rfl).2 (fits (r36 E) (n35 E) (m34 E h) (by norm_num)))
  have v40 : P40 f := And.intro ((g7 E).2 h.2.2) v39
  have v41 : P41 f := And.intro v40 v27
  exact v41
theorem valid (E : Eqs s u f) : f 12 < f 41 ↔ Valid s u :=
  ((gt_zero (n12 E) rfl).trans (says_pos (b41 E))).trans ⟨back E, forth E⟩
noncomputable def p8 (s u : ℕ → ℝ) : ℝ := (((u 0) + (u 1))⁻¹)
theorem t8 (E : Eqs s u f) : f 8 = (p8 s u) := (rcp_of (r8 E) (add_of (r7 E) (l4 E) (l5 E)))
theorem e2 (x0 x1 x2 : ℝ) : (x0 * ((x1 + x2)⁻¹)) = (x0 / (x1 + x2)) := by field_identity
theorem t9 (E : Eqs s u f) : f 9 = (c0 s u) := ((mul_of (r9 E) (l6 E) (t8 E)).trans (e2 (u 2) (u 0) (u 1)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 42 = (c0 s u) := (pick_yes (r42 E) (valid E) h).trans (t9 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 42 = (s 0) := (pick_no (r42 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 3 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 x2 : ℝ) : (((x0 + x1)⁻¹) * (x1 * x2)) = ((x2 * x1) / (x0 + x1)) := by field_identity
theorem t44 (E : Eqs s u f) : f 44 = (c1 s u) := ((mul_of (r44 E) (t8 E) (mul_of (r43 E) (l5 E) (l6 E))).trans (e3 (u 0) (u 1) (u 2)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 45 = (c1 s u) := (pick_yes (r45 E) (valid E) h).trans (t44 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 45 = (s 1) := (pick_no (r45 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 3 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 x2 : ℝ) : (((x0 + x1)⁻¹) * (x0 * x2)) = ((x2 * x0) / (x0 + x1)) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c2 s u) := ((mul_of (r47 E) (t8 E) (mul_of (r46 E) (l4 E) (l6 E))).trans (e4 (u 0) (u 1) (u 2)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 48 = (c2 s u) := (pick_yes (r48 E) (valid E) h).trans (t47 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 48 = (s 2) := (pick_no (r48 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 3 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 49 = (0:ℝ) := (pick_yes (r49 E) (valid E) h).trans (n12 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 49 = (1:ℝ) := (pick_no (r49 E) (valid E) h).trans (n10 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 3 then 1 else s 3 := (w3 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 646512837131392 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 237494511600512 k = true → prog.defR s u k := closed_sound (C := 237494511600512) (K := []) (N := [7]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r7 (eqs s u)) (l4 (eqs s u)) (l5 (eqs s u))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1:ℝ)) h.1.2.2.1)))) trivial) trivial
theorem V0 (h : Valid s u) : prog.defR s u 9 := dV h 9 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 35) (c := .gt) (a := 41) (b := 12) (x := 9) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 41 (by decide +kernel) (by decide +kernel)) (dU s u 12 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 44 := dV h 44 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 38) (c := .gt) (a := 41) (b := 12) (x := 44) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 41 (by decide +kernel) (by decide +kernel)) (dU s u 12 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 47 := dV h 47 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 41) (c := .gt) (a := 41) (b := 12) (x := 47) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 41 (by decide +kernel) (by decide +kernel)) (dU s u 12 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := (dU s u 49 (by decide +kernel) (by decide +kernel))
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
