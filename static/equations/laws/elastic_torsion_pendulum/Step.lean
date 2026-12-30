import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract elastic_torsion_pendulum, SHA-256 d07ef54f0637cb54d1879abc9f370b3085e796fa0b433f10e2a8ec696c142c62. `s j` are the states, `u k` the inputs:
(s 0) period
(s 1) torque
(s 2) invalid
(u 0) inertia
(u 1) stiffness
(u 2) twist
-/

/-- next.period -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((2:ℝ) * (3141592653589793/1000000000000000:ℝ)) * (Real.sqrt ((u 0) / (u 1))))
/-- next.torque -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := ((-(u 1)) * (u 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((1/16:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1:ℝ)) ∧ ((1/4:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (4:ℝ)) ∧ ((-1/8:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/8:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 3, [
    .lit 0x401921fb54442d18 (3141592653589793) 500000000000000,
    .una .rcp 4,
    .bin .mul 3 7,
    .una .sqrt 8,
    .bin .mul 6 9,
    .lit 0x3fb0000000000000 (1) 16,
    .bin .sub 11 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 12 13 14 13,
    .bin .sub 14 15,
    .bin .sub 3 14,
    .ite .gt 17 13 13 16,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 19 4,
    .ite .gt 20 13 13 18,
    .lit 0x4010000000000000 (4) 1,
    .bin .sub 4 22,
    .ite .gt 23 13 13 21,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xbfc0000000000000 (-1) 8,
    .bin .sub 26 5,
    .ite .gt 27 13 13 24,
    .bin .sub 5 25,
    .ite .gt 29 13 13 28,
    .una .abs 2,
    .una .abs 3,
    .bin .add 31 32,
    .una .abs 4,
    .bin .add 33 34,
    .una .abs 5,
    .bin .add 35 36,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 38 37,
    .ite .gt 39 13 14 13,
    .una .neg 2,
    .ite .gt 41 13 13 40,
    .ite .gt 2 13 13 42,
    .ite .gt 43 13 30 13,
    .ite .gt 44 13 10 0,
    .una .neg 4,
    .bin .mul 5 46,
    .ite .gt 44 13 47 1,
    .ite .gt 44 13 13 14],
  [45, 48, 49], [⟨.ge, 2, 13⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 14⟩, ⟨.ge, 4, 19⟩, ⟨.le, 4, 22⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 25⟩]⟩

def B0 : List Node := [.lit 0x401921fb54442d18 (3141592653589793) 500000000000000, .una .rcp 4, .bin .mul 3 7, .una .sqrt 8, .bin .mul 6 9, .lit 0x3fb0000000000000 (1) 16, .bin .sub 11 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 12 13 14 13, .bin .sub 14 15, .bin .sub 3 14, .ite .gt 17 13 13 16, .lit 0x3fd0000000000000 (1) 4, .bin .sub 19 4, .ite .gt 20 13 13 18, .lit 0x4010000000000000 (4) 1, .bin .sub 4 22, .ite .gt 23 13 13 21, .lit 0x3fc0000000000000 (1) 8, .lit 0xbfc0000000000000 (-1) 8, .bin .sub 26 5, .ite .gt 27 13 13 24, .bin .sub 5 25, .ite .gt 29 13 13 28]
def B1 : List Node := [.una .abs 2, .una .abs 3, .bin .add 31 32, .una .abs 4, .bin .add 33 34, .una .abs 5, .bin .add 35 36, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 38 37, .ite .gt 39 13 14 13, .una .neg 2, .ite .gt 41 13 13 40, .ite .gt 2 13 13 42, .ite .gt 43 13 30 13, .ite .gt 44 13 10 0, .una .neg 4, .bin .mul 5 46, .ite .gt 44 13 47 1, .ite .gt 44 13 13 14]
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
theorem S0 (E : Eqs s u f) : f 6 = (((3141592653589793) : ℤ) : ℝ) / ((500000000000000 : ℕ) : ℝ) ∧ f 7 = (f 4)⁻¹ ∧ f 8 = f 3 * f 7 ∧ f 9 = √(f 8) ∧ f 10 = f 6 * f 9 ∧ f 11 = (((1) : ℤ) : ℝ) / ((16 : ℕ) : ℝ) ∧ f 12 = f 11 - f 3 ∧ f 13 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 14 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 15 = sel (f 13 < f 12) (f 14) (f 13) ∧ f 16 = f 14 - f 15 ∧ f 17 = f 3 - f 14 ∧ f 18 = sel (f 13 < f 17) (f 13) (f 16) ∧ f 19 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 20 = f 19 - f 4 ∧ f 21 = sel (f 13 < f 20) (f 13) (f 18) ∧ f 22 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = f 4 - f 22 ∧ f 24 = sel (f 13 < f 23) (f 13) (f 21) ∧ f 25 = (((1) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) ∧ f 26 = (((-1) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) ∧ f 27 = f 26 - f 5 ∧ f 28 = sel (f 13 < f 27) (f 13) (f 24) ∧ f 29 = f 5 - f 25 ∧ f 30 = sel (f 13 < f 29) (f 13) (f 28) ∧ True := (k0 E).1
theorem r6 (E : Eqs s u f) : f 6 = (((3141592653589793) : ℤ) : ℝ) / ((500000000000000 : ℕ) : ℝ) := (S0 E).1
theorem r7 (E : Eqs s u f) : f 7 = (f 4)⁻¹ := (S0 E).2.1
theorem r8 (E : Eqs s u f) : f 8 = f 3 * f 7 := (S0 E).2.2.1
theorem r9 (E : Eqs s u f) : f 9 = √(f 8) := (S0 E).2.2.2.1
theorem r10 (E : Eqs s u f) : f 10 = f 6 * f 9 := (S0 E).2.2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = (((1) : ℤ) : ℝ) / ((16 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = f 11 - f 3 := (S0 E).2.2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = sel (f 13 < f 12) (f 14) (f 13) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = f 14 - f 15 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 3 - f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = sel (f 13 < f 17) (f 13) (f 16) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 19 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 13 < f 20) (f 13) (f 18) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((4) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 4 - f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 13 < f 23) (f 13) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((1) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((-1) : ℤ) : ℝ) / ((8 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 13 < f 27) (f 13) (f 24) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 5 - f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 13 < f 29) (f 13) (f 28) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 31 = |f 2| ∧ f 32 = |f 3| ∧ f 33 = f 31 + f 32 ∧ f 34 = |f 4| ∧ f 35 = f 33 + f 34 ∧ f 36 = |f 5| ∧ f 37 = f 35 + f 36 ∧ f 38 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 39 = f 38 - f 37 ∧ f 40 = sel (f 13 < f 39) (f 14) (f 13) ∧ f 41 = -f 2 ∧ f 42 = sel (f 13 < f 41) (f 13) (f 40) ∧ f 43 = sel (f 13 < f 2) (f 13) (f 42) ∧ f 44 = sel (f 13 < f 43) (f 30) (f 13) ∧ f 45 = sel (f 13 < f 44) (f 10) (f 0) ∧ f 46 = -f 4 ∧ f 47 = f 5 * f 46 ∧ f 48 = sel (f 13 < f 44) (f 47) (f 1) ∧ f 49 = sel (f 13 < f 44) (f 13) (f 14) ∧ True := a1 E
theorem r31 (E : Eqs s u f) : f 31 = |f 2| := (S1 E).1
theorem r32 (E : Eqs s u f) : f 32 = |f 3| := (S1 E).2.1
theorem r33 (E : Eqs s u f) : f 33 = f 31 + f 32 := (S1 E).2.2.1
theorem r34 (E : Eqs s u f) : f 34 = |f 4| := (S1 E).2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 33 + f 34 := (S1 E).2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = |f 5| := (S1 E).2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 35 + f 36 := (S1 E).2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 38 - f 37 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = sel (f 13 < f 39) (f 14) (f 13) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 13 < f 41) (f 13) (f 40) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 13 < f 2) (f 13) (f 42) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = sel (f 13 < f 43) (f 30) (f 13) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 13 < f 44) (f 10) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = -f 4 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 5 * f 46 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 13 < f 44) (f 47) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 13 < f 44) (f 13) (f 14) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem n6 (E : Eqs s u f) : f 6 = (3141592653589793/500000000000000:ℝ) := lit_of (r6 E) (by norm_num)
theorem n11 (E : Eqs s u f) : f 11 = (1/16:ℝ) := lit_of (r11 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (0:ℝ) := lit_of (r13 E) (by norm_num)
theorem n14 (E : Eqs s u f) : f 14 = (1:ℝ) := lit_of (r14 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (1/4:ℝ) := lit_of (r19 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (4:ℝ) := lit_of (r22 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (1/8:ℝ) := lit_of (r25 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (-1/8:ℝ) := lit_of (r26 E) (by norm_num)
theorem n38 (E : Eqs s u f) : f 38 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r38 E) (by norm_num)
def P15 (f : ℕ → ℝ) : Prop := (f 13 < f 12)
theorem b15 (E : Eqs s u f) : Says (f 15) (P15 f) := says_if (r15 E) (n14 E) (n13 E) Iff.rfl
def P16 (f : ℕ → ℝ) : Prop := ¬P15 f
theorem b16 (E : Eqs s u f) : Says (f 16) (P16 f) := says_not (r16 E) (n14 E) (b15 E)
def P18 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 17) ∧ P16 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_and_not (r18 E) Iff.rfl (n13 E) (b16 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 20) ∧ P18 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n13 E) (b18 E)
def P24 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 23) ∧ P21 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_and_not (r24 E) Iff.rfl (n13 E) (b21 E)
def P28 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 27) ∧ P24 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n13 E) (b24 E)
def P30 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 29) ∧ P28 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and_not (r30 E) Iff.rfl (n13 E) (b28 E)
def P40 (f : ℕ → ℝ) : Prop := (f 13 < f 39)
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_if (r40 E) (n14 E) (n13 E) Iff.rfl
def P42 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 41) ∧ P40 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n13 E) (b40 E)
def P43 (f : ℕ → ℝ) : Prop := ¬(f 13 < f 2) ∧ P42 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and_not (r43 E) Iff.rfl (n13 E) (b42 E)
def P44 (f : ℕ → ℝ) : Prop := P43 f ∧ P30 f
theorem b44 (E : Eqs s u f) : Says (f 44) (P44 f) := says_and (r44 E) ((gt_zero (n13 E) rfl).trans (says_pos (b43 E))) (b30 E) (n13 E)
def P49 (f : ℕ → ℝ) : Prop := ¬P44 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_unless (r49 E) (n13 E) (n14 E) ((gt_zero (n13 E) rfl).trans (says_pos (b44 E)))
theorem g0 (E : Eqs s u f) : ¬(f 13 < f 12) ↔ ((1/16:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r12 E) (n11 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 13 < f 17) ↔ ((u 0) ≤ (1:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r17 E) (l3 E) (n14 E))))
theorem g2 (E : Eqs s u f) : ¬(f 13 < f 20) ↔ ((1/4:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r20 E) (n19 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 13 < f 23) ↔ ((u 1) ≤ (4:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r23 E) (l4 E) (n22 E))))
theorem g4 (E : Eqs s u f) : ¬(f 13 < f 27) ↔ ((-1/8:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r27 E) (n26 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 13 < f 29) ↔ ((u 2) ≤ (1/8:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff (sub_of (r29 E) (l5 E) (n25 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g6 (E : Eqs s u f) : ¬(f 13 < f 41) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff ((neg_of (r41 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g7 (E : Eqs s u f) : ¬(f 13 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n13 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m31 (E : Eqs s u f) (h : Valid s u) : f 31 ≤ (0:ℝ) := abs_le_of (r31 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m32 (E : Eqs s u f) (h : Valid s u) : f 32 ≤ (1:ℝ) := abs_le_of (r32 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m33 (E : Eqs s u f) (h : Valid s u) : f 33 ≤ (1:ℝ) := add_bound (r33 E) (m31 E h) (m32 E h) (by norm_num)
theorem m34 (E : Eqs s u f) (h : Valid s u) : f 34 ≤ (4:ℝ) := abs_le_of (r34 E) (l4 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m35 (E : Eqs s u f) (h : Valid s u) : f 35 ≤ (5:ℝ) := add_bound (r35 E) (m33 E h) (m34 E h) (by norm_num)
theorem m36 (E : Eqs s u f) (h : Valid s u) : f 36 ≤ (1/8:ℝ) := abs_le_of (r36 E) (l5 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m37 (E : Eqs s u f) (h : Valid s u) : f 37 ≤ (41/8:ℝ) := add_bound (r37 E) (m35 E h) (m36 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P44 f) : Valid s u := by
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
theorem forth (E : Eqs s u f) (h : Valid s u) : P44 f := by
  have v18 : P18 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v21 : P21 f := And.intro ((g2 E).2 h.1.2.2.1) v18
  have v24 : P24 f := And.intro ((g3 E).2 h.1.2.2.2.1) v21
  have v28 : P28 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v24
  have v30 : P30 f := And.intro ((g5 E).2 h.1.2.2.2.2.2) v28
  have v42 : P42 f := And.intro ((g6 E).2 h.2.1) ((gt_zero (n13 E) rfl).2 (fits (r39 E) (n38 E) (m37 E h) (by norm_num)))
  have v43 : P43 f := And.intro ((g7 E).2 h.2.2) v42
  have v44 : P44 f := And.intro v43 v30
  exact v44
theorem valid (E : Eqs s u f) : f 13 < f 44 ↔ Valid s u :=
  ((gt_zero (n13 E) rfl).trans (says_pos (b44 E))).trans ⟨back E, forth E⟩
theorem e2 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t9 (E : Eqs s u f) : f 9 = (Real.sqrt ((u 0) / (u 1))) := (sqrt_of (r9 E) ((mul_of (r8 E) (l3 E) (rcp_of (r7 E) (l4 E))).trans (e2 (u 0) (u 1))))
theorem e3 (x0 : ℝ) : ((3141592653589793/500000000000000:ℝ) * x0) = (((2:ℝ) * (3141592653589793/1000000000000000:ℝ)) * x0) := by field_identity
theorem t10 (E : Eqs s u f) : f 10 = (c0 s u) := ((mul_of (r10 E) (n6 E) (t9 E)).trans (e3 (Real.sqrt ((u 0) / (u 1)))))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 45 = (c0 s u) := (pick_yes (r45 E) (valid E) h).trans (t10 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 45 = (s 0) := (pick_no (r45 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e4 (x0 x1 : ℝ) : (x0 * (-x1)) = ((-x1) * x0) := by field_identity
theorem t47 (E : Eqs s u f) : f 47 = (c1 s u) := ((mul_of (r47 E) (l5 E) (neg_of (r46 E) (l4 E))).trans (e4 (u 2) (u 1)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 48 = (c1 s u) := (pick_yes (r48 E) (valid E) h).trans (t47 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 48 = (s 1) := (pick_no (r48 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 49 = (0:ℝ) := (pick_yes (r49 E) (valid E) h).trans (n13 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 49 = (1:ℝ) := (pick_no (r49 E) (valid E) h).trans (n14 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 1090715534751808 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1984 k = true → prog.defR s u k := closed_sound (C := 1984) (K := []) (N := [4]) (R := [8]) wf (by decide +kernel) trivial (And.intro (ne_of (l4 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) h.1.2.2.1))) trivial) (And.intro (nn_of (mul_of (r8 (eqs s u)) (l3 (eqs s u)) (rcp_of (r7 (eqs s u)) (l4 (eqs s u)))) (le_of_lt (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/16:ℝ)) h.1.1) (inv_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/4:ℝ)) h.1.2.2.1))))) trivial)
theorem V0 (h : Valid s u) : prog.defR s u 10 := dV h 10 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 39) (c := .gt) (a := 44) (b := 13) (x := 10) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 44 (by decide +kernel) (by decide +kernel)) (dU s u 13 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := (dU s u 48 (by decide +kernel) (by decide +kernel))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 49 (by decide +kernel) (by decide +kernel))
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
