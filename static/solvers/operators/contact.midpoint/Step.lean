import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 1, [
    .bin .add 0 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 2 3,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [4], [⟨.ge, 0, 5⟩, ⟨.le, 0, 6⟩, ⟨.ge, 1, 5⟩, ⟨.le, 1, 6⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 43, 25, 25, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 3,
    .param64 3 4,
    .param64 4 5,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 5 1,
    .madw 7 1 8 5,
    .ldF 24 7 0,
    .cvta 10 2,
    .madw 12 1 8 10,
    .ldF 7 12 0,
    .immF 9 13835058055282163712,
    .bit .ge 15 7 9,
    .imm32 42 1,
    .and32 16 42 15,
    .immF 11 4611686018427387904,
    .bit .le 19 7 11,
    .and32 20 16 19,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 42 1,
    .imm32 40 0,
    .movF 23 24], .next⟩,
  ⟨some 3, true, [
    .and32 26 42 20,
    .bin .add 12 23 7,
    .immF 17 4602678819172646912,
    .bin .mul 24 12 17,
    .immF 19 13835058055282163712,
    .bit .ge 29 23 19,
    .and32 30 26 29,
    .immF 21 4611686018427387904,
    .bit .le 33 23 21,
    .and32 42 30 33,
    .add32 40 40 1,
    .setpR .lt 3 40 8,
    .movF 23 24], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 15 3,
    .madw 17 1 8 15,
    .cvta 19 4,
    .madw 21 1 4 19,
    .stF 17 0 24,
    .st32 21 0 42], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 3, 5, 6],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 3, 0, 0],
  [0, 0, 0],
  [0, 2, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(23, (.val 0)), (7, (.val 1))], [(42, (.flg true 0)), (20, (.flg false 12)), (40, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(24, (.val 0))], [(1, .env), (42, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x2 x3 x4 y0 y1 y2 : ℝ)
    (ex2 : x2 = (s0 + u0))
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x4 * y0))
    (ey2 : y2 = (s0 + u0))
    : y1 = y2 := by
  have h4 : x4 = 1/2*s0 + 1/2*u0 := by linear_combination ex4 + (x3)*ex2 + (s0 + u0)*ex3
  have h5 : y1 = s0 + u0 := by linear_combination ey1 + (y0)*h4 + (1/2*s0 + 1/2*u0)*ey0
  have h6 : y1 = y2 := by linear_combination h5 - ey2
  exact h6

/-- midpoint balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) * (2:ℝ)) = ((s 0) + (u 0))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (2:ℝ) _ _ (Graph.row wf s u 0 2 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) (by norm_num) rfl rfl

theorem core1 (s0 u0 x2 x3 x4 y0 y1 y2 y3 : ℝ)
    (ex2 : x2 = (s0 + u0))
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ey0 : y0 = (s0 - u0))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s0 - y2))
    : y3 ≤ x4 := by
  have h4 : (0:ℝ) ≤ -s0 + u0 + y2 := by linear_combination ((le_max_left _ _).trans_eq ey2.symm) - ey0
  have h5 : (0:ℝ) ≤ y2 := by linear_combination ((le_max_right _ _).trans_eq ey2.symm) - ey1
  have h6 : x4 = 1/2*s0 + 1/2*u0 := by linear_combination ex4 + (x3)*ex2 + (s0 + u0)*ex3
  have h9 : (0:ℝ) ≤ -1/2*s0 + 1/2*u0 + y2 := by linear_combination 1/2*h4 + 1/2*h5
  have h10 : y3 ≤ x4 := by linear_combination h9 + ey3 - h6
  exact h10

/-- midpoint above the lower endpoint -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((s 0) - (max ((s 0) - (u 0)) (0:ℝ))) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) _ (0:ℝ) _ _ (Graph.row wf s u 0 2 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) rfl (by norm_num) rfl rfl

theorem core2 (s0 u0 x2 x3 x4 y0 y1 y2 y3 : ℝ)
    (ex2 : x2 = (s0 + u0))
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ey0 : y0 = (s0 - u0))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (u0 + y2))
    : x4 ≤ y3 := by
  have h4 : x4 = 1/2*s0 + 1/2*u0 := by linear_combination ex4 + (x3)*ex2 + (s0 + u0)*ex3
  have h5 : (0:ℝ) ≤ -s0 + u0 + y2 := by linear_combination ((le_max_left _ _).trans_eq ey2.symm) - ey0
  have h6 : (0:ℝ) ≤ y2 := by linear_combination ((le_max_right _ _).trans_eq ey2.symm) - ey1
  have h9 : (0:ℝ) ≤ -1/2*s0 + 1/2*u0 + y2 := by linear_combination 1/2*h5 + 1/2*h6
  have h10 : x4 ≤ y3 := by linear_combination h9 + h4 - ey3
  exact h10

/-- midpoint below the upper endpoint -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ ((u 0) + (max ((s 0) - (u 0)) (0:ℝ)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) _ (0:ℝ) _ _ (Graph.row wf s u 0 2 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) rfl (by norm_num) rfl rfl

theorem core3 (s0 u0 x2 x3 x4 y0 y1 y2 y3 : ℝ)
    (ex2 : x2 = (s0 + u0))
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ey0 : y0 = (x4 - s0))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = (u0 - s0))
    (ey3 : y3 = |y2|)
    : y1 ≤ y3 := by
  rcases lt_or_ge y2 0 with c0 | c0
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h4 : x4 = 1/2*s0 + 1/2*u0 := by linear_combination ex4 + (x3)*ex2 + (s0 + u0)*ex3
      have h5 : y0 = -1/2*s0 + 1/2*u0 := by linear_combination ey0 + h4
      have h6 : (0:ℝ) < 1/2*s0 - 1/2*u0 := by linear_combination c1 - h5
      have h8 : y1 = 1/2*s0 - 1/2*u0 := by linear_combination (abs_no ey1 c1.le) - h5
      have h9 : y3 = s0 - u0 := by linear_combination (abs_no ey3 c0.le) - ey2
      have h10 : y1 ≤ y3 := by linear_combination h6.le + h8 - h9
      exact h10
    · have h4 : x4 = 1/2*s0 + 1/2*u0 := by linear_combination ex4 + (x3)*ex2 + (s0 + u0)*ex3
      have h5 : y0 = -1/2*s0 + 1/2*u0 := by linear_combination ey0 + h4
      have h6 : (0:ℝ) ≤ -1/2*s0 + 1/2*u0 := by linear_combination c1 + h5
      have h7 : (0:ℝ) < s0 - u0 := by linear_combination c0 - ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination 2*h6 + h7)).elim
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h4 : x4 = 1/2*s0 + 1/2*u0 := by linear_combination ex4 + (x3)*ex2 + (s0 + u0)*ex3
      have h5 : y0 = -1/2*s0 + 1/2*u0 := by linear_combination ey0 + h4
      have h6 : (0:ℝ) < 1/2*s0 - 1/2*u0 := by linear_combination c1 - h5
      have h7 : (0:ℝ) ≤ -s0 + u0 := by linear_combination c0 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + 1/2*h7)).elim
    · have h4 : x4 = 1/2*s0 + 1/2*u0 := by linear_combination ex4 + (x3)*ex2 + (s0 + u0)*ex3
      have h5 : y0 = -1/2*s0 + 1/2*u0 := by linear_combination ey0 + h4
      have h6 : (0:ℝ) ≤ -1/2*s0 + 1/2*u0 := by linear_combination c1 + h5
      have h8 : y1 = -1/2*s0 + 1/2*u0 := by linear_combination (abs_yes ey1 c1) + h5
      have h9 : y3 = -s0 + u0 := by linear_combination (abs_yes ey3 c0) + ey2
      have h10 : y1 ≤ y3 := by linear_combination h6 + h8 - h9
      exact h10

/-- one step displacement contracts -/
def Fact3 (s u n : Nat → ℝ) : Prop := |((n 0) - (s 0))| ≤ |((u 0) - (s 0))|

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) _ _ _ _ (Graph.row wf s u 0 2 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 2 5])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 70)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 70)], [], 1, [(524289, 70)], []⟩

theorem accepted : check g K c = true := by decide +kernel

theorem ranged : g.ranged = true := by decide +kernel

theorem oneStep : stepOk g gStep = true := by decide +kernel

theorem oneStepFits : bounds.fitsStep g gStep = true := by decide +kernel

theorem law : Verified K g Facts bounds :=
  verified_step (P := Facts) (n := bounds) accepted wf ranged facts oneStep oneStepFits rfl

#print axioms law
#eval IO.println K.text

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open LeapLib.Law.KernelIR
def stepSource : Source := ⟨1, 1, 0, [
    .state 0,
    .inp 0,
    .bin .add 0 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 2 3,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [4], [⟨.ge, 0, 5⟩, ⟨.le, 0, 6⟩, ⟨.ge, 1, 5⟩, ⟨.le, 1, 6⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
