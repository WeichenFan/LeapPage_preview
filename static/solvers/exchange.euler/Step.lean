import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 0, [
    .bin .sub 0 1,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 2 3,
    .bin .sub 0 4,
    .bin .add 1 4,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1],
  [5, 6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 8⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 38, 37, 21, [
  ⟨none, false, [
    .param32 8 0,
    .param32 7 1,
    .param64 1 2,
    .param64 2 4,
    .param64 3 5,
    .special 9 .ctaid,
    .special 10 .ntid,
    .special 11 .tid,
    .mad32 1 9 10 11,
    .setpR .ge 1 1 8], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 4 1,
    .madw 6 1 16 4,
    .ldF 35 6 0,
    .ldF 36 6 8,
    .setpK .lt 2 7 1,
    .imm32 37 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 37 1,
    .imm32 35 0,
    .movF 33 36,
    .movF 34 35], .next⟩,
  ⟨some 3, true, [
    .bin .sub 11 34 33,
    .immF 16 4598175219545276416,
    .bin .mul 14 11 16,
    .bin .sub 35 34 14,
    .bin .add 36 33 14,
    .immF 28 4641240890982006784,
    .bit .ge 16 34 28,
    .and32 17 37 16,
    .immF 30 4647503709213818880,
    .bit .le 20 34 30,
    .and32 21 17 20,
    .bit .ge 24 33 28,
    .and32 25 21 24,
    .bit .le 28 33 30,
    .and32 37 25 28,
    .add32 35 35 1,
    .setpR .lt 3 35 7,
    .movF 33 36,
    .movF 34 35], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 10 2,
    .madw 12 1 16 10,
    .cvta 14 3,
    .madw 16 1 4 14,
    .stF 12 0 35,
    .stF 12 8 36,
    .st32 16 0 37], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 7, 8],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0],
  [2, 0, 4, 5, 6, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(34, (.val 0)), (33, (.val 1))], [(37, (.flg true 0)), (35, (.ctr 0)), (7, .TT), (1, .env)], [(2, .xO, 0), (3, .flag, 0)]⟩,
  ⟨[(35, (.val 0)), (36, (.val 1))], [(1, .env), (37, (.flg true 0))], [(2, .xO, 0), (3, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 x4 x5 x6 y0 y1 : ℝ)
    (ex5 : x5 = (s0 - x4))
    (ex6 : x6 = (s1 + x4))
    (ey0 : y0 = (x5 + x6))
    (ey1 : y1 = (s0 + s1))
    : y0 = y1 := by
  exact by linear_combination -ey1 + ey0 + ex6 + ex5

/-- energy in the two cells -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + (n 1)) = ((s 0) + (s 1))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) _ _ (Graph.row wf s u 3 5 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 4 6 (.bin .add 1 4) rfl rfl) rfl rfl

theorem core1 (s0 s1 x4 x5 x6 y0 y1 : ℝ)
    (ex5 : x5 = (s0 - x4))
    (ex6 : x6 = (s1 + x4))
    (ey0 : y0 = (s0 - x5))
    (ey1 : y1 = (x6 - s1))
    : y0 = y1 := by
  exact by linear_combination -ey1 + ey0 - ex6 - ex5

/-- symmetric heat transfer -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((s 0) - (n 0)) = ((n 1) - (s 1))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) _ _ (Graph.row wf s u 3 5 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 4 6 (.bin .add 1 4) rfl rfl) rfl rfl

theorem core2 (s0 s1 x2 x3 x4 x5 S0 S1 X2 X3 X4 X5 : ℝ)
    (ex2 : x2 = (s0 - s1))
    (ex3 : x3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ex5 : x5 = (s0 - x4))
    (eS1 : S1 = s1)
    (eX2 : X2 = (S0 - S1))
    (eX3 : X3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (eX4 : X4 = (X2 * X3))
    (eX5 : X5 = (S0 - X4))
    (hl : s0 ≤ S0)
    : x5 ≤ X5 := by
  have h6 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h7 : x4 = 1/4*s0 - 1/4*s1 := by linear_combination ex4 + (x3)*ex2 + (s0 - s1)*ex3
  have h8 : x5 = 3/4*s0 + 1/4*s1 := by linear_combination ex5 - h7
  have h9 : X2 = S0 - s1 := by linear_combination eX2 - eS1
  have h10 : X4 = 1/4*S0 - 1/4*s1 := by linear_combination eX4 + (X3)*h9 + (S0 - s1)*eX3
  have h11 : X5 = 3/4*S0 + 1/4*s1 := by linear_combination eX5 - h10
  have h12 : (0:ℝ) ≤ 3/4*S0 - 3/4*s0 := by linear_combination 3/4*h6
  have h13 : x5 ≤ X5 := by linear_combination h12 + h8 - h11
  exact h13

/-- first cell follows its own initial temperature -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (Graph.row wf s u 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 3 5 (.bin .sub 0 4) rfl rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) (Graph.row wf s' u' 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s' u' 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s' u' 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 3 5 (.bin .sub 0 4) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core3 (s0 s1 x2 x3 x4 x6 S0 S1 X2 X3 X4 X6 : ℝ)
    (ex2 : x2 = (s0 - s1))
    (ex3 : x3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ex6 : x6 = (s1 + x4))
    (eS1 : S1 = s1)
    (eX2 : X2 = (S0 - S1))
    (eX3 : X3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (eX4 : X4 = (X2 * X3))
    (eX6 : X6 = (S1 + X4))
    (hl : s0 ≤ S0)
    : x6 ≤ X6 := by
  have h6 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h7 : x4 = 1/4*s0 - 1/4*s1 := by linear_combination ex4 + (x3)*ex2 + (s0 - s1)*ex3
  have h8 : x6 = 1/4*s0 + 3/4*s1 := by linear_combination ex6 + h7
  have h9 : X2 = S0 - s1 := by linear_combination eX2 - eS1
  have h10 : X4 = 1/4*S0 - 1/4*s1 := by linear_combination eX4 + (X3)*h9 + (S0 - s1)*eX3
  have h11 : X6 = 1/4*S0 + 3/4*s1 := by linear_combination eX6 + eS1 + h10
  have h12 : (0:ℝ) ≤ 1/4*S0 - 1/4*s0 := by linear_combination 1/4*h6
  have h13 : x6 ≤ X6 := by linear_combination h12 + h8 - h11
  exact h13

/-- second cell responds to the first -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 1) ≤ (n' 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 6) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 6) (Graph.row wf s u 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 4 6 (.bin .add 1 4) rfl rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) (Graph.row wf s' u' 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s' u' 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s' u' 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 4 6 (.bin .add 1 4) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 2 7])
def gStep : StepCert := ⟨100, gPlan, [(0, 742401, 63), (1, 742401, 63)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0)], [(742401, 63), (742401, 63)], [], 1, [(742401, 63), (742401, 63)], []⟩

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
def stepSource : Source := ⟨2, 0, 0, [
    .state 0,
    .state 1,
    .bin .sub 0 1,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 2 3,
    .bin .sub 0 4,
    .bin .add 1 4,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1],
  [5, 6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 8⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
