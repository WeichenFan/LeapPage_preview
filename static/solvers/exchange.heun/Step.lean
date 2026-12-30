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
    .bin .add 2 5,
    .bin .sub 7 6,
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 8 9,
    .bin .sub 0 10,
    .bin .add 1 10,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1],
  [11, 12], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 38, 52, 21, [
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
    .ldF 50 6 0,
    .ldF 51 6 8,
    .setpK .lt 2 7 1,
    .imm32 37 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 37 1,
    .imm32 35 0,
    .movF 48 51,
    .movF 49 50], .next⟩,
  ⟨some 3, true, [
    .bin .sub 11 49 48,
    .immF 16 4598175219545276416,
    .bin .mul 14 11 16,
    .bin .sub 17 49 14,
    .bin .add 20 48 14,
    .bin .add 23 11 17,
    .bin .sub 26 23 20,
    .immF 31 4593671619917905920,
    .bin .mul 29 26 31,
    .bin .sub 50 49 29,
    .bin .add 51 48 29,
    .immF 43 4641240890982006784,
    .bit .ge 16 49 43,
    .and32 17 37 16,
    .immF 45 4647503709213818880,
    .bit .le 20 49 45,
    .and32 21 17 20,
    .bit .ge 24 48 43,
    .and32 25 21 24,
    .bit .le 28 48 45,
    .and32 37 25 28,
    .add32 35 35 1,
    .setpR .lt 3 35 7,
    .movF 48 51,
    .movF 49 50], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 10 2,
    .madw 12 1 16 10,
    .cvta 14 3,
    .madw 16 1 4 14,
    .stF 12 0 50,
    .stF 12 8 51,
    .st32 16 0 37], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 9, 13, 14],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0],
  [2, 0, 4, 5, 6, 7, 8, 0, 10, 11, 12, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(49, (.val 0)), (48, (.val 1))], [(37, (.flg true 0)), (35, (.ctr 0)), (7, .TT), (1, .env)], [(2, .xO, 0), (3, .flag, 0)]⟩,
  ⟨[(50, (.val 0)), (51, (.val 1))], [(1, .env), (37, (.flg true 0))], [(2, .xO, 0), (3, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 x10 x11 x12 y0 y1 : ℝ)
    (ex11 : x11 = (s0 - x10))
    (ex12 : x12 = (s1 + x10))
    (ey0 : y0 = (x11 + x12))
    (ey1 : y1 = (s0 + s1))
    : y0 = y1 := by
  exact by linear_combination -ey1 + ey0 + ex12 + ex11

/-- energy in the two cells -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + (n 1)) = ((s 0) + (s 1))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) _ _ (Graph.row wf s u 9 11 (.bin .sub 0 10) rfl rfl) (Graph.row wf s u 10 12 (.bin .add 1 10) rfl rfl) rfl rfl

theorem core1 (s0 s1 x10 x11 x12 y0 y1 : ℝ)
    (ex11 : x11 = (s0 - x10))
    (ex12 : x12 = (s1 + x10))
    (ey0 : y0 = (s0 - x11))
    (ey1 : y1 = (x12 - s1))
    : y0 = y1 := by
  exact by linear_combination -ey1 + ey0 - ex12 - ex11

/-- symmetric heat transfer -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((s 0) - (n 0)) = ((n 1) - (s 1))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) _ _ (Graph.row wf s u 9 11 (.bin .sub 0 10) rfl rfl) (Graph.row wf s u 10 12 (.bin .add 1 10) rfl rfl) rfl rfl

theorem core2 (s0 s1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 S0 S1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : ℝ)
    (ex2 : x2 = (s0 - s1))
    (ex3 : x3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ex5 : x5 = (s0 - x4))
    (ex6 : x6 = (s1 + x4))
    (ex7 : x7 = (x2 + x5))
    (ex8 : x8 = (x7 - x6))
    (ex9 : x9 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 - x10))
    (eS1 : S1 = s1)
    (eX2 : X2 = (S0 - S1))
    (eX3 : X3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (eX4 : X4 = (X2 * X3))
    (eX5 : X5 = (S0 - X4))
    (eX6 : X6 = (S1 + X4))
    (eX7 : X7 = (X2 + X5))
    (eX8 : X8 = (X7 - X6))
    (eX9 : X9 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (eX10 : X10 = (X8 * X9))
    (eX11 : X11 = (S0 - X10))
    (hl : s0 ≤ S0)
    : x11 ≤ X11 := by
  have h6 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h7 : x4 = 1/4*s0 - 1/4*s1 := by linear_combination ex4 + (x3)*ex2 + (s0 - s1)*ex3
  have h8 : x5 = 3/4*s0 + 1/4*s1 := by linear_combination ex5 - h7
  have h9 : x7 = 7/4*s0 - 3/4*s1 := by linear_combination ex7 + ex2 + h8
  have h10 : x6 = 1/4*s0 + 3/4*s1 := by linear_combination ex6 + h7
  have h11 : x8 = 3/2*s0 - 3/2*s1 := by linear_combination ex8 + h9 - h10
  have h12 : x10 = 3/16*s0 - 3/16*s1 := by linear_combination ex10 + (x9)*h11 + (3/2*s0 - 3/2*s1)*ex9
  have h13 : x11 = 13/16*s0 + 3/16*s1 := by linear_combination ex11 - h12
  have h14 : X2 = S0 - s1 := by linear_combination eX2 - eS1
  have h15 : X4 = 1/4*S0 - 1/4*s1 := by linear_combination eX4 + (X3)*h14 + (S0 - s1)*eX3
  have h16 : X5 = 3/4*S0 + 1/4*s1 := by linear_combination eX5 - h15
  have h17 : X7 = 7/4*S0 - 3/4*s1 := by linear_combination eX7 + h14 + h16
  have h18 : X6 = 1/4*S0 + 3/4*s1 := by linear_combination eX6 + eS1 + h15
  have h19 : X8 = 3/2*S0 - 3/2*s1 := by linear_combination eX8 + h17 - h18
  have h20 : X10 = 3/16*S0 - 3/16*s1 := by linear_combination eX10 + (X9)*h19 + (3/2*S0 - 3/2*s1)*eX9
  have h21 : X11 = 13/16*S0 + 3/16*s1 := by linear_combination eX11 - h20
  have h22 : (0:ℝ) ≤ 13/16*S0 - 13/16*s0 := by linear_combination 13/16*h6
  have h23 : x11 ≤ X11 := by linear_combination h22 + h13 - h21
  exact h23

/-- first cell follows its own initial temperature -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (Graph.row wf s u 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 3 5 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 4 6 (.bin .add 1 4) rfl rfl) (Graph.row wf s u 5 7 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 6 8 (.bin .sub 7 6) rfl rfl) (Graph.row wf s u 7 9 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 8 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 9 11 (.bin .sub 0 10) rfl rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) (Graph.row wf s' u' 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s' u' 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s' u' 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 3 5 (.bin .sub 0 4) rfl rfl) (Graph.row wf s' u' 4 6 (.bin .add 1 4) rfl rfl) (Graph.row wf s' u' 5 7 (.bin .add 2 5) rfl rfl) (Graph.row wf s' u' 6 8 (.bin .sub 7 6) rfl rfl) (Graph.row wf s' u' 7 9 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s' u' 8 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s' u' 9 11 (.bin .sub 0 10) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core3 (s0 s1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 S0 S1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X12 : ℝ)
    (ex2 : x2 = (s0 - s1))
    (ex3 : x3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex4 : x4 = (x2 * x3))
    (ex5 : x5 = (s0 - x4))
    (ex6 : x6 = (s1 + x4))
    (ex7 : x7 = (x2 + x5))
    (ex8 : x8 = (x7 - x6))
    (ex9 : x9 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex10 : x10 = (x8 * x9))
    (ex12 : x12 = (s1 + x10))
    (eS1 : S1 = s1)
    (eX2 : X2 = (S0 - S1))
    (eX3 : X3 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (eX4 : X4 = (X2 * X3))
    (eX5 : X5 = (S0 - X4))
    (eX6 : X6 = (S1 + X4))
    (eX7 : X7 = (X2 + X5))
    (eX8 : X8 = (X7 - X6))
    (eX9 : X9 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (eX10 : X10 = (X8 * X9))
    (eX12 : X12 = (S1 + X10))
    (hl : s0 ≤ S0)
    : x12 ≤ X12 := by
  have h6 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h7 : x4 = 1/4*s0 - 1/4*s1 := by linear_combination ex4 + (x3)*ex2 + (s0 - s1)*ex3
  have h8 : x5 = 3/4*s0 + 1/4*s1 := by linear_combination ex5 - h7
  have h9 : x7 = 7/4*s0 - 3/4*s1 := by linear_combination ex7 + ex2 + h8
  have h10 : x6 = 1/4*s0 + 3/4*s1 := by linear_combination ex6 + h7
  have h11 : x8 = 3/2*s0 - 3/2*s1 := by linear_combination ex8 + h9 - h10
  have h12 : x10 = 3/16*s0 - 3/16*s1 := by linear_combination ex10 + (x9)*h11 + (3/2*s0 - 3/2*s1)*ex9
  have h13 : x12 = 3/16*s0 + 13/16*s1 := by linear_combination ex12 + h12
  have h14 : X2 = S0 - s1 := by linear_combination eX2 - eS1
  have h15 : X4 = 1/4*S0 - 1/4*s1 := by linear_combination eX4 + (X3)*h14 + (S0 - s1)*eX3
  have h16 : X5 = 3/4*S0 + 1/4*s1 := by linear_combination eX5 - h15
  have h17 : X7 = 7/4*S0 - 3/4*s1 := by linear_combination eX7 + h14 + h16
  have h18 : X6 = 1/4*S0 + 3/4*s1 := by linear_combination eX6 + eS1 + h15
  have h19 : X8 = 3/2*S0 - 3/2*s1 := by linear_combination eX8 + h17 - h18
  have h20 : X10 = 3/16*S0 - 3/16*s1 := by linear_combination eX10 + (X9)*h19 + (3/2*S0 - 3/2*s1)*eX9
  have h21 : X12 = 3/16*S0 + 13/16*s1 := by linear_combination eX12 + eS1 + h20
  have h22 : (0:ℝ) ≤ 3/16*S0 - 3/16*s0 := by linear_combination 3/16*h6
  have h23 : x12 ≤ X12 := by linear_combination h22 + h13 - h21
  exact h23

/-- second cell responds to the first -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 1) ≤ (n' 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 12) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 12) (Graph.row wf s u 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 3 5 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 4 6 (.bin .add 1 4) rfl rfl) (Graph.row wf s u 5 7 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 6 8 (.bin .sub 7 6) rfl rfl) (Graph.row wf s u 7 9 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 8 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 10 12 (.bin .add 1 10) rfl rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) (Graph.row wf s' u' 0 2 (.bin .sub 0 1) rfl rfl) (Graph.row wf s' u' 1 3 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s' u' 2 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 3 5 (.bin .sub 0 4) rfl rfl) (Graph.row wf s' u' 4 6 (.bin .add 1 4) rfl rfl) (Graph.row wf s' u' 5 7 (.bin .add 2 5) rfl rfl) (Graph.row wf s' u' 6 8 (.bin .sub 7 6) rfl rfl) (Graph.row wf s' u' 7 9 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s' u' 8 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s' u' 10 12 (.bin .add 1 10) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 2 13])
def gStep : StepCert := ⟨100, gPlan, [(0, 568001, 62), (1, 568001, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0)], [(568001, 62), (568001, 62)], [], 1, [(568001, 62), (568001, 62)], []⟩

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
    .bin .add 2 5,
    .bin .sub 7 6,
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 8 9,
    .bin .sub 0 10,
    .bin .add 1 10,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1],
  [11, 12], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
