import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 1, [
    .lit 0x3fbaaaaaaaaaaaab (10416666666666667) 100000000000000000,
    .lit 0x3fd4000000000000 (5) 16,
    .bin .mul 2 3,
    .bin .add 1 5,
    .bin .mul 4 6,
    .bin .add 0 7,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [8, 6], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 10⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 51, 43, 27, [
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
    .madw 7 1 16 5,
    .ldF 41 7 0,
    .ldF 42 7 8,
    .cvta 11 2,
    .madw 13 1 8 11,
    .ldF 12 13 0,
    .immF 15 4592170420042115755,
    .bin .mul 13 12 15,
    .immF 17 13875590451928498176,
    .bit .ge 15 12 17,
    .imm32 50 1,
    .and32 16 50 15,
    .immF 19 4652218415073722368,
    .bit .le 19 12 19,
    .and32 20 16 19,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 50 1,
    .imm32 48 0,
    .movF 39 42,
    .movF 40 41], .next⟩,
  ⟨some 3, true, [
    .and32 26 50 20,
    .bin .add 42 39 13,
    .immF 24 4599301119452119040,
    .bin .mul 23 24 42,
    .bin .add 41 40 23,
    .immF 34 13875590451928498176,
    .bit .ge 29 40 34,
    .and32 30 26 29,
    .immF 36 4652218415073722368,
    .bit .le 33 40 36,
    .and32 34 30 33,
    .bit .ge 37 39 34,
    .and32 38 34 37,
    .bit .le 41 39 36,
    .and32 50 38 41,
    .add32 48 48 1,
    .setpR .lt 3 48 8,
    .movF 39 42,
    .movF 40 41], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 3,
    .madw 18 1 16 16,
    .cvta 20 4,
    .madw 22 1 4 20,
    .stF 18 0 41,
    .stF 18 8 42,
    .st32 22 0 50], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 9, 10],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 0, 5, 0, 4, 0, 0, 0, 5, 0, 0],
  [0, 0, 0, 0],
  [0, 6, 0, 7, 8, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(39, (.val 1)), (13, (.val 5)), (40, (.val 0))], [(50, (.flg true 0)), (20, (.flg false 48)), (48, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(41, (.val 0)), (42, (.val 1))], [(1, .env), (50, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s1 u0 x3 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex3 : x3 = ((10416666666666667:ℤ):ℝ)/((100000000000000000:ℕ):ℝ))
    (ex5 : x5 = (u0 * x3))
    (ex6 : x6 = (s1 + x5))
    (ey0 : y0 = ((5:ℤ):ℝ)/((16:ℕ):ℝ))
    (ey1 : y1 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x6 - s1))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (u0 * y0))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = ((1:ℤ):ℝ)/((100000000000000000:ℕ):ℝ))
    (ey7 : y7 = (u0 * y6))
    : y5 = y7 := by
  have h4 : x5 = 10416666666666667/100000000000000000*u0 := by linear_combination ex5 + (u0)*ex3
  have h5 : x6 = s1 + 10416666666666667/100000000000000000*u0 := by linear_combination ex6 + h4
  have h6 : y2 = 10416666666666667/100000000000000000*u0 := by linear_combination ey2 + h5
  have h7 : y3 = 31250000000000001/100000000000000000*u0 := by linear_combination ey3 + (y2)*ey1 + (3)*h6
  have h8 : y4 = 5/16*u0 := by linear_combination ey4 + (u0)*ey0
  have h9 : y5 = 1/100000000000000000*u0 := by linear_combination ey5 + h7 - h8
  have h10 : y7 = 1/100000000000000000*u0 := by linear_combination ey7 + (u0)*ey6
  have h11 : y5 = y7 := by linear_combination h9 - h10
  exact h11

/-- angular impulse residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((3:ℝ) * ((n 1) - (s 1))) - ((u 0) * (5/16:ℝ))) = ((u 0) * (1/100000000000000000:ℝ))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (5/16:ℝ) (3:ℝ) _ _ _ _ (1/100000000000000000:ℝ) _ (Graph.row wf s u 0 3 (.lit 0x3fbaaaaaaaaaaaab (10416666666666667) 100000000000000000) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 3 6 (.bin .add 1 5) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl

theorem core1 (s0 x4 x6 x7 x8 y0 y1 y2 : ℝ)
    (ex4 : x4 = ((5:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex7 : x7 = (x4 * x6))
    (ex8 : x8 = (s0 + x7))
    (ey0 : y0 = (x8 - s0))
    (ey1 : y1 = ((5:ℤ):ℝ)/((16:ℕ):ℝ))
    (ey2 : y2 = (x6 * y1))
    : y0 = y2 := by
  norm_num at ex4 ey1
  linear_combination (-1) * ey2 + (-x6) * ey1 + ey0 + ex8 + ex7 + (x6) * ex4

/-- displacement from final speed -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = ((n 1) * (5/16:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) _ (5/16:ℝ) _ (Graph.row wf s u 1 4 (.lit 0x3fd4000000000000 (5) 16) rfl rfl) (Graph.row wf s u 4 7 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 5 8 (.bin .add 0 7) rfl rfl) rfl (by norm_num) rfl

theorem core2 (s0 s1 u0 x3 x4 x5 x6 x7 x8 S0 S1 U0 X3 X4 X5 X6 X7 X8 : ℝ)
    (ex3 : x3 = ((10416666666666667:ℤ):ℝ)/((100000000000000000:ℕ):ℝ))
    (ex4 : x4 = ((5:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex5 : x5 = (u0 * x3))
    (ex6 : x6 = (s1 + x5))
    (ex7 : x7 = (x4 * x6))
    (ex8 : x8 = (s0 + x7))
    (eS0 : S0 = s0)
    (eS1 : S1 = s1)
    (eX3 : X3 = ((10416666666666667:ℤ):ℝ)/((100000000000000000:ℕ):ℝ))
    (eX4 : X4 = ((5:ℤ):ℝ)/((16:ℕ):ℝ))
    (eX5 : X5 = (U0 * X3))
    (eX6 : X6 = (S1 + X5))
    (eX7 : X7 = (X4 * X6))
    (eX8 : X8 = (S0 + X7))
    (hl : u0 ≤ U0)
    : x8 ≤ X8 := by
  have h8 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h9 : x5 = 10416666666666667/100000000000000000*u0 := by linear_combination ex5 + (u0)*ex3
  have h10 : x6 = s1 + 10416666666666667/100000000000000000*u0 := by linear_combination ex6 + h9
  have h11 : x7 = 5/16*s1 + 10416666666666667/320000000000000000*u0 := by linear_combination ex7 + (x6)*ex4 + (5/16)*h10
  have h12 : x8 = s0 + 5/16*s1 + 10416666666666667/320000000000000000*u0 := by linear_combination ex8 + h11
  have h13 : X5 = 10416666666666667/100000000000000000*U0 := by linear_combination eX5 + (U0)*eX3
  have h14 : X6 = 10416666666666667/100000000000000000*U0 + s1 := by linear_combination eX6 + eS1 + h13
  have h15 : X7 = 10416666666666667/320000000000000000*U0 + 5/16*s1 := by linear_combination eX7 + (X6)*eX4 + (5/16)*h14
  have h16 : X8 = 10416666666666667/320000000000000000*U0 + s0 + 5/16*s1 := by linear_combination eX8 + eS0 + h15
  have h17 : (0:ℝ) ≤ 10416666666666667/320000000000000000*U0 - 10416666666666667/320000000000000000*u0 := by linear_combination 10416666666666667/320000000000000000*h8
  have h18 : x8 ≤ X8 := by linear_combination h17 + h12 - h16
  exact h18

/-- final angle with held torque -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (Graph.row wf s u 0 3 (.lit 0x3fbaaaaaaaaaaaab (10416666666666667) 100000000000000000) rfl rfl) (Graph.row wf s u 1 4 (.lit 0x3fd4000000000000 (5) 16) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 3 6 (.bin .add 1 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 5 8 (.bin .add 0 7) rfl rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) (Graph.row wf s' u' 0 3 (.lit 0x3fbaaaaaaaaaaaab (10416666666666667) 100000000000000000) rfl rfl) (Graph.row wf s' u' 1 4 (.lit 0x3fd4000000000000 (5) 16) rfl rfl) (Graph.row wf s' u' 2 5 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 3 6 (.bin .add 1 5) rfl rfl) (Graph.row wf s' u' 4 7 (.bin .mul 4 6) rfl rfl) (Graph.row wf s' u' 5 8 (.bin .add 0 7) rfl rfl) ((Graph.input wf s u 0 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 2 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 3 8])
def gStep : StepCert := ⟨100, gPlan, [(0, 67875, 58), (1, 639673, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(67875, 58), (639673, 62)], [], 1, [(67875, 58), (639673, 62)], []⟩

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
def stepSource : Source := ⟨2, 0, 1, [
    .state 0,
    .state 1,
    .act 0,
    .lit 0x3fbaaaaaaaaaaaab (10416666666666667) 100000000000000000,
    .lit 0x3fd4000000000000 (5) 16,
    .bin .mul 2 3,
    .bin .add 1 5,
    .bin .mul 4 6,
    .bin .add 0 7,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [8, 6], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 10⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
