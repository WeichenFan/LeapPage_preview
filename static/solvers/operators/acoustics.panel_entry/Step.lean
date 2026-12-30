import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 3, [
    .bin .mul 1 2,
    .una .rcp 3,
    .bin .mul 4 5,
    .bin .add 0 6,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4020000000000000 (8) 1],
  [7], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 13⟩, ⟨.le, 3, 14⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 40, 27, [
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
    .ldF 39 7 0,
    .cvta 10 2,
    .madw 12 1 24 10,
    .ldF 7 12 0,
    .ldF 8 12 8,
    .ldF 9 12 16,
    .bin .mul 10 7 8,
    .una .rcp 13 9,
    .bin .mul 15 10 13,
    .immF 19 0,
    .bit .ge 15 7 19,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 21 4616189618054758400,
    .bit .le 19 7 21,
    .and32 20 16 19,
    .immF 23 13835058055282163712,
    .bit .ge 23 8 23,
    .and32 24 20 23,
    .immF 25 4611686018427387904,
    .bit .le 27 8 25,
    .and32 28 24 27,
    .immF 27 4607182418800017408,
    .bit .ge 31 9 27,
    .and32 32 28 31,
    .immF 29 4620693217682128896,
    .bit .le 35 9 29,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 38 39], .next⟩,
  ⟨some 3, true, [
    .and32 42 58 36,
    .bin .add 39 38 15,
    .immF 34 0,
    .bit .ge 45 38 34,
    .and32 46 42 45,
    .immF 36 4625196817309499392,
    .bit .le 49 38 36,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 38 39], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 8 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 39,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 0],
  [0, 0, 0],
  [0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(38, (.val 0)), (15, (.val 6))], [(58, (.flg true 0)), (36, (.flg false 252)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(39, (.val 0))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 u2 x4 x5 x6 x7 x13 y0 y1 y2 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = u2⁻¹)
    (ex6 : x6 = (x4 * x5))
    (ex7 : x7 = (s0 + x6))
    (ex13 : x13 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x13 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x7 - s0))
    (ey1 : y1 = (u2 * y0))
    (ey2 : y2 = (u0 * u1))
    : y1 = y2 := by
  have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex13
  have h8 : x6 = u0*u1*x5 := by linear_combination ex6 + (x5)*ex4
  have h9 : x7 = s0 + u0*u1*x5 := by linear_combination ex7 + h8
  have h10 : y0 = u0*u1*x5 := by linear_combination ey0 + h9
  have h11 : y1 = u0*u1*u2*x5 := by linear_combination ey1 + (u2)*h10
  have h12 : (0:ℝ) < u2 := by linear_combination h6
  have h13 : (u2)*x5 = 1 := by linear_combination (rcp_rel ex5 h12.ne')
  have h14 : 1 - u2*x5 = 0 := zero_of_mul (pow_pos h12 1).ne' (by linear_combination ((-u2)*(u2)^(0:ℕ)*(((u2)*x5)^(0:ℕ)))*h13)
  have h15 : -u0*u1 + u0*u1*u2*x5 = 0 := by linear_combination (-u0*u1)*h14
  have h16 : y1 = y2 := by linear_combination h11 - ey2 + h15
  exact h16

/-- projected load balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((u 2) * ((n 0) - (s 0))) = ((u 0) * (u 1))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 13) _ _ _ (Graph.row wf s u 0 4 (.bin .mul 1 2) rfl rfl) (Graph.row wf s u 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 9 13 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 13⟩ rfl) rfl rfl rfl

theorem core1 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x11 x13 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = u2⁻¹)
    (ex6 : x6 = (x4 * x5))
    (ex7 : x7 = (s0 + x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x11 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x13 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (-y1))
    (ey3 : y3 = (x7 - s0))
    : y2 ≤ y3 := by
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex8
  have h4 : (0:ℝ) ≤ 2 + u1 := by linear_combination g4 - ex11
  have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex13
  have h8 : y1 = 2*u0 := by linear_combination ey1 + (u0)*ey0
  have h9 : y2 = -2*u0 := by linear_combination ey2 - h8
  have h10 : x6 = u0*u1*x5 := by linear_combination ex6 + (x5)*ex4
  have h11 : x7 = s0 + u0*u1*x5 := by linear_combination ex7 + h10
  have h12 : y3 = u0*u1*x5 := by linear_combination ey3 + h11
  have h13 : (0:ℝ) < u2 := by linear_combination h6
  have h14 : (u2)*x5 = 1 := by linear_combination (rcp_rel ex5 h13.ne')
  have h15 : (0:ℝ) ≤ u1 + 2*u2 := by linear_combination h4 + 2*h6
  have h16 : (0:ℝ) ≤ u0*u1 + 2*u0*u2 := by linear_combination (mul_nonneg h2 h15)
  have h17 : (0:ℝ) ≤ 2*u0 + u0*u1*x5 := nonneg_of_mul (pow_pos h13 1) (by linear_combination h16 + (-((u0*u1)*(u2)^(0:ℕ)*(((u2)*x5)^(0:ℕ))))*h14)
  have h18 : y2 ≤ y3 := by linear_combination h17 + h9 - h12
  exact h18

/-- lower bound on the change -/
def Fact1 (s u n : Nat → ℝ) : Prop := (-((u 0) * (2:ℝ))) ≤ ((n 0) - (s 0))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 11) (g.valR s u 13) (2:ℝ) _ _ _ (Graph.row wf s u 0 4 (.bin .mul 1 2) rfl rfl) (Graph.row wf s u 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 11 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 9 13 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 8⟩ rfl) (h.get 4 ⟨.ge, 2, 11⟩ rfl) (h.get 6 ⟨.ge, 3, 13⟩ rfl) (by norm_num) rfl rfl rfl

theorem core2 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x12 x13 y0 y1 y2 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = u2⁻¹)
    (ex6 : x6 = (x4 * x5))
    (ex7 : x7 = (s0 + x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g6 : x13 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x7 - s0))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u0 * y1))
    : y0 ≤ y2 := by
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex8
  have h5 : (0:ℝ) ≤ 2 - u1 := by linear_combination g5 + ex12
  have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex13
  have h8 : x6 = u0*u1*x5 := by linear_combination ex6 + (x5)*ex4
  have h9 : x7 = s0 + u0*u1*x5 := by linear_combination ex7 + h8
  have h10 : y0 = u0*u1*x5 := by linear_combination ey0 + h9
  have h11 : y2 = 2*u0 := by linear_combination ey2 + (u0)*ey1
  have h12 : (0:ℝ) < u2 := by linear_combination h6
  have h13 : (u2)*x5 = 1 := by linear_combination (rcp_rel ex5 h12.ne')
  have h14 : (0:ℝ) ≤ -u1 + 2*u2 := by linear_combination h5 + 2*h6
  have h15 : (0:ℝ) ≤ -u0*u1 + 2*u0*u2 := by linear_combination (mul_nonneg h2 h14)
  have h16 : (0:ℝ) ≤ 2*u0 - u0*u1*x5 := nonneg_of_mul (pow_pos h12 1) (by linear_combination h15 + (-((-u0*u1)*(u2)^(0:ℕ)*(((u2)*x5)^(0:ℕ))))*h13)
  have h17 : y0 ≤ y2 := by linear_combination h16 + h10 - h11
  exact h17

/-- upper bound on the change -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) ≤ ((u 0) * (2:ℝ))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) _ (2:ℝ) _ (Graph.row wf s u 0 4 (.bin .mul 1 2) rfl rfl) (Graph.row wf s u 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 13 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 8⟩ rfl) (h.get 5 ⟨.le, 2, 12⟩ rfl) (h.get 6 ⟨.ge, 3, 13⟩ rfl) rfl (by norm_num) rfl

theorem core3 (s0 u0 u1 u2 x4 x5 x6 x7 S0 U0 U1 U2 X4 X5 X6 X7 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = u2⁻¹)
    (ex6 : x6 = (x4 * x5))
    (ex7 : x7 = (s0 + x6))
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX4 : X4 = (U0 * U1))
    (eX5 : X5 = U2⁻¹)
    (eX6 : X6 = (X4 * X5))
    (eX7 : X7 = (S0 + X6))
    (hl : s0 ≤ S0)
    : x7 ≤ X7 := by
  have h10 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h11 : x6 = u0*u1*x5 := by linear_combination ex6 + (x5)*ex4
  have h12 : x7 = s0 + u0*u1*x5 := by linear_combination ex7 + h11
  have h13 : X4 = u0*u1 := by linear_combination eX4 + (U1)*eU0 + (u0)*eU1
  have h14 : U2 = u2 := by linear_combination eU2
  have h15 : X5 = x5 := eX5.trans ((congrArg Inv.inv h14).trans ex5.symm)
  have h16 : X6 = u0*u1*x5 := by linear_combination eX6 + (X5)*h13 + (u0*u1)*h15
  have h17 : X7 = S0 + u0*u1*x5 := by linear_combination eX7 + h16
  have h18 : x7 ≤ X7 := by linear_combination h10 + h12 - h17
  exact h18

/-- entry increases with bending stiffness -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (Graph.row wf s u 0 4 (.bin .mul 1 2) rfl rfl) (Graph.row wf s u 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 6) rfl rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 3 rfl rfl).symm)) (Graph.row wf s' u' 0 4 (.bin .mul 1 2) rfl rfl) (Graph.row wf s' u' 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s' u' 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s' u' 3 7 (.bin .add 0 6) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fun _ _ h' => fact3 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 4 11])
def gStep : StepCert := ⟨100, gPlan, [(0, 786433, 67)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(786433, 67)], [], 1, [(786433, 67)], []⟩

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
def stepSource : Source := ⟨1, 3, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .state 0,
    .bin .mul 0 1,
    .una .rcp 2,
    .bin .mul 4 5,
    .bin .add 3 6,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4020000000000000 (8) 1],
  [7], [⟨.ge, 3, 8⟩, ⟨.le, 3, 9⟩, ⟨.ge, 0, 8⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 14⟩]⟩
def stepIds : List Nat := [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
