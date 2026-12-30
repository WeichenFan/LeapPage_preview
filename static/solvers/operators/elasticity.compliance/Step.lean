import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 1, [
    .una .rcp 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1],
  [2], [⟨.ge, 1, 3⟩, ⟨.le, 1, 4⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 35, 14, 25, [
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
    .ldF 13 7 0,
    .cvta 10 2,
    .madw 12 1 8 10,
    .ldF 5 12 0,
    .una .rcp 6 5,
    .immF 9 4602678819172646912,
    .bit .ge 15 5 9,
    .imm32 34 1,
    .and32 16 34 15,
    .immF 11 4620693217682128896,
    .bit .le 19 5 11,
    .and32 20 16 19,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 34 1,
    .imm32 32 0], .next⟩,
  ⟨some 3, true, [
    .and32 34 34 20,
    .add32 32 32 1,
    .setpR .lt 3 32 8,
    .movF 13 6], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 15 3,
    .madw 17 1 8 15,
    .cvta 19 4,
    .madw 21 1 4 19,
    .stF 17 0 13,
    .st32 21 0 34], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(6, (.val 2))], [(34, (.flg true 0)), (20, (.flg false 3)), (32, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(13, (.val 0))], [(1, .env), (34, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0)]

theorem core0 (u0 x2 x3 y0 y1 : ℝ)
    (ex2 : x2 = u0⁻¹)
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x3 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x2 * u0))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g0 - ex3
  have h2 : (0:ℝ) < u0 := by linear_combination h0
  have h3 : (u0)*x2 = 1 := by linear_combination (rcp_rel ex2 h2.ne')
  have h4 : -1 + u0*x2 = 0 := zero_of_mul (pow_pos h2 1).ne' (by linear_combination ((u0)*(u0)^(0:ℕ)*(((u0)*x2)^(0:ℕ)))*h3)
  have h5 : y0 = y1 := by linear_combination ey0 - ey1 + h4
  exact h5

/-- spring compliance residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) * (u 0)) = (1:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 1 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) _ (1:ℝ) (Graph.row wf s u 0 2 (.una .rcp 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 1, 3⟩ rfl) rfl (by norm_num)

theorem core1 (u0 x2 x3 y0 : ℝ)
    (ex2 : x2 = u0⁻¹)
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x3 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x2 := by
  have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g0 - ex3
  have h2 : (0:ℝ) < u0 := by linear_combination h0
  have h3 : (0:ℝ) < x2 := rcp_pos ex2 h2
  have h4 : y0 < x2 := by linear_combination h3 + ey0
  exact h4

/-- compliance is positive -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (0:ℝ) (Graph.row wf s u 0 2 (.una .rcp 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 1, 3⟩ rfl) (by norm_num)

theorem core2 (u0 x2 x3 y0 : ℝ)
    (ex2 : x2 = u0⁻¹)
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x3 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    : x2 ≤ y0 := by
  have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g0 - ex3
  have h2 : (0:ℝ) < u0 := by linear_combination h0
  have h4 : (u0)*x2 = 1 := by linear_combination (rcp_rel ex2 h2.ne')
  have h5 : (0:ℝ) ≤ -1 + 2*u0 := by linear_combination 2*h0
  have h6 : (0:ℝ) ≤ 2 - x2 := nonneg_of_mul (pow_pos h2 1) (by linear_combination h5 + (-((-1)*(u0)^(0:ℕ)*(((u0)*x2)^(0:ℕ))))*h4)
  have h7 : x2 ≤ y0 := by linear_combination h6 - ey0
  exact h7

/-- compliance upper bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (2:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (2:ℝ) (Graph.row wf s u 0 2 (.una .rcp 1) rfl rfl) (Graph.row wf s u 1 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 1, 3⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 2 3])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 71)], [(0, 0, 0), (1, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0)], [(524289, 71)], [], 1, [(524289, 71)], []⟩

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
    .inp 0,
    .una .rcp 0,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1],
  [1], [⟨.ge, 0, 2⟩, ⟨.le, 0, 3⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
