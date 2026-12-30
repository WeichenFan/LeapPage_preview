import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 2, [
    .bin .mul 0 3,
    .bin .mul 0 4,
    .bin .add 1 6,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [5, 7, 2], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 11⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 9⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 9⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 67, 53, 30, [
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
    .madw 7 1 24 5,
    .ldF 51 7 0,
    .ldF 52 7 8,
    .ldF 14 7 16,
    .cvta 12 2,
    .madw 14 1 16 12,
    .ldF 15 14 0,
    .ldF 16 14 8,
    .immF 18 0,
    .bit .ge 15 14 18,
    .imm32 66 1,
    .and32 16 66 15,
    .immF 20 4616189618054758400,
    .bit .le 19 14 20,
    .and32 20 16 19,
    .immF 26 4602678819172646912,
    .bit .ge 23 15 26,
    .and32 24 20 23,
    .immF 28 4611686018427387904,
    .bit .le 27 15 28,
    .and32 28 24 27,
    .bit .ge 31 16 26,
    .and32 32 28 31,
    .bit .le 35 16 28,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 66 1,
    .imm32 64 0,
    .movF 49 52,
    .movF 50 51], .next⟩,
  ⟨some 3, true, [
    .and32 42 66 36,
    .bin .mul 51 50 15,
    .bin .mul 32 50 16,
    .bin .add 52 49 32,
    .immF 43 13835058055282163712,
    .bit .ge 45 50 43,
    .and32 46 42 45,
    .immF 45 4611686018427387904,
    .bit .le 49 50 45,
    .and32 50 46 49,
    .bit .ge 53 49 43,
    .and32 54 50 53,
    .bit .le 57 49 45,
    .and32 66 54 57,
    .add32 64 64 1,
    .setpR .lt 3 64 8,
    .movF 49 52,
    .movF 50 51], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 24 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 51,
    .stF 20 8 52,
    .stF 20 16 14,
    .st32 24 0 66], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 8, 9, 10, 11, 12],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 0, 4, 0, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 0],
  [0, 0, 0, 0],
  [0, 5, 6, 7, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(50, (.val 0)), (15, (.val 3)), (16, (.val 4)), (49, (.val 1)), (14, (.val 2))], [(66, (.flg true 0)), (36, (.flg false 1008)), (64, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(51, (.val 0)), (52, (.val 1)), (14, (.val 2))], [(1, .env), (66, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x5 y0 : ℝ)
    (ex5 : x5 = (s0 * u0))
    (ey0 : y0 = (s0 * u0))
    : x5 = y0 := by
  have h4 : x5 = y0 := by linear_combination ex5 - ey0
  exact h4

/-- state cotangent chain rule -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = ((s 0) * (u 0))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 3) (g.valR s u 5) _ (Graph.row wf s u 0 5 (.bin .mul 0 3) rfl rfl) rfl

theorem core1 (s0 s1 u1 x6 x7 y0 y1 : ℝ)
    (ex6 : x6 = (s0 * u1))
    (ex7 : x7 = (s1 + x6))
    (ey0 : y0 = (s0 * u1))
    (ey1 : y1 = (s1 + y0))
    : x7 = y1 := by
  have h6 : x7 = s0*u1 + s1 := by linear_combination ex7 + ex6
  have h7 : y1 = s0*u1 + s1 := by linear_combination ey1 + ey0
  have h8 : x7 = y1 := by linear_combination h6 - h7
  exact h8

/-- input cotangent accumulation -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = ((s 1) + ((s 0) * (u 1)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) _ _ (Graph.row wf s u 1 6 (.bin .mul 0 4) rfl rfl) (Graph.row wf s u 2 7 (.bin .add 1 6) rfl rfl) rfl rfl

theorem core2 (s2 n2 : ℝ)
    (en2 : n2 = s2)
    : n2 = s2 := by
  have h2 : n2 = s2 := by linear_combination en2
  exact h2

/-- kink counter balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 2) = (s 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 2) _ rfl

theorem core3 (s0 u0 x5 x9 x12 y0 y1 y2 y3 : ℝ)
    (ex5 : x5 = (s0 * u0))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g6 : x12 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g7 : u0 ≤ x9 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = |x5|)
    (ey1 : y1 = |s0|)
    (ey2 : y2 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  rcases lt_or_ge s0 0 with c0 | c0
  · have h0 : (0:ℝ) < -s0 := by linear_combination c0
    have h3 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g6 - ex12
    have h4 : (0:ℝ) ≤ 2 - u0 := by linear_combination g7 + ex9
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ -s0*u0 := by linear_combination (mul_pos h0 h5)
    have h7 : x5 ≤ 0 := by linear_combination h6 + ex5
    have h8 : y0 = -s0*u0 := by linear_combination (abs_no ey0 h7) - ex5
    have h9 : y3 = -2*s0 := by linear_combination ey3 + (y2)*(abs_no ey1 c0.le) + (-s0)*ey2
    have h10 : (0:ℝ) ≤ -2*s0 + s0*u0 := by linear_combination (mul_nonneg h0.le h4)
    have h11 : y0 ≤ y3 := by linear_combination h10 + h8 - h9
    exact h11
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination c0
    have h3 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g6 - ex12
    have h4 : (0:ℝ) ≤ 2 - u0 := by linear_combination g7 + ex9
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ s0*u0 := by linear_combination (mul_nonneg h0 h5.le)
    have h7 : 0 ≤ x5 := by linear_combination h6 - ex5
    have h8 : y0 = s0*u0 := by linear_combination (abs_yes ey0 h7) + ex5
    have h9 : y3 = 2*s0 := by linear_combination ey3 + (y2)*(abs_yes ey1 c0) + (s0)*ey2
    have h10 : (0:ℝ) ≤ 2*s0 - s0*u0 := by linear_combination (mul_nonneg h0 h4)
    have h11 : y0 ≤ y3 := by linear_combination h10 + h8 - h9
    exact h11

/-- state cotangent stability -/
def Fact3 (s u n : Nat → ℝ) : Prop := |(n 0)| ≤ (|(s 0)| * (2:ℝ))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 3) (g.valR s u 5) (g.valR s u 9) (g.valR s u 12) _ _ (2:ℝ) _ (Graph.row wf s u 0 5 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 6 ⟨.ge, 3, 12⟩ rfl) (h.get 7 ⟨.le, 3, 9⟩ rfl) rfl rfl (by norm_num) rfl

theorem core4 (s0 s1 u1 x6 x7 x9 x12 y0 y1 y2 y3 y4 : ℝ)
    (ex6 : x6 = (s0 * u1))
    (ex7 : x7 = (s1 + x6))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g8 : x12 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g9 : u1 ≤ x9 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x7 - s1))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s0|)
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y2 * y3))
    : y1 ≤ y4 := by
  rcases lt_or_ge s0 0 with c0 | c0
  · have h0 : (0:ℝ) < -s0 := by linear_combination c0
    have h5 : (0:ℝ) ≤ -1/2 + u1 := by linear_combination g8 - ex12
    have h6 : (0:ℝ) ≤ 2 - u1 := by linear_combination g9 + ex9
    have h7 : x7 = s0*u1 + s1 := by linear_combination ex7 + ex6
    have h8 : y0 = s0*u1 := by linear_combination ey0 + h7
    have h9 : (0:ℝ) < u1 := by linear_combination h5
    have h10 : (0:ℝ) ≤ -s0*u1 := by linear_combination (mul_pos h0 h9)
    have h11 : y0 ≤ 0 := by linear_combination h10 + h8
    have h12 : y1 = -s0*u1 := by linear_combination (abs_no ey1 h11) - h8
    have h13 : y4 = -2*s0 := by linear_combination ey4 + (y3)*(abs_no ey2 c0.le) + (-s0)*ey3
    have h14 : (0:ℝ) ≤ -2*s0 + s0*u1 := by linear_combination (mul_nonneg h0.le h6)
    have h15 : y1 ≤ y4 := by linear_combination h14 + h12 - h13
    exact h15
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination c0
    have h5 : (0:ℝ) ≤ -1/2 + u1 := by linear_combination g8 - ex12
    have h6 : (0:ℝ) ≤ 2 - u1 := by linear_combination g9 + ex9
    have h7 : x7 = s0*u1 + s1 := by linear_combination ex7 + ex6
    have h8 : y0 = s0*u1 := by linear_combination ey0 + h7
    have h9 : (0:ℝ) < u1 := by linear_combination h5
    have h10 : (0:ℝ) ≤ s0*u1 := by linear_combination (mul_nonneg h0 h9.le)
    have h11 : 0 ≤ y0 := by linear_combination h10 - h8
    have h12 : y1 = s0*u1 := by linear_combination (abs_yes ey1 h11) + h8
    have h13 : y4 = 2*s0 := by linear_combination ey4 + (y3)*(abs_yes ey2 c0) + (s0)*ey3
    have h14 : (0:ℝ) ≤ 2*s0 - s0*u1 := by linear_combination (mul_nonneg h0 h6)
    have h15 : y1 ≤ y4 := by linear_combination h14 + h12 - h13
    exact h15

/-- input cotangent increment -/
def Fact4 (s u n : Nat → ℝ) : Prop := |((n 1) - (s 1))| ≤ (|(s 0)| * (2:ℝ))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 12) _ _ _ (2:ℝ) _ (Graph.row wf s u 1 6 (.bin .mul 0 4) rfl rfl) (Graph.row wf s u 2 7 (.bin .add 1 6) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 8 ⟨.ge, 4, 12⟩ rfl) (h.get 9 ⟨.le, 4, 9⟩ rfl) rfl rfl rfl (by norm_num) rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 5 8])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 70), (1, 655361, 69), (2, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 70), (655361, 69), (0, 0)], [], 1, [(524289, 70), (655361, 69), (0, 0)], []⟩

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
def stepSource : Source := ⟨3, 1, 1, [
    .act 0,
    .inp 0,
    .state 0,
    .bin .mul 1 2,
    .bin .mul 0 2,
    .state 1,
    .bin .add 4 5,
    .state 2,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [3, 6, 7], [⟨.ge, 2, 8⟩, ⟨.le, 2, 9⟩, ⟨.ge, 5, 8⟩, ⟨.le, 5, 9⟩, ⟨.ge, 7, 10⟩, ⟨.le, 7, 11⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 9⟩, ⟨.ge, 0, 12⟩, ⟨.le, 0, 9⟩]⟩
def stepIds : List Nat := [4, 3, 0, 5, 6, 1, 7, 2, 8, 9, 10, 11, 12]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
