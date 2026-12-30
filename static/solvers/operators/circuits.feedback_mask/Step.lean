import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 3, [
    .bin .mul 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 6 4,
    .bin .mul 0 7,
    .bin .add 5 8,
    .bin .mul 3 4,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1,
    .lit 0x0000000000000000 (0) 1],
  [9, 10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩, ⟨.ge, 4, 13⟩, ⟨.le, 4, 6⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 51, 29, [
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
    .ldF 49 7 0,
    .ldF 50 7 8,
    .cvta 11 2,
    .madw 13 1 24 11,
    .ldF 12 13 0,
    .ldF 13 13 8,
    .ldF 14 13 16,
    .bin .mul 15 12 14,
    .immF 35 4607182418800017408,
    .bin .sub 18 35 14,
    .bin .mul 21 13 14,
    .immF 29 13902612049692721152,
    .bit .ge 15 12 29,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 31 4679240012837945344,
    .bit .le 19 12 31,
    .and32 20 16 19,
    .bit .ge 23 13 29,
    .and32 24 20 23,
    .bit .le 27 13 31,
    .and32 28 24 27,
    .immF 33 0,
    .bit .ge 31 14 33,
    .and32 32 28 31,
    .bit .le 35 14 35,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 48 49], .next⟩,
  ⟨some 3, true, [
    .and32 42 58 36,
    .bin .mul 36 48 18,
    .bin .add 49 15 36,
    .immF 43 13902612049692721152,
    .bit .ge 45 48 43,
    .and32 46 42 45,
    .immF 45 4679240012837945344,
    .bit .le 49 48 45,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 48 49,
    .movF 50 21], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 16 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 49,
    .stF 20 8 50,
    .st32 24 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 0, 7, 10, 0, 2, 0, 0, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 7, 0, 0],
  [0, 0, 0],
  [0, 8, 9, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(48, (.val 0)), (18, (.val 7)), (15, (.val 5)), (21, (.val 10))], [(58, (.flg true 0)), (36, (.flg false 252)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(49, (.val 0)), (50, (.val 1))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u2 x5 x6 x7 x8 x9 y0 y1 y2 : ℝ)
    (ex5 : x5 = (u0 * u2))
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (x6 - u2))
    (ex8 : x8 = (s0 * x7))
    (ex9 : x9 = (x5 + x8))
    (ey0 : y0 = (x9 - s0))
    (ey1 : y1 = (u0 - s0))
    (ey2 : y2 = (u2 * y1))
    : y0 = y2 := by
  have h6 : x7 = 1 - u2 := by linear_combination ex7 + ex6
  have h7 : x8 = s0 - s0*u2 := by linear_combination ex8 + (s0)*h6
  have h8 : x9 = s0 - s0*u2 + u0*u2 := by linear_combination ex9 + ex5 + h7
  have h9 : y0 = -s0*u2 + u0*u2 := by linear_combination ey0 + h8
  have h10 : y2 = -s0*u2 + u0*u2 := by linear_combination ey2 + (u2)*ey1
  have h11 : y0 = y2 := by linear_combination h9 - h10
  exact h11

/-- retained increment -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = ((u 2) * ((u 0) - (s 0)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) _ _ _ (Graph.row wf s u 0 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .mul 0 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .add 5 8) rfl rfl) rfl rfl rfl

theorem core1 (u1 u2 x10 y0 y1 y2 y3 : ℝ)
    (ex10 : x10 = (u1 * u2))
    (ey0 : y0 = (u1 - x10))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - u2))
    (ey3 : y3 = (u1 * y2))
    : y0 = y3 := by
  have h4 : y2 = 1 - u2 := by linear_combination ey2 + ey1
  have h5 : y0 = u1 - u1*u2 := by linear_combination ey0 - ex10
  have h6 : y3 = u1 - u1*u2 := by linear_combination ey3 + (u1)*h4
  have h7 : y0 = y3 := by linear_combination h5 - h6
  exact h7

/-- suppressed output share -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((u 1) - (n 1)) = ((u 1) * ((1:ℝ) - (u 2)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl)]
  exact core1 (g.valR s u 3) (g.valR s u 4) (g.valR s u 10) _ (1:ℝ) _ _ (Graph.row wf s u 5 10 (.bin .mul 3 4) rfl rfl) rfl (by norm_num) rfl rfl

theorem core2 (s0 u0 u1 u2 x5 x6 x7 x8 x9 x10 y0 y1 y2 y3 : ℝ)
    (ex5 : x5 = (u0 * u2))
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (x6 - u2))
    (ex8 : x8 = (s0 * x7))
    (ex9 : x9 = (x5 + x8))
    (ex10 : x10 = (u1 * u2))
    (ey0 : y0 = (x9 - s0))
    (ey1 : y1 = (u1 * y0))
    (ey2 : y2 = (u0 - s0))
    (ey3 : y3 = (x10 * y2))
    : y1 = y3 := by
  have h8 : x7 = 1 - u2 := by linear_combination ex7 + ex6
  have h9 : x8 = s0 - s0*u2 := by linear_combination ex8 + (s0)*h8
  have h10 : x9 = s0 - s0*u2 + u0*u2 := by linear_combination ex9 + ex5 + h9
  have h11 : y0 = -s0*u2 + u0*u2 := by linear_combination ey0 + h10
  have h12 : y1 = -s0*u1*u2 + u0*u1*u2 := by linear_combination ey1 + (u1)*h11
  have h13 : y3 = -s0*u1*u2 + u0*u1*u2 := by linear_combination ey3 + (y2)*ex10 + (u1*u2)*ey2
  have h14 : y1 = y3 := by linear_combination h12 - h13
  exact h14

/-- both writes share the enable -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((u 1) * ((n 0) - (s 0))) = ((n 1) * ((u 0) - (s 0)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) _ _ _ _ (Graph.row wf s u 0 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .mul 0 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .add 5 8) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 4) rfl rfl) rfl rfl rfl rfl

theorem core3 (s0 u0 u2 x5 x6 x7 x8 x9 x13 y0 y1 y2 y3 : ℝ)
    (ex5 : x5 = (u0 * u2))
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (x6 - u2))
    (ex8 : x8 = (s0 * x7))
    (ex9 : x9 = (x5 + x8))
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x13 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x6 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x9 - s0))
    (ey1 : y1 = (x9 - u0))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 ≤ y3 := by
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g6 - ex13
  have h5 : (0:ℝ) ≤ 1 - u2 := by linear_combination g7 + ex6
  have h6 : x7 = 1 - u2 := by linear_combination ex7 + ex6
  have h7 : x8 = s0 - s0*u2 := by linear_combination ex8 + (s0)*h6
  have h8 : x9 = s0 - s0*u2 + u0*u2 := by linear_combination ex9 + ex5 + h7
  have h9 : y0 = -s0*u2 + u0*u2 := by linear_combination ey0 + h8
  have h10 : y1 = s0 - s0*u2 - u0 + u0*u2 := by linear_combination ey1 + h8
  have h11 : y2 = 2*s0*u0*u2 - 2*s0*u0*u2^(2:ℕ) - s0^(2:ℕ)*u2 + s0^(2:ℕ)*u2^(2:ℕ) - u0^(2:ℕ)*u2 + u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey2 + (y1)*h9 + (-s0*u2 + u0*u2)*h10
  have h12 : (0:ℝ) ≤ -2*s0*u0 + s0^(2:ℕ) + u0^(2:ℕ) := by linear_combination (sq_nonneg (s0 - u0))
  have h13 : (0:ℝ) ≤ -2*s0*u0 + 2*s0*u0*u2 + s0^(2:ℕ) - s0^(2:ℕ)*u2 + u0^(2:ℕ) - u0^(2:ℕ)*u2 := by linear_combination (mul_nonneg h5 h12)
  have h14 : (0:ℝ) ≤ -2*s0*u0*u2 + 2*s0*u0*u2^(2:ℕ) + s0^(2:ℕ)*u2 - s0^(2:ℕ)*u2^(2:ℕ) + u0^(2:ℕ)*u2 - u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination (mul_nonneg h4 h13)
  have h15 : y2 ≤ y3 := by linear_combination h14 + h11 - ey3
  exact h15

/-- retained value cannot overshoot -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) * ((n 0) - (u 0))) ≤ (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 13) _ _ _ (0:ℝ) (Graph.row wf s u 0 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .mul 0 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .add 5 8) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 6 ⟨.ge, 4, 13⟩ rfl) (h.get 7 ⟨.le, 4, 6⟩ rfl) rfl rfl rfl (by norm_num)

theorem core4 (u1 u2 x6 x10 x13 y0 y1 y2 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (u1 * u2))
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x13 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x6 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x10 - u1))
    (ey1 : y1 = (x10 * y0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h2 : (0:ℝ) ≤ u2 := by linear_combination g6 - ex13
  have h3 : (0:ℝ) ≤ 1 - u2 := by linear_combination g7 + ex6
  have h4 : y0 = -u1 + u1*u2 := by linear_combination ey0 + ex10
  have h5 : y1 = -u1^(2:ℕ)*u2 + u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey1 + (y0)*ex10 + (u1*u2)*h4
  have h6 : (0:ℝ) ≤ u1^(2:ℕ)*u2 - u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg (sq_nonneg (u1^(1:ℕ))) h2) h3)
  have h7 : y1 ≤ y2 := by linear_combination h6 + h5 - ey2
  exact h7

/-- output stays between zero and its candidate -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 1) * ((n 1) - (u 1))) ≤ (0:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 1 3 rfl rfl)]
  exact core4 (g.valR s u 3) (g.valR s u 4) (g.valR s u 6) (g.valR s u 10) (g.valR s u 13) _ _ (0:ℝ) (Graph.row wf s u 1 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 4) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 6 ⟨.ge, 4, 13⟩ rfl) (h.get 7 ⟨.le, 4, 6⟩ rfl) rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 5 9])
def gStep : StepCert := ⟨100, gPlan, [(0, 655361, 54), (1, 524289, 56)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(655361, 54), (524289, 56)], [], 1, [(655361, 54), (524289, 56)], []⟩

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
def stepSource : Source := ⟨2, 2, 1, [
    .state 0,
    .inp 0,
    .inp 1,
    .act 0,
    .bin .mul 1 3,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 3,
    .bin .mul 0 6,
    .bin .add 4 7,
    .bin .mul 2 3,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1,
    .lit 0x0000000000000000 (0) 1],
  [8, 9], [⟨.ge, 0, 10⟩, ⟨.le, 0, 11⟩, ⟨.ge, 1, 10⟩, ⟨.le, 1, 11⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 11⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 5⟩]⟩
def stepIds : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
