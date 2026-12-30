import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 3, [
    .bin .add 0 3,
    .bin .add 1 4,
    .bin .add 2 5,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [6, 7, 8], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 12⟩, ⟨.ge, 5, 11⟩, ⟨.le, 5, 12⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 64, 31, [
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
    .ldF 61 7 0,
    .ldF 62 7 8,
    .ldF 63 7 16,
    .cvta 12 2,
    .madw 14 1 24 12,
    .ldF 19 14 0,
    .ldF 20 14 8,
    .ldF 21 14 16,
    .immF 31 13830554455654793216,
    .bit .ge 15 19 31,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 33 4607182418800017408,
    .bit .le 19 19 33,
    .and32 20 16 19,
    .bit .ge 23 20 31,
    .and32 24 20 23,
    .bit .le 27 20 33,
    .and32 28 24 27,
    .bit .ge 31 21 31,
    .and32 32 28 31,
    .bit .le 35 21 33,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0,
    .movF 58 63,
    .movF 59 62,
    .movF 60 61], .next⟩,
  ⟨some 3, true, [
    .and32 42 74 36,
    .bin .add 61 60 19,
    .bin .add 62 59 20,
    .bin .add 63 58 21,
    .immF 52 13848568854164275200,
    .bit .ge 45 60 52,
    .and32 46 42 45,
    .immF 54 4625196817309499392,
    .bit .le 49 60 54,
    .and32 50 46 49,
    .bit .ge 53 59 52,
    .and32 54 50 53,
    .bit .le 57 59 54,
    .and32 58 54 57,
    .bit .ge 61 58 52,
    .and32 62 58 61,
    .bit .le 65 58 54,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 58 63,
    .movF 59 62,
    .movF 60 61], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 24 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 61,
    .stF 21 8 62,
    .stF 21 16 63,
    .st32 25 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 9, 10, 11, 12],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 0, 6, 0, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 6, 7, 8, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(60, (.val 0)), (19, (.val 3)), (59, (.val 1)), (20, (.val 4)), (58, (.val 2)), (21, (.val 5))], [(74, (.flg true 0)), (36, (.flg false 4032)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(61, (.val 0)), (62, (.val 1)), (63, (.val 2))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x6 y0 : ℝ)
    (ex6 : x6 = (s0 + u0))
    (ey0 : y0 = (x6 - s0))
    : y0 = u0 := by
  have h4 : y0 = u0 := by linear_combination ey0 + ex6
  exact h4

/-- x displacement -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = (u 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) _ (Graph.row wf s u 0 6 (.bin .add 0 3) rfl rfl) rfl

theorem core1 (s1 u1 x7 y0 : ℝ)
    (ex7 : x7 = (s1 + u1))
    (ey0 : y0 = (x7 - s1))
    : y0 = u1 := by
  have h4 : y0 = u1 := by linear_combination ey0 + ex7
  exact h4

/-- y displacement -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 1) - (s 1)) = (u 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 4) (g.valR s u 7) _ (Graph.row wf s u 1 7 (.bin .add 1 4) rfl rfl) rfl

theorem core2 (s2 u2 x8 y0 : ℝ)
    (ex8 : x8 = (s2 + u2))
    (ey0 : y0 = (x8 - s2))
    : y0 = u2 := by
  have h4 : y0 = u2 := by linear_combination ey0 + ex8
  exact h4

/-- z displacement -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 2) - (s 2)) = (u 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 5 rfl rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 5) (g.valR s u 8) _ (Graph.row wf s u 2 8 (.bin .add 2 5) rfl rfl) rfl

theorem core3 (s0 s1 s2 u0 u1 u2 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 : ℝ)
    (ex6 : x6 = (s0 + u0))
    (ex7 : x7 = (s1 + u1))
    (ex8 : x8 = (s2 + u2))
    (ey0 : y0 = (x6 * x6))
    (ey1 : y1 = (x7 * x7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x8 * x8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s0 * s0))
    (ey6 : y6 = (s1 * s1))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s2 * s2))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y4 - y9))
    (ey11 : y11 = (s0 * u0))
    (ey12 : y12 = (s1 * u1))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s2 * u2))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey17 : y17 = (y15 * y16))
    (ey18 : y18 = (u0 * u0))
    (ey19 : y19 = (u1 * u1))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u2 * u2))
    (ey22 : y22 = (y20 + y21))
    (ey23 : y23 = (y17 + y22))
    : y10 = y23 := by
  have h12 : y0 = 2*s0*u0 + s0^(2:ℕ) + u0^(2:ℕ) := by linear_combination ey0 + (x6)*ex6 + (s0 + u0)*ex6
  have h13 : y1 = 2*s1*u1 + s1^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey1 + (x7)*ex7 + (s1 + u1)*ex7
  have h14 : y2 = 2*s0*u0 + s0^(2:ℕ) + 2*s1*u1 + s1^(2:ℕ) + u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey2 + h12 + h13
  have h15 : y3 = 2*s2*u2 + s2^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey3 + (x8)*ex8 + (s2 + u2)*ex8
  have h16 : y4 = 2*s0*u0 + s0^(2:ℕ) + 2*s1*u1 + s1^(2:ℕ) + 2*s2*u2 + s2^(2:ℕ) + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey4 + h14 + h15
  have h17 : y7 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h18 : y9 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey9 + h17 + ey8
  have h19 : y13 = s0*u0 + s1*u1 := by linear_combination ey13 + ey11 + ey12
  have h20 : y15 = s0*u0 + s1*u1 + s2*u2 := by linear_combination ey15 + h19 + ey14
  have h21 : y17 = 2*s0*u0 + 2*s1*u1 + 2*s2*u2 := by linear_combination ey17 + (y16)*h20 + (s0*u0 + s1*u1 + s2*u2)*ey16
  have h22 : y20 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey20 + ey18 + ey19
  have h23 : y22 = u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey22 + h22 + ey21
  have h24 : y10 = 2*s0*u0 + 2*s1*u1 + 2*s2*u2 + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey10 + h16 - h18
  have h25 : y23 = 2*s0*u0 + 2*s1*u1 + 2*s2*u2 + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey23 + h21 + h23
  have h26 : y10 = y23 := by linear_combination h24 - h25
  exact h26

/-- change in squared distance from the origin -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((((n 0) * (n 0)) + ((n 1) * (n 1))) + ((n 2) * (n 2))) - ((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2)))) = ((((((s 0) * (u 0)) + ((s 1) * (u 1))) + ((s 2) * (u 2))) * (2:ℝ)) + ((((u 0) * (u 0)) + ((u 1) * (u 1))) + ((u 2) * (u 2))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 0 6 (.bin .add 0 3) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 1 4) rfl rfl) (Graph.row wf s u 2 8 (.bin .add 2 5) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 u0 u1 u2 x6 x7 x8 x11 x12 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex6 : x6 = (s0 + u0))
    (ex7 : x7 = (s1 + u1))
    (ex8 : x8 = (s2 + u2))
    (ex11 : x11 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x11 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g7 : u0 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g8 : x11 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g9 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g10 : x11 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g11 : u2 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x6 - s0))
    (ey1 : y1 = (x7 - s1))
    (ey2 : y2 = (x8 - s2))
    (ey3 : y3 = (y0 * y0))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y2 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 ≤ y8 := by
  have h6 : (0:ℝ) ≤ 1 + u0 := by linear_combination g6 - ex11
  have h7 : (0:ℝ) ≤ 1 - u0 := by linear_combination g7 + ex12
  have h8 : (0:ℝ) ≤ 1 + u1 := by linear_combination g8 - ex11
  have h9 : (0:ℝ) ≤ 1 - u1 := by linear_combination g9 + ex12
  have h10 : (0:ℝ) ≤ 1 + u2 := by linear_combination g10 - ex11
  have h11 : (0:ℝ) ≤ 1 - u2 := by linear_combination g11 + ex12
  have h12 : y0 = u0 := by linear_combination ey0 + ex6
  have h13 : y3 = u0^(2:ℕ) := by linear_combination ey3 + (y0)*h12 + (u0)*h12
  have h14 : y1 = u1 := by linear_combination ey1 + ex7
  have h15 : y4 = u1^(2:ℕ) := by linear_combination ey4 + (y1)*h14 + (u1)*h14
  have h16 : y5 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey5 + h13 + h15
  have h17 : y2 = u2 := by linear_combination ey2 + ex8
  have h18 : y6 = u2^(2:ℕ) := by linear_combination ey6 + (y2)*h17 + (u2)*h17
  have h19 : y7 = u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey7 + h16 + h18
  have h20 : (0:ℝ) ≤ 3 - u0^(2:ℕ) - u1^(2:ℕ) - u2^(2:ℕ) := by linear_combination (mul_nonneg h6 h7) + (mul_nonneg h8 h9) + (mul_nonneg h10 h11)
  have h21 : y7 ≤ y8 := by linear_combination h20 + h19 - ey8
  exact h21

/-- squared displacement bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((((n 0) - (s 0)) * ((n 0) - (s 0))) + (((n 1) - (s 1)) * ((n 1) - (s 1)))) + (((n 2) - (s 2)) * ((n 2) - (s 2)))) ≤ (3:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) _ _ _ _ _ _ _ _ (3:ℝ) (Graph.row wf s u 0 6 (.bin .add 0 3) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 1 4) rfl rfl) (Graph.row wf s u 2 8 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 5 11 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 6 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 11⟩ rfl) (h.get 7 ⟨.le, 3, 12⟩ rfl) (h.get 8 ⟨.ge, 4, 11⟩ rfl) (h.get 9 ⟨.le, 4, 12⟩ rfl) (h.get 10 ⟨.ge, 5, 11⟩ rfl) (h.get 11 ⟨.le, 5, 12⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 6 7])
def gStep : StepCert := ⟨100, gPlan, [(0, 557057, 68), (1, 557057, 68), (2, 557057, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(557057, 68), (557057, 68), (557057, 68)], [], 1, [(557057, 68), (557057, 68), (557057, 68)], []⟩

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
def stepSource : Source := ⟨3, 3, 0, [
    .state 0,
    .inp 0,
    .bin .add 0 1,
    .state 1,
    .inp 1,
    .bin .add 3 4,
    .state 2,
    .inp 2,
    .bin .add 6 7,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [2, 5, 8], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 3, 9⟩, ⟨.le, 3, 10⟩, ⟨.ge, 6, 9⟩, ⟨.le, 6, 10⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 12⟩, ⟨.ge, 7, 11⟩, ⟨.le, 7, 12⟩]⟩
def stepIds : List Nat := [0, 3, 6, 1, 4, 7, 2, 5, 8, 9, 10, 11, 12]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
