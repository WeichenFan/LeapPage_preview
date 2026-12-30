import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 3, [
    .bin .mul 0 3,
    .bin .mul 1 3,
    .bin .mul 0 4,
    .bin .add 7 8,
    .una .abs 1,
    .una .abs 4,
    .bin .add 2 10,
    .bin .add 5 11,
    .bin .mul 12 13,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1],
  [6, 9, 14], [⟨.ge, 0, 15⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 19⟩, ⟨.le, 2, 18⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 18⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 80, 31, [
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
    .ldF 77 7 0,
    .ldF 78 7 8,
    .ldF 79 7 16,
    .cvta 12 2,
    .madw 14 1 24 12,
    .ldF 19 14 0,
    .ldF 20 14 8,
    .ldF 21 14 16,
    .una .abs 22 20,
    .bin .add 24 21 22,
    .immF 28 13839561654909534208,
    .bit .ge 15 19 28,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 30 4616189618054758400,
    .bit .le 19 19 30,
    .and32 20 16 19,
    .immF 32 13835058055282163712,
    .bit .ge 23 20 32,
    .and32 24 20 23,
    .immF 38 4611686018427387904,
    .bit .le 27 20 38,
    .and32 28 24 27,
    .immF 36 0,
    .bit .ge 31 21 36,
    .and32 32 28 31,
    .bit .le 35 21 38,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0,
    .movF 74 79,
    .movF 75 78,
    .movF 76 77], .next⟩,
  ⟨some 3, true, [
    .and32 42 74 36,
    .bin .mul 77 76 19,
    .bin .mul 42 75 19,
    .bin .mul 45 76 20,
    .bin .add 78 42 45,
    .una .abs 51 75,
    .bin .add 53 74 51,
    .bin .mul 79 53 24,
    .immF 60 13839561654909534208,
    .bit .ge 45 76 60,
    .and32 46 42 45,
    .immF 62 4616189618054758400,
    .bit .le 49 76 62,
    .and32 50 46 49,
    .immF 64 13835058055282163712,
    .bit .ge 53 75 64,
    .and32 54 50 53,
    .immF 70 4611686018427387904,
    .bit .le 57 75 70,
    .and32 58 54 57,
    .immF 68 0,
    .bit .ge 61 74 68,
    .and32 62 58 61,
    .bit .le 65 74 70,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 74 79,
    .movF 75 78,
    .movF 76 77], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 24 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 77,
    .stF 21 8 78,
    .stF 21 16 79,
    .st32 25 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 11, 13, 15, 16, 17, 18, 19],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 11, 13, 0, 6, 0, 0, 0, 7, 0, 0, 8, 0, 0, 9, 0, 0, 10, 0, 11, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 6, 7, 8, 9, 10, 12, 14, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(76, (.val 0)), (19, (.val 3)), (75, (.val 1)), (20, (.val 4)), (74, (.val 2)), (24, (.val 13))], [(74, (.flg true 0)), (36, (.flg false 4032)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(77, (.val 0)), (78, (.val 1)), (79, (.val 2))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x6 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex6 : x6 = (s0 * u0))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x6 * y0))
    (ey2 : y2 = (s0 + u0))
    (ey3 : y3 = (y2 * y2))
    (ey4 : y4 = (s0 - u0))
    (ey5 : y5 = (y4 * y4))
    (ey6 : y6 = (y3 - y5))
    : y1 = y6 := by
  have h4 : y3 = 2*s0*u0 + s0^(2:ℕ) + u0^(2:ℕ) := by linear_combination ey3 + (y2)*ey2 + (s0 + u0)*ey2
  have h5 : y5 = -2*s0*u0 + s0^(2:ℕ) + u0^(2:ℕ) := by linear_combination ey5 + (y4)*ey4 + (s0 - u0)*ey4
  have h6 : y1 = 4*s0*u0 := by linear_combination ey1 + (y0)*ex6 + (s0*u0)*ey0
  have h7 : y6 = 4*s0*u0 := by linear_combination ey6 + h4 - h5
  have h8 : y1 = y6 := by linear_combination h6 - h7
  exact h8

/-- Point product by polarization -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) * (4:ℝ)) = ((((s 0) + (u 0)) * ((s 0) + (u 0))) - (((s 0) - (u 0)) * ((s 0) - (u 0))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (4:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 6 (.bin .mul 0 3) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 u0 u1 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex7 : x7 = (s1 * u0))
    (ex8 : x8 = (s0 * u1))
    (ex9 : x9 = (x7 + x8))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x9 * y0))
    (ey2 : y2 = (s0 + s1))
    (ey3 : y3 = (u0 + u1))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (s0 - s1))
    (ey6 : y6 = (u0 - u1))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = (y4 - y7))
    : y1 = y8 := by
  have h8 : x9 = s0*u1 + s1*u0 := by linear_combination ex9 + ex7 + ex8
  have h9 : y4 = s0*u0 + s0*u1 + s1*u0 + s1*u1 := by linear_combination ey4 + (y3)*ey2 + (s0 + s1)*ey3
  have h10 : y7 = s0*u0 - s0*u1 - s1*u0 + s1*u1 := by linear_combination ey7 + (y6)*ey5 + (s0 - s1)*ey6
  have h11 : y1 = 2*s0*u1 + 2*s1*u0 := by linear_combination ey1 + (y0)*h8 + (s0*u1 + s1*u0)*ey0
  have h12 : y8 = 2*s0*u1 + 2*s1*u0 := by linear_combination ey8 + h9 - h10
  have h13 : y1 = y8 := by linear_combination h11 - h12
  exact h13

/-- Signed response to opposite perturbations -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 1) * (2:ℝ)) = ((((s 0) + (s 1)) * ((u 0) + (u 1))) - (((s 0) - (s 1)) * ((u 0) - (u 1))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 8 (.bin .mul 0 4) rfl rfl) (Graph.row wf s u 3 9 (.bin .add 7 8) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s1 s2 u1 u2 x10 x11 x12 x13 x14 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex10 : x10 = |s1|)
    (ex11 : x11 = |u1|)
    (ex12 : x12 = (s2 + x10))
    (ex13 : x13 = (u2 + x11))
    (ex14 : x14 = (x12 * x13))
    (ey0 : y0 = (s2 * u2))
    (ey1 : y1 = (x14 - y0))
    (ey2 : y2 = |s1|)
    (ey3 : y3 = |u1|)
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (u2 * y2))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (s2 * y3))
    (ey8 : y8 = (y6 + y7))
    : y1 = y8 := by
  have h12 : x14 = s2*u2 + s2*x11 + u2*x10 + x10*x11 := by linear_combination ex14 + (x13)*ex12 + (s2 + x10)*ex13
  have h13 : y2 = x10 := ey2.trans ((congrArg abs (rfl : s1 = s1)).trans ex10.symm)
  have h14 : y3 = x11 := ey3.trans ((congrArg abs (rfl : u1 = u1)).trans ex11.symm)
  have h15 : y4 = x10*x11 := by linear_combination ey4 + (y3)*h13 + (x10)*h14
  have h16 : y5 = u2*x10 := by linear_combination ey5 + (u2)*h13
  have h17 : y6 = u2*x10 + x10*x11 := by linear_combination ey6 + h15 + h16
  have h18 : y7 = s2*x11 := by linear_combination ey7 + (s2)*h14
  have h19 : y1 = s2*x11 + u2*x10 + x10*x11 := by linear_combination ey1 + h12 - ey0
  have h20 : y8 = s2*x11 + u2*x10 + x10*x11 := by linear_combination ey8 + h17 + h18
  have h21 : y1 = y8 := by linear_combination h19 - h20
  exact h21

/-- Quadratic radius by symbol pairs -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 2) - ((s 2) * (u 2))) = (((|(s 1)| * |(u 1)|) + ((u 2) * |(s 1)|)) + ((s 2) * |(u 1)|))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 4 10 (.una .abs 1) rfl rfl) (Graph.row wf s u 5 11 (.una .abs 4) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 2 10) rfl rfl) (Graph.row wf s u 7 13 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 12 13) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 s1 u0 u1 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex6 : x6 = (s0 * u0))
    (ex7 : x7 = (s1 * u0))
    (ex8 : x8 = (s0 * u1))
    (ex9 : x9 = (x7 + x8))
    (ey0 : y0 = (s0 + s1))
    (ey1 : y1 = (u0 + u1))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (y2 - x6))
    (ey4 : y4 = (y3 - x9))
    (ey5 : y5 = (s1 * u1))
    : y4 = y5 := by
  have h8 : x9 = s0*u1 + s1*u0 := by linear_combination ex9 + ex7 + ex8
  have h9 : y2 = s0*u0 + s0*u1 + s1*u0 + s1*u1 := by linear_combination ey2 + (y1)*ey0 + (s0 + s1)*ey1
  have h10 : y3 = s0*u1 + s1*u0 + s1*u1 := by linear_combination ey3 + h9 - ex6
  have h11 : y4 = s1*u1 := by linear_combination ey4 + h10 - h8
  have h12 : y4 = y5 := by linear_combination h11 - ey5
  exact h12

/-- Residual at unit perturbation -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((((s 0) + (s 1)) * ((u 0) + (u 1))) - (n 0)) - (n 1)) = ((s 1) * (u 1))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) _ _ _ _ _ _ (Graph.row wf s u 0 6 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 1 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 8 (.bin .mul 0 4) rfl rfl) (Graph.row wf s u 3 9 (.bin .add 7 8) rfl rfl) rfl rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 u0 u1 u2 x6 x7 x8 x9 x10 x11 x12 x13 x14 x19 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex6 : x6 = (s0 * u0))
    (ex7 : x7 = (s1 * u0))
    (ex8 : x8 = (s0 * u1))
    (ex9 : x9 = (x7 + x8))
    (ex10 : x10 = |s1|)
    (ex11 : x11 = |u1|)
    (ex12 : x12 = (s2 + x10))
    (ex13 : x13 = (u2 + x11))
    (ex14 : x14 = (x12 * x13))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x19 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g10 : x19 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 + s1))
    (ey1 : y1 = (u0 + u1))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (y2 - x6))
    (ey4 : y4 = (y3 - x9))
    (ey5 : y5 = |y4|)
    : y5 ≤ x14 := by
  rcases lt_or_ge y4 0 with c0 | c0
  · rcases lt_or_ge u1 0 with c1 | c1
    · have h4 : (0:ℝ) ≤ s2 := by linear_combination g4 - ex19
      have h8 : (0:ℝ) < -u1 := by linear_combination c1
      have h11 : (0:ℝ) ≤ u2 := by linear_combination g10 - ex19
      have h13 : y2 = s0*u0 + s0*u1 + s1*u0 + s1*u1 := by linear_combination ey2 + (y1)*ey0 + (s0 + s1)*ey1
      have h14 : y3 = s0*u1 + s1*u0 + s1*u1 := by linear_combination ey3 + h13 - ex6
      have h15 : x9 = s0*u1 + s1*u0 := by linear_combination ex9 + ex7 + ex8
      have h16 : y4 = s1*u1 := by linear_combination ey4 + h14 - h15
      have h18 : y5 = -s1*u1 := by linear_combination (abs_no ey5 c0.le) - h16
      have h19 : (0:ℝ) ≤ -s1 + x10 := by linear_combination ((le_abs_self _).trans_eq ex10.symm)
      have h21 : x13 = -u1 + u2 := by linear_combination ex13 + (abs_no ex11 c1.le)
      have h22 : x14 = -s2*u1 + s2*u2 - u1*x10 + u2*x10 := by linear_combination ex14 + (x13)*ex12 + (s2 + x10)*h21
      have h23 : (0:ℝ) ≤ x10 := (abs_nonneg _).trans_eq ex10.symm
      have h24 : (0:ℝ) ≤ s1*u1 - s2*u1 + s2*u2 - u1*x10 + u2*x10 := by linear_combination (mul_nonneg h4 h11) + (mul_nonneg h4 h8.le) + (mul_nonneg h11 h23) + (mul_nonneg h8.le h19)
      have h25 : y5 ≤ x14 := by linear_combination h24 + h18 - h22
      exact h25
    · have h4 : (0:ℝ) ≤ s2 := by linear_combination g4 - ex19
      have h8 : (0:ℝ) ≤ u1 := by linear_combination c1
      have h11 : (0:ℝ) ≤ u2 := by linear_combination g10 - ex19
      have h13 : y2 = s0*u0 + s0*u1 + s1*u0 + s1*u1 := by linear_combination ey2 + (y1)*ey0 + (s0 + s1)*ey1
      have h14 : y3 = s0*u1 + s1*u0 + s1*u1 := by linear_combination ey3 + h13 - ex6
      have h15 : x9 = s0*u1 + s1*u0 := by linear_combination ex9 + ex7 + ex8
      have h16 : y4 = s1*u1 := by linear_combination ey4 + h14 - h15
      have h18 : y5 = -s1*u1 := by linear_combination (abs_no ey5 c0.le) - h16
      have h20 : (0:ℝ) ≤ s1 + x10 := by linear_combination ((neg_le_abs _).trans_eq ex10.symm)
      have h21 : x13 = u1 + u2 := by linear_combination ex13 + (abs_yes ex11 c1)
      have h22 : x14 = s2*u1 + s2*u2 + u1*x10 + u2*x10 := by linear_combination ex14 + (x13)*ex12 + (s2 + x10)*h21
      have h23 : (0:ℝ) ≤ x10 := (abs_nonneg _).trans_eq ex10.symm
      have h24 : (0:ℝ) ≤ s1*u1 + s2*u1 + s2*u2 + u1*x10 + u2*x10 := by linear_combination (mul_nonneg h4 h11) + (mul_nonneg h4 h8) + (mul_nonneg h11 h23) + (mul_nonneg h8 h20)
      have h25 : y5 ≤ x14 := by linear_combination h24 + h18 - h22
      exact h25
  · rcases lt_or_ge u1 0 with c1 | c1
    · have h4 : (0:ℝ) ≤ s2 := by linear_combination g4 - ex19
      have h8 : (0:ℝ) < -u1 := by linear_combination c1
      have h11 : (0:ℝ) ≤ u2 := by linear_combination g10 - ex19
      have h13 : y2 = s0*u0 + s0*u1 + s1*u0 + s1*u1 := by linear_combination ey2 + (y1)*ey0 + (s0 + s1)*ey1
      have h14 : y3 = s0*u1 + s1*u0 + s1*u1 := by linear_combination ey3 + h13 - ex6
      have h15 : x9 = s0*u1 + s1*u0 := by linear_combination ex9 + ex7 + ex8
      have h16 : y4 = s1*u1 := by linear_combination ey4 + h14 - h15
      have h18 : y5 = s1*u1 := by linear_combination (abs_yes ey5 c0) + h16
      have h20 : (0:ℝ) ≤ s1 + x10 := by linear_combination ((neg_le_abs _).trans_eq ex10.symm)
      have h21 : x13 = -u1 + u2 := by linear_combination ex13 + (abs_no ex11 c1.le)
      have h22 : x14 = -s2*u1 + s2*u2 - u1*x10 + u2*x10 := by linear_combination ex14 + (x13)*ex12 + (s2 + x10)*h21
      have h23 : (0:ℝ) ≤ x10 := (abs_nonneg _).trans_eq ex10.symm
      have h24 : (0:ℝ) ≤ -s1*u1 - s2*u1 + s2*u2 - u1*x10 + u2*x10 := by linear_combination (mul_nonneg h4 h11) + (mul_nonneg h4 h8.le) + (mul_nonneg h11 h23) + (mul_nonneg h8.le h20)
      have h25 : y5 ≤ x14 := by linear_combination h24 + h18 - h22
      exact h25
    · have h4 : (0:ℝ) ≤ s2 := by linear_combination g4 - ex19
      have h8 : (0:ℝ) ≤ u1 := by linear_combination c1
      have h11 : (0:ℝ) ≤ u2 := by linear_combination g10 - ex19
      have h13 : y2 = s0*u0 + s0*u1 + s1*u0 + s1*u1 := by linear_combination ey2 + (y1)*ey0 + (s0 + s1)*ey1
      have h14 : y3 = s0*u1 + s1*u0 + s1*u1 := by linear_combination ey3 + h13 - ex6
      have h15 : x9 = s0*u1 + s1*u0 := by linear_combination ex9 + ex7 + ex8
      have h16 : y4 = s1*u1 := by linear_combination ey4 + h14 - h15
      have h18 : y5 = s1*u1 := by linear_combination (abs_yes ey5 c0) + h16
      have h19 : (0:ℝ) ≤ -s1 + x10 := by linear_combination ((le_abs_self _).trans_eq ex10.symm)
      have h21 : x13 = u1 + u2 := by linear_combination ex13 + (abs_yes ex11 c1)
      have h22 : x14 = s2*u1 + s2*u2 + u1*x10 + u2*x10 := by linear_combination ex14 + (x13)*ex12 + (s2 + x10)*h21
      have h23 : (0:ℝ) ≤ x10 := (abs_nonneg _).trans_eq ex10.symm
      have h24 : (0:ℝ) ≤ -s1*u1 + s2*u1 + s2*u2 + u1*x10 + u2*x10 := by linear_combination (mul_nonneg h4 h11) + (mul_nonneg h4 h8) + (mul_nonneg h11 h23) + (mul_nonneg h8 h19)
      have h25 : y5 ≤ x14 := by linear_combination h24 + h18 - h22
      exact h25

/-- Unit perturbation error bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := |(((((s 0) + (s 1)) * ((u 0) + (u 1))) - (n 0)) - (n 1))| ≤ (n 2)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 19) _ _ _ _ _ _ (Graph.row wf s u 0 6 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 1 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 8 (.bin .mul 0 4) rfl rfl) (Graph.row wf s u 3 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 4 10 (.una .abs 1) rfl rfl) (Graph.row wf s u 5 11 (.una .abs 4) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 2 10) rfl rfl) (Graph.row wf s u 7 13 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 13 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 19⟩ rfl) (h.get 10 ⟨.ge, 5, 19⟩ rfl) rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 6 14])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 68), (1, 524289, 67), (2, 786433, 67)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 68), (524289, 67), (786433, 67)], [], 1, [(524289, 68), (524289, 67), (786433, 67)], []⟩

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
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .inp 2,
    .una .abs 1,
    .una .abs 4,
    .bin .mul 0 3,
    .bin .mul 1 3,
    .bin .mul 0 4,
    .bin .add 9 10,
    .bin .add 2 6,
    .bin .add 5 7,
    .bin .mul 12 13,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1],
  [8, 11, 14], [⟨.ge, 0, 15⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 19⟩, ⟨.le, 2, 18⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 18⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 10, 11, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
