import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 2, [
    .lit 0x4010c152382d7365 (4716158501352293) 1125899906842624,
    .bin .mul 1 3,
    .bin .mul 2 4,
    .bin .mul 2 5,
    .bin .mul 2 6,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3eb0000000000000 (1) 1048576],
  [7], [⟨.ge, 1, 8⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 8⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 43, 29, 26, [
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
    .ldF 28 7 0,
    .cvta 10 2,
    .madw 12 1 16 10,
    .ldF 5 12 0,
    .ldF 6 12 8,
    .immF 9 4616402176928740197,
    .bin .mul 7 5 9,
    .bin .mul 10 6 7,
    .bin .mul 13 6 10,
    .bin .mul 16 6 13,
    .immF 26 4607182418800017408,
    .bit .ge 15 5 26,
    .imm32 42 1,
    .and32 16 42 15,
    .immF 22 4674736413210574848,
    .bit .le 19 5 22,
    .and32 20 16 19,
    .immF 24 4517110426252607488,
    .bit .ge 23 6 24,
    .and32 24 20 23,
    .bit .le 27 6 26,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 42 1,
    .imm32 40 0], .next⟩,
  ⟨some 3, true, [
    .and32 42 42 28,
    .add32 40 40 1,
    .setpR .lt 3 40 8,
    .movF 28 16], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 3,
    .madw 18 1 8 16,
    .cvta 20 4,
    .madw 22 1 4 20,
    .stF 18 0 28,
    .st32 22 0 42], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 4, 5, 6, 7, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(16, (.val 7))], [(42, (.flg true 0)), (28, (.flg false 15)), (40, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(28, (.val 0))], [(1, .env), (42, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex3 : x3 = ((4716158501352293:ℤ):ℝ)/((1125899906842624:ℕ):ℝ))
    (ex4 : x4 = (u0 * x3))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u1 * x6))
    (ey0 : y0 = (u0 * u1))
    (ey1 : y1 = (u1 * u1))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((884279719003555:ℤ):ℝ)/((70368744177664:ℕ):ℝ))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (x7 * y5))
    (ey7 : y7 = (y4 - y6))
    (ey8 : y8 = ((1:ℤ):ℝ)/((1125899906842624:ℕ):ℝ))
    (ey9 : y9 = (y2 * y8))
    : y7 = y9 := by
  have h4 : x4 = 4716158501352293/1125899906842624*u0 := by linear_combination ex4 + (u0)*ex3
  have h5 : x5 = 4716158501352293/1125899906842624*u0*u1 := by linear_combination ex5 + (u1)*h4
  have h6 : x6 = 4716158501352293/1125899906842624*u0*u1^(2:ℕ) := by linear_combination ex6 + (u1)*h5
  have h7 : x7 = 4716158501352293/1125899906842624*u0*u1^(3:ℕ) := by linear_combination ex7 + (u1)*h6
  have h8 : y2 = u0*u1^(3:ℕ) := by linear_combination ey2 + (y1)*ey0 + (u0*u1)*ey1
  have h9 : y4 = 884279719003555/70368744177664*u0*u1^(3:ℕ) := by linear_combination ey4 + (y3)*h8 + (u0*u1^(3:ℕ))*ey3
  have h10 : y6 = 14148475504056879/1125899906842624*u0*u1^(3:ℕ) := by linear_combination ey6 + (y5)*h7 + (4716158501352293/1125899906842624*u0*u1^(3:ℕ))*ey5
  have h11 : y7 = 1/1125899906842624*u0*u1^(3:ℕ) := by linear_combination ey7 + h9 - h10
  have h12 : y9 = 1/1125899906842624*u0*u1^(3:ℕ) := by linear_combination ey9 + (y8)*h8 + (u0*u1^(3:ℕ))*ey8
  have h13 : y7 = y9 := by linear_combination h11 - h12
  exact h13

/-- coefficient rounding residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((((u 0) * (u 1)) * ((u 1) * (u 1))) * (884279719003555/70368744177664:ℝ)) - ((n 0) * (3:ℝ))) = ((((u 0) * (u 1)) * ((u 1) * (u 1))) * (1/1125899906842624:ℝ))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) _ _ _ (884279719003555/70368744177664:ℝ) _ (3:ℝ) _ _ (1/1125899906842624:ℝ) _ (Graph.row wf s u 0 3 (.lit 0x4010c152382d7365 (4716158501352293) 1125899906842624) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .mul 2 6) rfl rfl) rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl (by norm_num) rfl

theorem core1 (u0 u1 x3 x4 x5 x6 x7 x8 x10 y0 : ℝ)
    (ex3 : x3 = ((4716158501352293:ℤ):ℝ)/((1125899906842624:ℕ):ℝ))
    (ex4 : x4 = (u0 * x3))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u1 * x6))
    (ex8 : x8 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1048576:ℕ):ℝ))
    (g0 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x7 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex8
  have h2 : (0:ℝ) ≤ -1/1048576 + u1 := by linear_combination g2 - ex10
  have h4 : x4 = 4716158501352293/1125899906842624*u0 := by linear_combination ex4 + (u0)*ex3
  have h5 : x5 = 4716158501352293/1125899906842624*u0*u1 := by linear_combination ex5 + (u1)*h4
  have h6 : x6 = 4716158501352293/1125899906842624*u0*u1^(2:ℕ) := by linear_combination ex6 + (u1)*h5
  have h7 : x7 = 4716158501352293/1125899906842624*u0*u1^(3:ℕ) := by linear_combination ex7 + (u1)*h6
  have h8 : (0:ℝ) < u0 := by linear_combination h0
  have h9 : (0:ℝ) < u1 := by linear_combination h2
  have h10 : (0:ℝ) < 4716158501352293/1125899906842624*u0*u1^(3:ℕ) := by linear_combination 4716158501352293/1125899906842624*(mul_pos h8 (pow_pos h9 3))
  have h11 : y0 < x7 := by linear_combination h10 + ey0 - h7
  exact h11

/-- positive bead mass -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (0:ℝ) (Graph.row wf s u 0 3 (.lit 0x4010c152382d7365 (4716158501352293) 1125899906842624) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .mul 2 6) rfl rfl) (Graph.row wf s u 5 8 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x3eb0000000000000 (1) 1048576) rfl rfl) (h.get 0 ⟨.ge, 1, 8⟩ rfl) (h.get 2 ⟨.ge, 2, 10⟩ rfl) (by norm_num)

theorem core2 (u0 u1 x3 x4 x5 x6 x7 x10 U0 U1 X3 X4 X5 X6 X7 : ℝ)
    (ex3 : x3 = ((4716158501352293:ℤ):ℝ)/((1125899906842624:ℕ):ℝ))
    (ex4 : x4 = (u0 * x3))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u1 * x6))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1048576:ℕ):ℝ))
    (g2 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (eU1 : U1 = u1)
    (eX3 : X3 = ((4716158501352293:ℤ):ℝ)/((1125899906842624:ℕ):ℝ))
    (eX4 : X4 = (U0 * X3))
    (eX5 : X5 = (U1 * X4))
    (eX6 : X6 = (U1 * X5))
    (eX7 : X7 = (U1 * X6))
    (hl : u0 ≤ U0)
    : x7 ≤ X7 := by
  have h2 : (0:ℝ) ≤ -1/1048576 + u1 := by linear_combination g2 - ex10
  have h6 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h7 : x4 = 4716158501352293/1125899906842624*u0 := by linear_combination ex4 + (u0)*ex3
  have h8 : x5 = 4716158501352293/1125899906842624*u0*u1 := by linear_combination ex5 + (u1)*h7
  have h9 : x6 = 4716158501352293/1125899906842624*u0*u1^(2:ℕ) := by linear_combination ex6 + (u1)*h8
  have h10 : x7 = 4716158501352293/1125899906842624*u0*u1^(3:ℕ) := by linear_combination ex7 + (u1)*h9
  have h11 : X4 = 4716158501352293/1125899906842624*U0 := by linear_combination eX4 + (U0)*eX3
  have h12 : X5 = 4716158501352293/1125899906842624*U0*u1 := by linear_combination eX5 + (X4)*eU1 + (u1)*h11
  have h13 : X6 = 4716158501352293/1125899906842624*U0*u1^(2:ℕ) := by linear_combination eX6 + (X5)*eU1 + (u1)*h12
  have h14 : X7 = 4716158501352293/1125899906842624*U0*u1^(3:ℕ) := by linear_combination eX7 + (X6)*eU1 + (u1)*h13
  have h16 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) ≤ 4716158501352293/1125899906842624*U0 - 4716158501352293/1125899906842624*u0 := by linear_combination 4716158501352293/1125899906842624*h6
  have h19 : (0:ℝ) ≤ 4716158501352293/1125899906842624*U0*u1^(3:ℕ) - 4716158501352293/1125899906842624*u0*u1^(3:ℕ) := by linear_combination (mul_nonneg (pow_pos h16 3).le h18)
  have h20 : x7 ≤ X7 := by linear_combination h19 + h10 - h14
  exact h20

/-- mass increases with constituent density -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 10) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (Graph.row wf s u 0 3 (.lit 0x4010c152382d7365 (4716158501352293) 1125899906842624) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .mul 2 6) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x3eb0000000000000 (1) 1048576) rfl rfl) (h.get 2 ⟨.ge, 2, 10⟩ rfl) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) (Graph.row wf s' u' 0 3 (.lit 0x4010c152382d7365 (4716158501352293) 1125899906842624) rfl rfl) (Graph.row wf s' u' 1 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s' u' 2 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s' u' 3 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s' u' 4 7 (.bin .mul 2 6) rfl rfl) ((Graph.input wf s u 0 1 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 1 rfl rfl).symm))

theorem core3 (u0 u1 x3 x4 x5 x6 x7 x8 x10 U0 U1 X3 X4 X5 X6 X7 X10 : ℝ)
    (ex3 : x3 = ((4716158501352293:ℤ):ℝ)/((1125899906842624:ℕ):ℝ))
    (ex4 : x4 = (u0 * x3))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u1 * x6))
    (ex8 : x8 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1048576:ℕ):ℝ))
    (g0 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eX3 : X3 = ((4716158501352293:ℤ):ℝ)/((1125899906842624:ℕ):ℝ))
    (eX4 : X4 = (U0 * X3))
    (eX5 : X5 = (U1 * X4))
    (eX6 : X6 = (U1 * X5))
    (eX7 : X7 = (U1 * X6))
    (eX10 : X10 = ((1:ℤ):ℝ)/((1048576:ℕ):ℝ))
    (G2 : X10 ≤ U1 + ((0:ℕ):ℝ)/2^0)
    (hl : u1 ≤ U1)
    : x7 ≤ X7 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex8
  have h2 : (0:ℝ) ≤ -1/1048576 + u1 := by linear_combination g2 - ex10
  have h4 : (0:ℝ) ≤ -1/1048576 + U1 := by linear_combination G2 - eX10
  have h6 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
  have h7 : x4 = 4716158501352293/1125899906842624*u0 := by linear_combination ex4 + (u0)*ex3
  have h8 : x5 = 4716158501352293/1125899906842624*u0*u1 := by linear_combination ex5 + (u1)*h7
  have h9 : x6 = 4716158501352293/1125899906842624*u0*u1^(2:ℕ) := by linear_combination ex6 + (u1)*h8
  have h10 : x7 = 4716158501352293/1125899906842624*u0*u1^(3:ℕ) := by linear_combination ex7 + (u1)*h9
  have h11 : X4 = 4716158501352293/1125899906842624*u0 := by linear_combination eX4 + (X3)*eU0 + (u0)*eX3
  have h12 : X5 = 4716158501352293/1125899906842624*U1*u0 := by linear_combination eX5 + (U1)*h11
  have h13 : X6 = 4716158501352293/1125899906842624*U1^(2:ℕ)*u0 := by linear_combination eX6 + (U1)*h12
  have h14 : X7 = 4716158501352293/1125899906842624*U1^(3:ℕ)*u0 := by linear_combination eX7 + (U1)*h13
  have h15 : (0:ℝ) < U1 := by linear_combination h4
  have h16 : (0:ℝ) < u0 := by linear_combination h0
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) ≤ 4716158501352293/1125899906842624*U1*u1 + 4716158501352293/1125899906842624*U1^(2:ℕ) + 4716158501352293/1125899906842624*u1^(2:ℕ) := by linear_combination 4716158501352293/1125899906842624*(pow_pos h15 2) + 4716158501352293/1125899906842624*(mul_pos h15 h17) + 4716158501352293/1125899906842624*(pow_pos h17 2)
  have h19 : (0:ℝ) ≤ 4716158501352293/1125899906842624*U1^(3:ℕ) - 4716158501352293/1125899906842624*u1^(3:ℕ) := by linear_combination (mul_nonneg h6 h18)
  have h20 : (0:ℝ) ≤ 4716158501352293/1125899906842624*U1^(3:ℕ)*u0 - 4716158501352293/1125899906842624*u0*u1^(3:ℕ) := by linear_combination (mul_nonneg h16.le h19)
  have h21 : x7 ≤ X7 := by linear_combination h20 + h10 - h14
  exact h21

/-- mass increases with radius -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 10) (Graph.row wf s u 0 3 (.lit 0x4010c152382d7365 (4716158501352293) 1125899906842624) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .mul 2 6) rfl rfl) (Graph.row wf s u 5 8 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x3eb0000000000000 (1) 1048576) rfl rfl) (h.get 0 ⟨.ge, 1, 8⟩ rfl) (h.get 2 ⟨.ge, 2, 10⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) (Graph.row wf s' u' 0 3 (.lit 0x4010c152382d7365 (4716158501352293) 1125899906842624) rfl rfl) (Graph.row wf s' u' 1 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s' u' 2 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s' u' 3 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s' u' 4 7 (.bin .mul 2 6) rfl rfl) (Graph.row wf s' u' 7 10 (.lit 0x3eb0000000000000 (1) 1048576) rfl rfl) (h'.get 2 ⟨.ge, 2, 10⟩ rfl) ((Graph.input wf s u 1 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 2 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 3 8])
def gStep : StepCert := ⟨100, gPlan, [(0, 274517, 52)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0)], [(274517, 52)], [], 1, [(274517, 52)], []⟩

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
def stepSource : Source := ⟨1, 2, 0, [
    .inp 0,
    .inp 1,
    .lit 0x4010c152382d7365 (4716158501352293) 1125899906842624,
    .bin .mul 0 2,
    .bin .mul 1 3,
    .bin .mul 1 4,
    .bin .mul 1 5,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3eb0000000000000 (1) 1048576],
  [6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 7⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
