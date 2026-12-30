import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 4, [
    .bin .mul 0 3,
    .bin .add 1 5,
    .bin .sub 6 2,
    .una .rcp 4,
    .bin .mul 7 8,
    .bin .sub 0 9,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 10 11,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 4 3,
    .lit 0x3fe0000000000000 (1) 2],
  [12], [⟨.ge, 0, 11⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 14⟩, ⟨.le, 1, 15⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 15⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 16⟩, ⟨.le, 4, 15⟩, ⟨.ge, 17, 18⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 71, 62, 28, [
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
    .ldF 61 7 0,
    .cvta 10 2,
    .madw 12 1 32 10,
    .ldF 10 12 0,
    .ldF 11 12 8,
    .ldF 12 12 16,
    .ldF 13 12 24,
    .una .rcp 14 13,
    .bin .sub 16 13 12,
    .immF 20 13835058055282163712,
    .bit .ge 15 10 20,
    .imm32 70 1,
    .and32 16 70 15,
    .immF 34 4611686018427387904,
    .bit .le 19 10 34,
    .and32 20 16 19,
    .immF 28 0,
    .bit .ge 23 11 28,
    .and32 24 20 23,
    .bit .le 27 11 34,
    .and32 28 24 27,
    .bit .ge 31 12 28,
    .and32 32 28 31,
    .immF 32 4607182418800017408,
    .bit .le 35 12 32,
    .and32 36 32 35,
    .bit .ge 39 13 32,
    .and32 40 36 39,
    .bit .le 43 13 34,
    .and32 44 40 43,
    .immF 36 4602678819172646912,
    .bit .ge 47 16 36,
    .and32 48 44 47,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 70 1,
    .imm32 68 0,
    .movF 60 61], .next⟩,
  ⟨some 3, true, [
    .and32 54 70 48,
    .bin .mul 37 60 12,
    .bin .add 40 10 37,
    .bin .sub 43 40 11,
    .bin .mul 46 43 14,
    .bin .sub 49 60 46,
    .immF 56 0,
    .bin .max 61 49 56,
    .bit .ge 57 60 56,
    .and32 58 54 57,
    .immF 58 4616189618054758400,
    .bit .le 61 60 58,
    .and32 70 58 61,
    .add32 68 68 1,
    .setpR .lt 3 68 8,
    .movF 60 61], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 8 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 61,
    .st32 24 0 70], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 8, 11, 13, 14, 15, 16, 17, 18],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 8, 17, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 5, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 0, 10, 0, 0],
  [0, 0, 0],
  [0, 5, 6, 7, 9, 10, 0, 12, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(60, (.val 0)), (12, (.val 3)), (10, (.val 1)), (11, (.val 2)), (14, (.val 8))], [(70, (.flg true 0)), (48, (.flg false 2044)), (68, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(61, (.val 0))], [(1, .env), (70, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 71)]

theorem core0 (x10 x11 x12 y0 : ℝ)
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = (max x10 x11))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x12 := by
  have h15 : (0:ℝ) ≤ x12 := by linear_combination ((le_max_right _ _).trans_eq ex12.symm) - ex11
  have h16 : y0 ≤ x12 := by linear_combination h15 + ey0
  exact h16

/-- normal impulse is nonnegative -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (0:ℝ) (Graph.row wf s u 6 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 12 (.bin .max 10 11) rfl rfl) (by norm_num)

theorem core1 (s0 u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x16 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex5 : x5 = (s0 * u2))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (x6 - u1))
    (ex8 : x8 = u3⁻¹)
    (ex9 : x9 = (x7 * x8))
    (ex10 : x10 = (s0 - x9))
    (ex12 : x12 = (max x10 x11))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x16 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u3 - u2))
    (ey2 : y2 = (u0 - u1))
    (ey3 : y3 = (x12 - s0))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x12 * u2))
    (ey7 : y7 = (y5 + y6))
    : y0 ≤ y7 := by
  have h8 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex16
  have h10 : x6 = s0*u2 + u0 := by linear_combination ex6 + ex5
  have h11 : x7 = s0*u2 + u0 - u1 := by linear_combination ex7 + h10
  have h12 : x9 = s0*u2*x8 + u0*x8 - u1*x8 := by linear_combination ex9 + (x8)*h11
  have h13 : x10 = s0 - s0*u2*x8 - u0*x8 + u1*x8 := by linear_combination ex10 - h12
  have h14 : (0:ℝ) ≤ -s0 + s0*u2*x8 + u0*x8 - u1*x8 + x12 := by linear_combination ((le_max_left _ _).trans_eq ex12.symm) - h13
  have h16 : y4 = s0*u2 - s0*u3 - u2*x12 + u3*x12 := by linear_combination ey4 + (y3)*ey1 + (-u2 + u3)*ey3
  have h17 : y5 = s0*u2 - s0*u3 + u0 - u1 - u2*x12 + u3*x12 := by linear_combination ey5 + ey2 + h16
  have h18 : y7 = s0*u2 - s0*u3 + u0 - u1 + u3*x12 := by linear_combination ey7 + h17 + ey6
  have h19 : (0:ℝ) < u3 := by linear_combination h8
  have h20 : (u3)*x8 = 1 := by linear_combination (rcp_rel ex8 h19.ne')
  have h21 : (0:ℝ) ≤ s0*u2 - s0*u3 + u0 - u1 + u3*x12 := by linear_combination (mul_nonneg (pow_pos h19 1).le h14) + ((s0*u2 + u0 - u1)*(u3)^(0:ℕ)*(((u3)*x8)^(0:ℕ)))*h20
  have h24 : y0 ≤ y7 := by linear_combination h21 + ey0 - h18
  exact h24

/-- projected normal residual is nonnegative -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ ((((u 0) - (u 1)) + (((u 3) - (u 2)) * ((n 0) - (s 0)))) + ((n 0) * (u 2)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 16) (0:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 0 5 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 1 6 (.bin .add 1 5) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 2) rfl rfl) (Graph.row wf s u 3 8 (.una .rcp 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 5 10 (.bin .sub 0 9) rfl rfl) (Graph.row wf s u 7 12 (.bin .max 10 11) rfl rfl) (Graph.row wf s u 11 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 8 ⟨.ge, 4, 16⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x16 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex5 : x5 = (s0 * u2))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (x6 - u1))
    (ex8 : x8 = u3⁻¹)
    (ex9 : x9 = (x7 * x8))
    (ex10 : x10 = (s0 - x9))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = (max x10 x11))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x16 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u3 - u2))
    (ey1 : y1 = (u0 - u1))
    (ey2 : y2 = (x12 - s0))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = (x12 * u2))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (x12 * y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  rcases lt_or_ge x10 x11 with c0 | c0
  · have h15 : x12 = 0 := by linear_combination (max_no ex12 c0.le) + ex11
    have h16 : y2 = -s0 := by linear_combination ey2 + h15
    have h17 : y3 = s0*u2 - s0*u3 := by linear_combination ey3 + (y2)*ey0 + (-u2 + u3)*h16
    have h18 : y4 = s0*u2 - s0*u3 + u0 - u1 := by linear_combination ey4 + ey1 + h17
    have h19 : y5 = 0 := by linear_combination ey5 + (u2)*h15
    have h20 : y6 = s0*u2 - s0*u3 + u0 - u1 := by linear_combination ey6 + h18 + h19
    have h21 : y7 = 0 := by linear_combination ey7 + (y6)*h15 + (0)*h20
    have h22 : y7 = y8 := by linear_combination h21 - ey8
    exact h22
  · have h8 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex16
    have h10 : x6 = s0*u2 + u0 := by linear_combination ex6 + ex5
    have h11 : x7 = s0*u2 + u0 - u1 := by linear_combination ex7 + h10
    have h12 : x9 = s0*u2*x8 + u0*x8 - u1*x8 := by linear_combination ex9 + (x8)*h11
    have h13 : x10 = s0 - s0*u2*x8 - u0*x8 + u1*x8 := by linear_combination ex10 - h12
    have h15 : x12 = s0 - s0*u2*x8 - u0*x8 + u1*x8 := by linear_combination (max_yes ex12 c0) + h13
    have h16 : y2 = -s0*u2*x8 - u0*x8 + u1*x8 := by linear_combination ey2 + h15
    have h17 : y3 = -s0*u2*u3*x8 + s0*u2^(2:ℕ)*x8 + u0*u2*x8 - u0*u3*x8 - u1*u2*x8 + u1*u3*x8 := by linear_combination ey3 + (y2)*ey0 + (-u2 + u3)*h16
    have h18 : y4 = -s0*u2*u3*x8 + s0*u2^(2:ℕ)*x8 + u0 + u0*u2*x8 - u0*u3*x8 - u1 - u1*u2*x8 + u1*u3*x8 := by linear_combination ey4 + ey1 + h17
    have h19 : y5 = s0*u2 - s0*u2^(2:ℕ)*x8 - u0*u2*x8 + u1*u2*x8 := by linear_combination ey5 + (u2)*h15
    have h20 : y6 = s0*u2 - s0*u2*u3*x8 + u0 - u0*u3*x8 - u1 + u1*u3*x8 := by linear_combination ey6 + h18 + h19
    have h21 : y7 = s0*u0 + 2*s0*u0*u2*u3*x8^(2:ℕ) - 2*s0*u0*u2*x8 - s0*u0*u3*x8 - s0*u1 - 2*s0*u1*u2*u3*x8^(2:ℕ) + 2*s0*u1*u2*x8 + s0*u1*u3*x8 + s0^(2:ℕ)*u2 - s0^(2:ℕ)*u2*u3*x8 + s0^(2:ℕ)*u2^(2:ℕ)*u3*x8^(2:ℕ) - s0^(2:ℕ)*u2^(2:ℕ)*x8 - 2*u0*u1*u3*x8^(2:ℕ) + 2*u0*u1*x8 + u0^(2:ℕ)*u3*x8^(2:ℕ) - u0^(2:ℕ)*x8 + u1^(2:ℕ)*u3*x8^(2:ℕ) - u1^(2:ℕ)*x8 := by linear_combination ey7 + (y6)*h15 + (s0 - s0*u2*x8 - u0*x8 + u1*x8)*h20
    have h22 : (0:ℝ) < u3 := by linear_combination h8
    have h23 : (u3)*x8 = 1 := by linear_combination (rcp_rel ex8 h22.ne')
    have h24 : 1 - u3*x8 = 0 := zero_of_mul (pow_pos h22 1).ne' (by linear_combination ((-u3)*(u3)^(0:ℕ)*(((u3)*x8)^(0:ℕ)))*h23)
    have h25 : u3*x8^(2:ℕ) - x8 = 0 := zero_of_mul (pow_pos h22 2).ne' (by linear_combination ((-1)*(u3)^(1:ℕ)*(((u3)*x8)^(0:ℕ)) + (u3)*(u3)^(0:ℕ)*(((u3)*x8)^(0:ℕ) + ((u3)*x8)^(1:ℕ)))*h23)
    have h26 : s0*u0 + 2*s0*u0*u2*u3*x8^(2:ℕ) - 2*s0*u0*u2*x8 - s0*u0*u3*x8 - s0*u1 - 2*s0*u1*u2*u3*x8^(2:ℕ) + 2*s0*u1*u2*x8 + s0*u1*u3*x8 + s0^(2:ℕ)*u2 - s0^(2:ℕ)*u2*u3*x8 + s0^(2:ℕ)*u2^(2:ℕ)*u3*x8^(2:ℕ) - s0^(2:ℕ)*u2^(2:ℕ)*x8 - 2*u0*u1*u3*x8^(2:ℕ) + 2*u0*u1*x8 + u0^(2:ℕ)*u3*x8^(2:ℕ) - u0^(2:ℕ)*x8 + u1^(2:ℕ)*u3*x8^(2:ℕ) - u1^(2:ℕ)*x8 = 0 := by linear_combination (s0*u0 - s0*u1 + s0^(2:ℕ)*u2)*h24 + (2*s0*u0*u2 - 2*s0*u1*u2 + s0^(2:ℕ)*u2^(2:ℕ) - 2*u0*u1 + u0^(2:ℕ) + u1^(2:ℕ))*h25
    have h27 : y7 = y8 := by linear_combination h21 - ey8 + h26
    exact h27

/-- normal complementarity -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 0) * ((((u 0) - (u 1)) + (((u 3) - (u 2)) * ((n 0) - (s 0)))) + ((n 0) * (u 2)))) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 16) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 5 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 1 6 (.bin .add 1 5) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 2) rfl rfl) (Graph.row wf s u 3 8 (.una .rcp 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 5 10 (.bin .sub 0 9) rfl rfl) (Graph.row wf s u 6 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 12 (.bin .max 10 11) rfl rfl) (Graph.row wf s u 11 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 8 ⟨.ge, 4, 16⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 5 14, .test 10])
def gStep : StepCert := ⟨100, gPlan, [(0, 589825, 67)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 524289, 71)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 71)], [(589825, 67)], [], 1, [(589825, 67)], []⟩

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
def stepSource : Source := ⟨1, 4, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .bin .mul 0 3,
    .bin .add 1 5,
    .bin .sub 6 2,
    .una .rcp 4,
    .bin .mul 7 8,
    .bin .sub 0 9,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 10 11,
    .bin .sub 4 3,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [12], [⟨.ge, 0, 11⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 17⟩, ⟨.ge, 4, 17⟩, ⟨.le, 4, 16⟩, ⟨.ge, 13, 18⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
