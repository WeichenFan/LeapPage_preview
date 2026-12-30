import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 4, [
    .bin .add 3 4,
    .bin .mul 0 3,
    .bin .add 1 6,
    .bin .sub 7 2,
    .una .rcp 5,
    .bin .mul 8 9,
    .bin .sub 0 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4014000000000000 (5) 1],
  [13], [⟨.ge, 0, 12⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 16⟩, ⟨.le, 4, 14⟩, ⟨.ge, 5, 16⟩, ⟨.le, 5, 17⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 64, 28, [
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
    .ldF 63 7 0,
    .cvta 10 2,
    .madw 12 1 32 10,
    .ldF 10 12 0,
    .ldF 11 12 8,
    .ldF 12 12 16,
    .ldF 13 12 24,
    .bin .add 14 12 13,
    .una .rcp 17 14,
    .immF 24 13839561654909534208,
    .bit .ge 15 10 24,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 34 4616189618054758400,
    .bit .le 19 10 34,
    .and32 20 16 19,
    .bit .ge 23 11 24,
    .and32 24 20 23,
    .bit .le 27 11 34,
    .and32 28 24 27,
    .immF 28 0,
    .bit .ge 31 12 28,
    .and32 32 28 31,
    .immF 36 4607182418800017408,
    .bit .le 35 12 36,
    .and32 36 32 35,
    .bit .ge 39 13 36,
    .and32 40 36 39,
    .bit .le 43 13 34,
    .and32 44 40 43,
    .bit .ge 47 14 36,
    .and32 48 44 47,
    .immF 38 4617315517961601024,
    .bit .le 51 14 38,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0,
    .movF 62 63], .next⟩,
  ⟨some 3, true, [
    .and32 58 74 52,
    .bin .mul 39 62 12,
    .bin .add 42 10 39,
    .bin .sub 45 42 11,
    .bin .mul 48 45 17,
    .bin .sub 51 62 48,
    .immF 58 0,
    .bin .max 63 51 58,
    .bit .ge 61 62 58,
    .and32 62 58 61,
    .immF 60 4616189618054758400,
    .bit .le 65 62 60,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 62 63], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 8 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 63,
    .st32 24 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 9, 12, 14, 15, 16, 17],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 9, 0, 2, 0, 0, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 0, 11, 0, 0],
  [0, 0, 0],
  [0, 6, 7, 8, 10, 11, 0, 13, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(62, (.val 0)), (12, (.val 3)), (10, (.val 1)), (11, (.val 2)), (17, (.val 9))], [(74, (.flg true 0)), (52, (.flg false 4092)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(63, (.val 0))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (655361, 70), (655361, 70)]

theorem core0 (x11 x12 x13 y0 : ℝ)
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (max x11 x12))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x13 := by
  have h17 : (0:ℝ) ≤ x13 := by linear_combination ((le_max_right _ _).trans_eq ex13.symm) - ex12
  have h18 : y0 ≤ x13 := by linear_combination h17 + ey0
  exact h18

/-- normal impulse is nonnegative -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (0:ℝ) (Graph.row wf s u 7 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 13 (.bin .max 11 12) rfl rfl) (by norm_num)

theorem core1 (s0 u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex5 : x5 = (u2 + u3))
    (ex6 : x6 = (s0 * u2))
    (ex7 : x7 = (u0 + x6))
    (ex8 : x8 = (x7 - u1))
    (ex9 : x9 = x5⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 - x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (max x11 x12))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x12 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x16 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u2 + u3))
    (ey2 : y2 = (s0 * u3))
    (ey3 : y3 = (u1 - u0))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x13 * y1))
    (ey6 : y6 = (y5 - y4))
    : y0 ≤ y6 := by
  have h6 : (0:ℝ) ≤ u2 := by linear_combination g6 - ex12
  have h8 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex16
  have h12 : x7 = s0*u2 + u0 := by linear_combination ex7 + ex6
  have h13 : x8 = s0*u2 + u0 - u1 := by linear_combination ex8 + h12
  have h14 : x10 = s0*u2*x9 + u0*x9 - u1*x9 := by linear_combination ex10 + (x9)*h13
  have h15 : x11 = s0 - s0*u2*x9 - u0*x9 + u1*x9 := by linear_combination ex11 - h14
  have h16 : (0:ℝ) ≤ -s0 + s0*u2*x9 + u0*x9 - u1*x9 + x13 := by linear_combination ((le_max_left _ _).trans_eq ex13.symm) - h15
  have h18 : y5 = u2*x13 + u3*x13 := by linear_combination ey5 + (x13)*ey1
  have h19 : y4 = s0*u3 - u0 + u1 := by linear_combination ey4 + ey2 + ey3
  have h20 : y6 = -s0*u3 + u0 - u1 + u2*x13 + u3*x13 := by linear_combination ey6 + h18 - h19
  have h23 : (0:ℝ) < u3 := by linear_combination h8
  have h24 : (0:ℝ) < x5 := by linear_combination h6 + h23 - ex5
  have h25 : (0:ℝ) < u2 + u3 := by linear_combination h24 + ex5
  have h26 : (u2 + u3)*x9 = 1 := by linear_combination (rcp_rel ex9 h24.ne') + (-x9)*ex5
  have h27 : (0:ℝ) ≤ -s0*u3 + u0 - u1 + u2*x13 + u3*x13 := by linear_combination (mul_nonneg (pow_pos h25 1).le h16) + ((s0*u2 + u0 - u1)*(u2 + u3)^(0:ℕ)*(((u2 + u3)*x9)^(0:ℕ)))*h26
  have h28 : y0 ≤ y6 := by linear_combination h27 + ey0 - h20
  exact h28

/-- projected normal residual is nonnegative -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (((n 0) * ((u 2) + (u 3))) - (((s 0) * (u 3)) + ((u 1) - (u 0))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 16) (0:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .add 1 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 7 2) rfl rfl) (Graph.row wf s u 4 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 6 11 (.bin .sub 0 10) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 13 (.bin .max 11 12) rfl rfl) (Graph.row wf s u 11 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 12⟩ rfl) (h.get 8 ⟨.ge, 4, 16⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl

theorem core2 (s0 u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex5 : x5 = (u2 + u3))
    (ex6 : x6 = (s0 * u2))
    (ex7 : x7 = (u0 + x6))
    (ex8 : x8 = (x7 - u1))
    (ex9 : x9 = x5⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 - x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (max x11 x12))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x12 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x16 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 + u3))
    (ey1 : y1 = (s0 * u3))
    (ey2 : y2 = (u1 - u0))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (x13 * y0))
    (ey5 : y5 = (y4 - y3))
    (ey6 : y6 = (x13 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge x11 x12 with c0 | c0
  · have h17 : x13 = 0 := by linear_combination (max_no ex13 c0.le) + ex12
    have h18 : y3 = s0*u3 - u0 + u1 := by linear_combination ey3 + ey1 + ey2
    have h19 : y4 = 0 := by linear_combination ey4 + (y0)*h17 + (0)*ey0
    have h20 : y5 = -s0*u3 + u0 - u1 := by linear_combination ey5 + h19 - h18
    have h21 : y6 = 0 := by linear_combination ey6 + (y5)*h17 + (0)*h20
    have h22 : y6 = y7 := by linear_combination h21 - ey7
    exact h22
  · have h6 : (0:ℝ) ≤ u2 := by linear_combination g6 - ex12
    have h8 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex16
    have h12 : x7 = s0*u2 + u0 := by linear_combination ex7 + ex6
    have h13 : x8 = s0*u2 + u0 - u1 := by linear_combination ex8 + h12
    have h14 : x10 = s0*u2*x9 + u0*x9 - u1*x9 := by linear_combination ex10 + (x9)*h13
    have h15 : x11 = s0 - s0*u2*x9 - u0*x9 + u1*x9 := by linear_combination ex11 - h14
    have h17 : x13 = s0 - s0*u2*x9 - u0*x9 + u1*x9 := by linear_combination (max_yes ex13 c0) + h15
    have h18 : y3 = s0*u3 - u0 + u1 := by linear_combination ey3 + ey1 + ey2
    have h19 : y4 = s0*u2 - s0*u2*u3*x9 - s0*u2^(2:ℕ)*x9 + s0*u3 - u0*u2*x9 - u0*u3*x9 + u1*u2*x9 + u1*u3*x9 := by linear_combination ey4 + (y0)*h17 + (s0 - s0*u2*x9 - u0*x9 + u1*x9)*ey0
    have h20 : y5 = s0*u2 - s0*u2*u3*x9 - s0*u2^(2:ℕ)*x9 + u0 - u0*u2*x9 - u0*u3*x9 - u1 + u1*u2*x9 + u1*u3*x9 := by linear_combination ey5 + h19 - h18
    have h21 : y6 = s0*u0 + 2*s0*u0*u2*u3*x9^(2:ℕ) - 3*s0*u0*u2*x9 + 2*s0*u0*u2^(2:ℕ)*x9^(2:ℕ) - s0*u0*u3*x9 - s0*u1 - 2*s0*u1*u2*u3*x9^(2:ℕ) + 3*s0*u1*u2*x9 - 2*s0*u1*u2^(2:ℕ)*x9^(2:ℕ) + s0*u1*u3*x9 + s0^(2:ℕ)*u2 - s0^(2:ℕ)*u2*u3*x9 + s0^(2:ℕ)*u2^(2:ℕ)*u3*x9^(2:ℕ) - 2*s0^(2:ℕ)*u2^(2:ℕ)*x9 + s0^(2:ℕ)*u2^(3:ℕ)*x9^(2:ℕ) - 2*u0*u1*u2*x9^(2:ℕ) - 2*u0*u1*u3*x9^(2:ℕ) + 2*u0*u1*x9 + u0^(2:ℕ)*u2*x9^(2:ℕ) + u0^(2:ℕ)*u3*x9^(2:ℕ) - u0^(2:ℕ)*x9 + u1^(2:ℕ)*u2*x9^(2:ℕ) + u1^(2:ℕ)*u3*x9^(2:ℕ) - u1^(2:ℕ)*x9 := by linear_combination ey6 + (y5)*h17 + (s0 - s0*u2*x9 - u0*x9 + u1*x9)*h20
    have h22 : (0:ℝ) < u3 := by linear_combination h8
    have h23 : (0:ℝ) < x5 := by linear_combination h6 + h22 - ex5
    have h24 : (0:ℝ) < u2 + u3 := by linear_combination h23 + ex5
    have h25 : (u2 + u3)*x9 = 1 := by linear_combination (rcp_rel ex9 h23.ne') + (-x9)*ex5
    have h26 : u2 - u2*u3*x9 + u2^(2:ℕ)*u3*x9^(2:ℕ) - 2*u2^(2:ℕ)*x9 + u2^(3:ℕ)*x9^(2:ℕ) = 0 := zero_of_mul (pow_pos h24 2).ne' (by linear_combination ((-u2*u3 - 2*u2^(2:ℕ))*(u2 + u3)^(1:ℕ)*(((u2 + u3)*x9)^(0:ℕ)) + (u2^(2:ℕ)*u3 + u2^(3:ℕ))*(u2 + u3)^(0:ℕ)*(((u2 + u3)*x9)^(0:ℕ) + ((u2 + u3)*x9)^(1:ℕ)))*h25)
    have h27 : 1 + 2*u2*u3*x9^(2:ℕ) - 3*u2*x9 + 2*u2^(2:ℕ)*x9^(2:ℕ) - u3*x9 = 0 := zero_of_mul (pow_pos h24 2).ne' (by linear_combination ((-3*u2 - u3)*(u2 + u3)^(1:ℕ)*(((u2 + u3)*x9)^(0:ℕ)) + (2*u2*u3 + 2*u2^(2:ℕ))*(u2 + u3)^(0:ℕ)*(((u2 + u3)*x9)^(0:ℕ) + ((u2 + u3)*x9)^(1:ℕ)))*h25)
    have h28 : u2*x9^(2:ℕ) + u3*x9^(2:ℕ) - x9 = 0 := zero_of_mul (pow_pos h24 2).ne' (by linear_combination ((u2 + u3)*(u2 + u3)^(0:ℕ)*(((u2 + u3)*x9)^(0:ℕ) + ((u2 + u3)*x9)^(1:ℕ)) + (-1)*(u2 + u3)^(1:ℕ)*(((u2 + u3)*x9)^(0:ℕ)))*h25)
    have h29 : s0*u0 + 2*s0*u0*u2*u3*x9^(2:ℕ) - 3*s0*u0*u2*x9 + 2*s0*u0*u2^(2:ℕ)*x9^(2:ℕ) - s0*u0*u3*x9 - s0*u1 - 2*s0*u1*u2*u3*x9^(2:ℕ) + 3*s0*u1*u2*x9 - 2*s0*u1*u2^(2:ℕ)*x9^(2:ℕ) + s0*u1*u3*x9 + s0^(2:ℕ)*u2 - s0^(2:ℕ)*u2*u3*x9 + s0^(2:ℕ)*u2^(2:ℕ)*u3*x9^(2:ℕ) - 2*s0^(2:ℕ)*u2^(2:ℕ)*x9 + s0^(2:ℕ)*u2^(3:ℕ)*x9^(2:ℕ) - 2*u0*u1*u2*x9^(2:ℕ) - 2*u0*u1*u3*x9^(2:ℕ) + 2*u0*u1*x9 + u0^(2:ℕ)*u2*x9^(2:ℕ) + u0^(2:ℕ)*u3*x9^(2:ℕ) - u0^(2:ℕ)*x9 + u1^(2:ℕ)*u2*x9^(2:ℕ) + u1^(2:ℕ)*u3*x9^(2:ℕ) - u1^(2:ℕ)*x9 = 0 := by linear_combination (s0^(2:ℕ))*h26 + (s0*u0 - s0*u1)*h27 + (-2*u0*u1 + u0^(2:ℕ) + u1^(2:ℕ))*h28
    have h30 : y6 = y7 := by linear_combination h21 - ey7 + h29
    exact h30

/-- normal impulse and residual are complementary -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 0) * (((n 0) * ((u 2) + (u 3))) - (((s 0) * (u 3)) + ((u 1) - (u 0))))) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 16) _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .add 1 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 7 2) rfl rfl) (Graph.row wf s u 4 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 6 11 (.bin .sub 0 10) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 13 (.bin .max 11 12) rfl rfl) (Graph.row wf s u 11 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 12⟩ rfl) (h.get 8 ⟨.ge, 4, 16⟩ rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h⟩

def gPlan : Near.Plan := (.cut [.fwd 5 13] (3) (316912650057057350374175801344) (.leaf [.fwd 5 7, .fwd 13 1]) (.leaf [.fwd 5 1, .fwd 9 3, .fwd 13 1]))
def gStep : StepCert := ⟨100, gPlan, [(0, 478413, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 655361, 70), (11, 655361, 70)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (655361, 70), (655361, 70)], [(478413, 66)], [], 1, [(478413, 66)], []⟩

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
    .bin .add 3 4,
    .bin .mul 0 3,
    .bin .add 1 6,
    .bin .sub 7 2,
    .una .rcp 5,
    .bin .mul 8 9,
    .bin .sub 0 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4014000000000000 (5) 1],
  [13], [⟨.ge, 0, 12⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 16⟩, ⟨.le, 4, 14⟩, ⟨.ge, 5, 16⟩, ⟨.le, 5, 17⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
