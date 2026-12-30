import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 3, [
    .bin .sub 4 3,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 6 7,
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 4,
    .bin .mul 9 10,
    .bin .mul 5 11,
    .bin .mul 8 8,
    .bin .mul 12 13,
    .bin .mul 8 14,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 15 16,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 10 18,
    .bin .mul 5 19,
    .bin .mul 8 20,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [17, 14, 21], [⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 27⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 51, 69, 31, [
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
    .ldF 66 7 0,
    .ldF 67 7 8,
    .ldF 68 7 16,
    .cvta 12 2,
    .madw 14 1 24 12,
    .ldF 13 14 0,
    .ldF 14 14 8,
    .ldF 15 14 16,
    .bin .sub 16 14 13,
    .immF 21 0,
    .bin .max 19 16 21,
    .una .rcp 22 14,
    .immF 25 4611686018427387904,
    .bin .mul 24 25 22,
    .bin .mul 27 15 24,
    .bin .mul 30 19 19,
    .bin .mul 33 27 30,
    .bin .mul 36 19 33,
    .immF 41 4599676419421066581,
    .bin .mul 39 36 41,
    .immF 44 4616189618054758400,
    .bin .mul 42 22 44,
    .bin .mul 45 15 42,
    .bin .mul 48 19 45,
    .immF 52 4553139223271571456,
    .bit .ge 15 13 52,
    .imm32 50 1,
    .and32 16 50 15,
    .immF 54 4575657221408423936,
    .bit .le 19 13 54,
    .and32 20 16 19,
    .immF 56 4562146422526312448,
    .bit .ge 23 14 56,
    .and32 24 20 23,
    .immF 58 4571153621781053440,
    .bit .le 27 14 58,
    .and32 28 24 27,
    .immF 60 4607182418800017408,
    .bit .ge 31 15 60,
    .and32 32 28 31,
    .immF 62 4697254411347427328,
    .bit .le 35 15 62,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 50 1,
    .imm32 48 0], .next⟩,
  ⟨some 3, true, [
    .and32 50 50 36,
    .add32 48 48 1,
    .setpR .lt 3 48 8,
    .movF 66 39,
    .movF 67 33,
    .movF 68 48], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 24 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 66,
    .stF 21 8 67,
    .stF 21 16 68,
    .st32 25 0 50], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 0, 8, 10, 0, 11, 12, 13, 14, 15, 0, 17, 0, 19, 20, 21, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(39, (.val 17)), (33, (.val 14)), (48, (.val 21))], [(50, (.flg true 0)), (36, (.flg false 63)), (48, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(66, (.val 0)), (67, (.val 1)), (68, (.val 2))], [(1, .env), (50, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 x6 x7 x8 x10 x18 x19 x20 x21 x24 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex6 : x6 = (u1 - u0))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (max x6 x7))
    (ex10 : x10 = u1⁻¹)
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (u2 * x19))
    (ex21 : x21 = (x8 * x20))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g2 : x24 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x21 * u1))
    (ey1 : y1 = (u1 - u0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    (ey4 : y4 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (u2 * y4))
    (ey6 : y6 = (y3 * y5))
    : y0 = y6 := by
  have h2 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g2 - ex24
  have h6 : x19 = 4*x10 := by linear_combination ex19 + (x10)*ex18
  have h7 : x20 = 4*u2*x10 := by linear_combination ex20 + (u2)*h6
  have h10 : x21 = 4*u2*x10*x8 := by linear_combination ex21 + (x8)*h7
  have h11 : y5 = 4*u2 := by linear_combination ey5 + (u2)*ey4
  have h12 : y0 = 4*u1*u2*x10*x8 := by linear_combination ey0 + (u1)*h10
  have h13 : y1 = x6 := by linear_combination ey1 - ex6
  have h14 : y2 = x7 := by linear_combination ey2 - ex7
  have h15 : y3 = x8 := ey3.trans ((congrArg₂ max h13 h14).trans ex8.symm)
  have h16 : y6 = 4*u2*x8 := by linear_combination ey6 + (y5)*h15 + (x8)*h11
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (u1)*x10 = 1 := by linear_combination (rcp_rel ex10 h17.ne')
  have h19 : 1 - u1*x10 = 0 := zero_of_mul (pow_pos h17 1).ne' (by linear_combination ((-u1)*(u1)^(0:ℕ)*(((u1)*x10)^(0:ℕ)))*h18)
  have h20 : 4*u1*u2*x10*x8 - 4*u2*x8 = 0 := by linear_combination (-4*u2*x8)*h19
  have h21 : y0 = y6 := by linear_combination h12 - h16 + h20
  exact h21

/-- curvature normalization -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 2) * (u 1)) = ((max ((u 1) - (u 0)) (0:ℝ)) * ((u 2) * (4:ℝ)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl)]
  exact core0 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) _ _ (0:ℝ) _ (4:ℝ) _ _ (Graph.row wf s u 0 6 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 1 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 8 (.bin .max 6 7) rfl rfl) (Graph.row wf s u 4 10 (.una .rcp 4) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 13 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 14 20 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 15 21 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 18 24 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 2 ⟨.ge, 4, 24⟩ rfl) rfl rfl (by norm_num) rfl (by norm_num) rfl rfl

theorem core1 (u0 u1 u2 x6 x7 x8 x9 x10 x11 x12 x13 x14 x18 x19 x20 x21 y0 y1 y2 y3 : ℝ)
    (ex6 : x6 = (u1 - u0))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (max x6 x7))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (u2 * x11))
    (ex13 : x13 = (x8 * x8))
    (ex14 : x14 = (x12 * x13))
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (u2 * x19))
    (ex21 : x21 = (x8 * x20))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x14 * y0))
    (ey2 : y2 = (u1 - u0))
    (ey3 : y3 = (x21 * y2))
    : y1 = y3 := by
  rcases lt_or_ge x6 x7 with c0 | c0
  · have h7 : x8 = 0 := by linear_combination (max_no ex8 c0.le) + ex7
    have h8 : x11 = 2*x10 := by linear_combination ex11 + (x10)*ex9
    have h9 : x12 = 2*u2*x10 := by linear_combination ex12 + (u2)*h8
    have h10 : x13 = 0 := by linear_combination ex13 + (x8)*h7 + (0)*h7
    have h11 : x14 = 0 := by linear_combination ex14 + (x13)*h9 + (2*u2*x10)*h10
    have h12 : x19 = 4*x10 := by linear_combination ex19 + (x10)*ex18
    have h13 : x20 = 4*u2*x10 := by linear_combination ex20 + (u2)*h12
    have h14 : x21 = 0 := by linear_combination ex21 + (x20)*h7 + (0)*h13
    have h15 : y1 = 0 := by linear_combination ey1 + (y0)*h11 + (0)*ey0
    have h16 : y3 = 0 := by linear_combination ey3 + (y2)*h14 + (0)*ey2
    have h17 : y1 = y3 := by linear_combination h15 - h16
    exact h17
  · have h7 : x11 = 2*x10 := by linear_combination ex11 + (x10)*ex9
    have h8 : x12 = 2*u2*x10 := by linear_combination ex12 + (u2)*h7
    have h9 : x8 = -u0 + u1 := by linear_combination (max_yes ex8 c0) + ex6
    have h10 : x13 = -2*u0*u1 + u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ex13 + (x8)*h9 + (-u0 + u1)*h9
    have h11 : x14 = -4*u0*u1*u2*x10 + 2*u0^(2:ℕ)*u2*x10 + 2*u1^(2:ℕ)*u2*x10 := by linear_combination ex14 + (x13)*h8 + (2*u2*x10)*h10
    have h12 : x19 = 4*x10 := by linear_combination ex19 + (x10)*ex18
    have h13 : x20 = 4*u2*x10 := by linear_combination ex20 + (u2)*h12
    have h14 : x21 = -4*u0*u2*x10 + 4*u1*u2*x10 := by linear_combination ex21 + (x20)*h9 + (-u0 + u1)*h13
    have h15 : y1 = -8*u0*u1*u2*x10 + 4*u0^(2:ℕ)*u2*x10 + 4*u1^(2:ℕ)*u2*x10 := by linear_combination ey1 + (y0)*h11 + (-4*u0*u1*u2*x10 + 2*u0^(2:ℕ)*u2*x10 + 2*u1^(2:ℕ)*u2*x10)*ey0
    have h16 : y3 = -8*u0*u1*u2*x10 + 4*u0^(2:ℕ)*u2*x10 + 4*u1^(2:ℕ)*u2*x10 := by linear_combination ey3 + (y2)*h14 + (-4*u0*u2*x10 + 4*u1*u2*x10)*ey2
    have h17 : y1 = y3 := by linear_combination h15 - h16
    exact h17

/-- load and curvature -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 1) * (2:ℝ)) = ((n 2) * ((u 1) - (u 0)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core1 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (2:ℝ) _ _ _ (Graph.row wf s u 0 6 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 1 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 8 (.bin .max 6 7) rfl rfl) (Graph.row wf s u 3 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 6 12 (.bin .mul 5 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 13 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 14 20 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 15 21 (.bin .mul 8 20) rfl rfl) (by norm_num) rfl rfl rfl

theorem core2 (u0 u1 u2 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 y0 y1 y2 y3 : ℝ)
    (ex6 : x6 = (u1 - u0))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (max x6 x7))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (u2 * x11))
    (ex13 : x13 = (x8 * x8))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (x8 * x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ey0 : y0 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x17 * y0))
    (ey2 : y2 = (u1 - u0))
    (ey3 : y3 = (x14 * y2))
    : y1 = y3 := by
  rcases lt_or_ge x6 x7 with c0 | c0
  · have h7 : x8 = 0 := by linear_combination (max_no ex8 c0.le) + ex7
    have h8 : x11 = 2*x10 := by linear_combination ex11 + (x10)*ex9
    have h9 : x12 = 2*u2*x10 := by linear_combination ex12 + (u2)*h8
    have h10 : x13 = 0 := by linear_combination ex13 + (x8)*h7 + (0)*h7
    have h11 : x14 = 0 := by linear_combination ex14 + (x13)*h9 + (2*u2*x10)*h10
    have h12 : x15 = 0 := by linear_combination ex15 + (x14)*h7 + (0)*h11
    have h13 : x17 = 0 := by linear_combination ex17 + (x16)*h12 + (0)*ex16
    have h14 : y1 = 0 := by linear_combination ey1 + (y0)*h13 + (0)*ey0
    have h15 : y3 = 0 := by linear_combination ey3 + (y2)*h11 + (0)*ey2
    have h16 : y1 = y3 := by linear_combination h14 - h15
    exact h16
  · have h7 : x8 = -u0 + u1 := by linear_combination (max_yes ex8 c0) + ex6
    have h8 : x11 = 2*x10 := by linear_combination ex11 + (x10)*ex9
    have h9 : x12 = 2*u2*x10 := by linear_combination ex12 + (u2)*h8
    have h10 : x13 = -2*u0*u1 + u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ex13 + (x8)*h7 + (-u0 + u1)*h7
    have h11 : x14 = -4*u0*u1*u2*x10 + 2*u0^(2:ℕ)*u2*x10 + 2*u1^(2:ℕ)*u2*x10 := by linear_combination ex14 + (x13)*h9 + (2*u2*x10)*h10
    have h12 : x15 = -6*u0*u1^(2:ℕ)*u2*x10 + 6*u0^(2:ℕ)*u1*u2*x10 - 2*u0^(3:ℕ)*u2*x10 + 2*u1^(3:ℕ)*u2*x10 := by linear_combination ex15 + (x14)*h7 + (-u0 + u1)*h11
    have h13 : x17 = -2*u0*u1^(2:ℕ)*u2*x10 + 2*u0^(2:ℕ)*u1*u2*x10 - 2/3*u0^(3:ℕ)*u2*x10 + 2/3*u1^(3:ℕ)*u2*x10 := by linear_combination ex17 + (x16)*h12 + (-6*u0*u1^(2:ℕ)*u2*x10 + 6*u0^(2:ℕ)*u1*u2*x10 - 2*u0^(3:ℕ)*u2*x10 + 2*u1^(3:ℕ)*u2*x10)*ex16
    have h14 : y1 = -6*u0*u1^(2:ℕ)*u2*x10 + 6*u0^(2:ℕ)*u1*u2*x10 - 2*u0^(3:ℕ)*u2*x10 + 2*u1^(3:ℕ)*u2*x10 := by linear_combination ey1 + (y0)*h13 + (-2*u0*u1^(2:ℕ)*u2*x10 + 2*u0^(2:ℕ)*u1*u2*x10 - 2/3*u0^(3:ℕ)*u2*x10 + 2/3*u1^(3:ℕ)*u2*x10)*ey0
    have h15 : y3 = -6*u0*u1^(2:ℕ)*u2*x10 + 6*u0^(2:ℕ)*u1*u2*x10 - 2*u0^(3:ℕ)*u2*x10 + 2*u1^(3:ℕ)*u2*x10 := by linear_combination ey3 + (y2)*h11 + (-4*u0*u1*u2*x10 + 2*u0^(2:ℕ)*u2*x10 + 2*u1^(2:ℕ)*u2*x10)*ey2
    have h16 : y1 = y3 := by linear_combination h14 - h15
    exact h16

/-- energy and load -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 0) * (3:ℝ)) = ((n 1) * ((u 1) - (u 0)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core2 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (3:ℝ) _ _ _ (Graph.row wf s u 0 6 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 1 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 8 (.bin .max 6 7) rfl rfl) (Graph.row wf s u 3 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 6 12 (.bin .mul 5 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .mul 8 14) rfl rfl) (Graph.row wf s u 10 16 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 11 17 (.bin .mul 15 16) rfl rfl) (by norm_num) rfl rfl rfl

theorem core3 (u2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (u2 * x11))
    (ex13 : x13 = (x8 * x8))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (x8 * x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (u2 * x19))
    (ex21 : x21 = (x8 * x20))
    (ey0 : y0 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x17 * y0))
    (ey2 : y2 = (x21 * y1))
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (x14 * x14))
    (ey5 : y5 = (y3 * y4))
    : y2 = y5 := by
  have h6 : x11 = 2*x10 := by linear_combination ex11 + (x10)*ex9
  have h7 : x12 = 2*u2*x10 := by linear_combination ex12 + (u2)*h6
  have h10 : x14 = 2*u2*x10*x8^(2:ℕ) := by linear_combination ex14 + (x13)*h7 + (2*u2*x10)*ex13
  have h11 : x15 = 2*u2*x10*x8^(3:ℕ) := by linear_combination ex15 + (x8)*h10
  have h12 : x17 = 2/3*u2*x10*x8^(3:ℕ) := by linear_combination ex17 + (x16)*h11 + (2*u2*x10*x8^(3:ℕ))*ex16
  have h13 : x19 = 4*x10 := by linear_combination ex19 + (x10)*ex18
  have h14 : x20 = 4*u2*x10 := by linear_combination ex20 + (u2)*h13
  have h15 : x21 = 4*u2*x10*x8 := by linear_combination ex21 + (x8)*h14
  have h16 : y4 = 4*u2^(2:ℕ)*x10^(2:ℕ)*x8^(4:ℕ) := by linear_combination ey4 + (x14)*h10 + (2*u2*x10*x8^(2:ℕ))*h10
  have h17 : y1 = 2*u2*x10*x8^(3:ℕ) := by linear_combination ey1 + (y0)*h12 + (2/3*u2*x10*x8^(3:ℕ))*ey0
  have h18 : y2 = 8*u2^(2:ℕ)*x10^(2:ℕ)*x8^(4:ℕ) := by linear_combination ey2 + (y1)*h15 + (4*u2*x10*x8)*h17
  have h19 : y5 = 8*u2^(2:ℕ)*x10^(2:ℕ)*x8^(4:ℕ) := by linear_combination ey5 + (y4)*ey3 + (2)*h16
  have h20 : y2 = y5 := by linear_combination h18 - h19
  exact h20

/-- cubic residual -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 2) * ((n 0) * (3:ℝ))) = ((2:ℝ) * ((n 1) * (n 1)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (3:ℝ) _ _ (2:ℝ) _ _ (Graph.row wf s u 3 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 6 12 (.bin .mul 5 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .mul 8 14) rfl rfl) (Graph.row wf s u 10 16 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 11 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 13 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 14 20 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 15 21 (.bin .mul 8 20) rfl rfl) (by norm_num) rfl rfl (by norm_num) rfl rfl

theorem core4 (u1 u2 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x24 x26 y0 : ℝ)
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (max x6 x7))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = u1⁻¹)
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (u2 * x11))
    (ex13 : x13 = (x8 * x8))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (x8 * x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex26 : x26 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x24 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x26 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x17 := by
  have h2 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g2 - ex24
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex26
  have h7 : (0:ℝ) ≤ x8 := by linear_combination ((le_max_right _ _).trans_eq ex8.symm) - ex7
  have h8 : x11 = 2*x10 := by linear_combination ex11 + (x10)*ex9
  have h9 : x12 = 2*u2*x10 := by linear_combination ex12 + (u2)*h8
  have h10 : x14 = 2*u2*x10*x8^(2:ℕ) := by linear_combination ex14 + (x13)*h9 + (2*u2*x10)*ex13
  have h11 : x15 = 2*u2*x10*x8^(3:ℕ) := by linear_combination ex15 + (x8)*h10
  have h12 : x17 = 2/3*u2*x10*x8^(3:ℕ) := by linear_combination ex17 + (x16)*h11 + (2*u2*x10*x8^(3:ℕ))*ex16
  have h13 : (0:ℝ) < u2 := by linear_combination h4
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h15 : (0:ℝ) < x10 := rcp_pos ex10 h14
  have h18 : (0:ℝ) ≤ 2/3*u2*x10*x8^(3:ℕ) := by linear_combination 2/3*(mul_nonneg (mul_pos h13 h15).le (pow_nonneg h7 3))
  have h19 : y0 ≤ x17 := by linear_combination h18 + ey0 - h12
  exact h19

/-- nonnegative energy -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 24) (g.valR s u 26) (0:ℝ) (Graph.row wf s u 1 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 8 (.bin .max 6 7) rfl rfl) (Graph.row wf s u 3 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 10 (.una .rcp 4) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 6 12 (.bin .mul 5 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .mul 8 14) rfl rfl) (Graph.row wf s u 10 16 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 11 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 18 24 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 20 26 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 4, 24⟩ rfl) (h.get 4 ⟨.ge, 5, 26⟩ rfl) (by norm_num)

theorem core5 (u1 u2 x8 x9 x10 x11 x12 x13 x14 x24 x26 y0 : ℝ)
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = u1⁻¹)
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (u2 * x11))
    (ex13 : x13 = (x8 * x8))
    (ex14 : x14 = (x12 * x13))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex26 : x26 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x24 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x26 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x14 := by
  have h2 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g2 - ex24
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex26
  have h6 : x11 = 2*x10 := by linear_combination ex11 + (x10)*ex9
  have h7 : x12 = 2*u2*x10 := by linear_combination ex12 + (u2)*h6
  have h10 : x14 = 2*u2*x10*x8^(2:ℕ) := by linear_combination ex14 + (x13)*h7 + (2*u2*x10)*ex13
  have h11 : (0:ℝ) < u2 := by linear_combination h4
  have h12 : (0:ℝ) < u1 := by linear_combination h2
  have h13 : (0:ℝ) < x10 := rcp_pos ex10 h12
  have h16 : (0:ℝ) ≤ 2*u2*x10*x8^(2:ℕ) := by linear_combination 2*(mul_nonneg (mul_pos h11 h13).le (sq_nonneg (x8^(1:ℕ))))
  have h17 : y0 ≤ x14 := by linear_combination h16 + ey0 - h10
  exact h17

/-- repulsive load -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 24) (g.valR s u 26) (0:ℝ) (Graph.row wf s u 3 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 10 (.una .rcp 4) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 6 12 (.bin .mul 5 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 18 24 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 20 26 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 4, 24⟩ rfl) (h.get 4 ⟨.ge, 5, 26⟩ rfl) (by norm_num)

theorem core6 (u1 u2 x6 x7 x8 x10 x18 x19 x20 x21 x24 x26 y0 : ℝ)
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (max x6 x7))
    (ex10 : x10 = u1⁻¹)
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (u2 * x19))
    (ex21 : x21 = (x8 * x20))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex26 : x26 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x24 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x26 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x21 := by
  have h2 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g2 - ex24
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex26
  have h7 : (0:ℝ) ≤ x8 := by linear_combination ((le_max_right _ _).trans_eq ex8.symm) - ex7
  have h8 : x19 = 4*x10 := by linear_combination ex19 + (x10)*ex18
  have h9 : x20 = 4*u2*x10 := by linear_combination ex20 + (u2)*h8
  have h10 : x21 = 4*u2*x10*x8 := by linear_combination ex21 + (x8)*h9
  have h11 : (0:ℝ) < u2 := by linear_combination h4
  have h12 : (0:ℝ) < u1 := by linear_combination h2
  have h13 : (0:ℝ) < x10 := rcp_pos ex10 h12
  have h16 : (0:ℝ) ≤ 4*u2*x10*x8 := by linear_combination 4*(mul_nonneg (mul_pos h11 h13).le h7)
  have h17 : y0 ≤ x21 := by linear_combination h16 + ey0 - h10
  exact h17

/-- nonnegative curvature -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 2)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 26) (0:ℝ) (Graph.row wf s u 1 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 8 (.bin .max 6 7) rfl rfl) (Graph.row wf s u 4 10 (.una .rcp 4) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 13 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 14 20 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 15 21 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 18 24 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 20 26 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 4, 24⟩ rfl) (h.get 4 ⟨.ge, 5, 26⟩ rfl) (by norm_num)

theorem core7 (u0 u1 u2 x6 x7 x8 x10 x18 x19 x20 x21 x22 x24 x26 y0 y1 : ℝ)
    (ex6 : x6 = (u1 - u0))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (max x6 x7))
    (ex10 : x10 = u1⁻¹)
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (u2 * x19))
    (ex21 : x21 = (x8 * x20))
    (ex22 : x22 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex26 : x26 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x22 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x24 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x26 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u2 * y0))
    : x21 ≤ y1 := by
  rcases lt_or_ge x6 x7 with c0 | c0
  · have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex26
    have h7 : x8 = 0 := by linear_combination (max_no ex8 c0.le) + ex7
    have h8 : x19 = 4*x10 := by linear_combination ex19 + (x10)*ex18
    have h9 : x20 = 4*u2*x10 := by linear_combination ex20 + (u2)*h8
    have h10 : x21 = 0 := by linear_combination ex21 + (x20)*h7 + (0)*h9
    have h11 : y1 = 4*u2 := by linear_combination ey1 + (u2)*ey0
    have h12 : (0:ℝ) ≤ 4*u2 := by linear_combination 4*h4
    have h13 : x21 ≤ y1 := by linear_combination h12 + h10 - h11
    exact h13
  · have h0 : (0:ℝ) ≤ -1/4096 + u0 := by linear_combination g0 - ex22
    have h2 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g2 - ex24
    have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex26
    have h7 : x8 = -u0 + u1 := by linear_combination (max_yes ex8 c0) + ex6
    have h8 : x19 = 4*x10 := by linear_combination ex19 + (x10)*ex18
    have h9 : x20 = 4*u2*x10 := by linear_combination ex20 + (u2)*h8
    have h10 : x21 = -4*u0*u2*x10 + 4*u1*u2*x10 := by linear_combination ex21 + (x20)*h7 + (-u0 + u1)*h9
    have h11 : y1 = 4*u2 := by linear_combination ey1 + (u2)*ey0
    have h12 : (0:ℝ) < u2 := by linear_combination h4
    have h13 : (0:ℝ) < u1 := by linear_combination h2
    have h15 : (u1)*x10 = 1 := by linear_combination (rcp_rel ex10 h13.ne')
    have h16 : (0:ℝ) < u0 := by linear_combination h0
    have h17 : (0:ℝ) ≤ 4*u0*u2 := by linear_combination 4*(mul_pos h16 h12)
    have h18 : (0:ℝ) ≤ 4*u0*u2*x10 - 4*u1*u2*x10 + 4*u2 := nonneg_of_mul (pow_pos h13 1) (by linear_combination h17 + (-((4*u0*u2 - 4*u1*u2)*(u1)^(0:ℕ)*(((u1)*x10)^(0:ℕ))))*h15)
    have h19 : x21 ≤ y1 := by linear_combination h18 + h10 - h11
    exact h19

/-- curvature bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 2) ≤ ((u 2) * (4:ℝ))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 2 5 rfl rfl)]
  exact core7 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 24) (g.valR s u 26) (4:ℝ) _ (Graph.row wf s u 0 6 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 1 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 8 (.bin .max 6 7) rfl rfl) (Graph.row wf s u 4 10 (.una .rcp 4) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 13 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 14 20 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 15 21 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 16 22 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (Graph.row wf s u 18 24 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 20 26 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 3, 22⟩ rfl) (h.get 2 ⟨.ge, 4, 24⟩ rfl) (h.get 4 ⟨.ge, 5, 26⟩ rfl) (by norm_num) rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h⟩

def gPlan : Near.Plan := (.cut [.fwd 6 22] (4) (2475880078570760549798248448) (.leaf [.fwd 6 1, .fwd 8 1, .fwd 10 6, .fwd 17 1, .fwd 19 3]) (.leaf [.fwd 6 1, .fwd 10 3, .fwd 14 2, .fwd 17 1, .fwd 19 3]))
def gStep : StepCert := ⟨100, gPlan, [(0, 756071, 65), (1, 806401, 56), (2, 614401, 47)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(756071, 65), (806401, 56), (614401, 47)], [], 1, [(756071, 65), (806401, 56), (614401, 47)], []⟩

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
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .sub 1 0,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 3 4,
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 1,
    .bin .mul 6 7,
    .bin .mul 2 8,
    .bin .mul 5 5,
    .bin .mul 9 10,
    .bin .mul 5 11,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 12 13,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 7 15,
    .bin .mul 2 16,
    .bin .mul 5 17,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [14, 11, 18], [⟨.ge, 0, 19⟩, ⟨.le, 0, 20⟩, ⟨.ge, 1, 21⟩, ⟨.le, 1, 22⟩, ⟨.ge, 2, 23⟩, ⟨.le, 2, 24⟩]⟩
def stepIds : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
