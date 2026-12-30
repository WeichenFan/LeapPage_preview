import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 1, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 3 4,
    .bin .mul 1 5,
    .bin .add 0 2,
    .bin .mul 3 7,
    .bin .add 6 8,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 3 10,
    .bin .add 4 11,
    .una .rcp 12,
    .bin .mul 9 13,
    .bin .mul 3 14,
    .bin .add 0 15,
    .una .rcp 5,
    .bin .mul 16 17,
    .bin .add 2 15,
    .bin .mul 17 19,
    .lit 0x3f50000000000000 (1) 1024],
  [18, 14, 20], [⟨.ge, 0, 4⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 4⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 21⟩, ⟨.le, 3, 4⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 89, 29, [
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
    .ldF 86 7 0,
    .ldF 87 7 8,
    .ldF 88 7 16,
    .cvta 12 2,
    .madw 14 1 8 12,
    .ldF 20 14 0,
    .immF 37 4607182418800017408,
    .bin .add 21 20 37,
    .immF 26 4613937818241073152,
    .bin .mul 24 20 26,
    .bin .add 27 37 24,
    .una .rcp 30 27,
    .una .rcp 32 21,
    .immF 35 4562146422526312448,
    .bit .ge 15 20 35,
    .imm32 58 1,
    .and32 16 58 15,
    .bit .le 19 20 37,
    .and32 20 16 19,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 83 88,
    .movF 84 87,
    .movF 85 86], .next⟩,
  ⟨some 3, true, [
    .and32 26 58 20,
    .bin .mul 38 84 21,
    .bin .add 41 85 83,
    .bin .mul 44 20 41,
    .bin .add 47 38 44,
    .bin .mul 87 47 30,
    .bin .mul 53 20 87,
    .bin .add 56 85 53,
    .bin .mul 86 56 32,
    .bin .add 62 83 53,
    .bin .mul 88 32 62,
    .immF 77 4607182418800017408,
    .bit .ge 29 85 77,
    .and32 30 26 29,
    .immF 79 4613937818241073152,
    .bit .le 33 85 79,
    .and32 34 30 33,
    .bit .ge 37 84 77,
    .and32 38 34 37,
    .bit .le 41 84 79,
    .and32 42 38 41,
    .bit .ge 45 83 77,
    .and32 46 42 45,
    .bit .le 49 83 79,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 83 88,
    .movF 84 87,
    .movF 85 86], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 24 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 86,
    .stF 19 8 87,
    .stF 19 16 88,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 10, 11, 12, 13, 17, 21],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 0, 5, 0, 11, 12, 13, 17, 0, 6, 0, 0, 7, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 6, 7, 8, 9, 14, 15, 16, 18, 19, 20, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(84, (.val 1)), (21, (.val 5)), (85, (.val 0)), (83, (.val 2)), (20, (.val 3)), (30, (.val 13)), (32, (.val 17))], [(58, (.flg true 0)), (20, (.flg false 192)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(86, (.val 0)), (87, (.val 1)), (88, (.val 2))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 u0 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 y0 y1 y2 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = (u0 + x4))
    (ex6 : x6 = (s1 * x5))
    (ex7 : x7 = (s0 + s2))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (x6 + x8))
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = (u0 * x14))
    (ex16 : x16 = (s0 + x15))
    (ex17 : x17 = x5⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g6 : x21 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x18 - x14))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (x18 + y1))
    : y2 = s0 := by
  have h6 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g6 - ex21
  have h8 : x5 = 1 + u0 := by linear_combination ex5 + ex4
  have h9 : x6 = s1 + s1*u0 := by linear_combination ex6 + (s1)*h8
  have h10 : x8 = s0*u0 + s2*u0 := by linear_combination ex8 + (u0)*ex7
  have h11 : x9 = s0*u0 + s1 + s1*u0 + s2*u0 := by linear_combination ex9 + h9 + h10
  have h14 : x14 = s0*u0*x13 + s1*u0*x13 + s1*x13 + s2*u0*x13 := by linear_combination ex14 + (x13)*h11
  have h15 : x15 = s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13 := by linear_combination ex15 + (u0)*h14
  have h16 : x16 = s0 + s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13 := by linear_combination ex16 + h15
  have h17 : x18 = s0*u0^(2:ℕ)*x13*x17 + s0*x17 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*u0^(2:ℕ)*x13*x17 := by linear_combination ex18 + (x17)*h16
  have h18 : y0 = -s0*u0*x13 + s0*u0^(2:ℕ)*x13*x17 + s0*x17 - s1*u0*x13 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 - s1*x13 - s2*u0*x13 + s2*u0^(2:ℕ)*x13*x17 := by linear_combination ey0 + h17 - h14
  have h19 : y1 = s0*u0*x17 - s0*u0^(2:ℕ)*x13 + s0*u0^(3:ℕ)*x13*x17 - s1*u0*x13 - s1*u0^(2:ℕ)*x13 + s1*u0^(2:ℕ)*x13*x17 + s1*u0^(3:ℕ)*x13*x17 - s2*u0^(2:ℕ)*x13 + s2*u0^(3:ℕ)*x13*x17 := by linear_combination ey1 + (u0)*h18
  have h20 : y2 = s0*u0*x17 - s0*u0^(2:ℕ)*x13 + s0*u0^(2:ℕ)*x13*x17 + s0*u0^(3:ℕ)*x13*x17 + s0*x17 - s1*u0*x13 + s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13 + 2*s1*u0^(2:ℕ)*x13*x17 + s1*u0^(3:ℕ)*x13*x17 - s2*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13*x17 + s2*u0^(3:ℕ)*x13*x17 := by linear_combination ey2 + h17 + h19
  have h21 : (0:ℝ) < x4 := by linear_combination -ex4
  have h22 : (0:ℝ) < u0 := by linear_combination h6
  have h28 : (0:ℝ) < x5 := by linear_combination h22 + h21 - ex5
  have h29 : (0:ℝ) < 1 + u0 := by linear_combination h28 + h8
  have h30 : (1 + u0)*x17 = 1 := by linear_combination (rcp_rel ex17 h28.ne') + (-x17)*h8
  have h31 : 1 - u0*x17 + u0^(2:ℕ)*x13 - u0^(2:ℕ)*x13*x17 - u0^(3:ℕ)*x13*x17 - x17 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination ((-1 - u0 - u0^(2:ℕ)*x13 - u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h30)
  have h32 : u0*x13 - u0*x13*x17 + u0^(2:ℕ)*x13 - 2*u0^(2:ℕ)*x13*x17 - u0^(3:ℕ)*x13*x17 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination ((-u0*x13 - 2*u0^(2:ℕ)*x13 - u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h30)
  have h33 : u0^(2:ℕ)*x13 - u0^(2:ℕ)*x13*x17 - u0^(3:ℕ)*x13*x17 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination ((-u0^(2:ℕ)*x13 - u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h30)
  have h34 : -s0 + s0*u0*x17 - s0*u0^(2:ℕ)*x13 + s0*u0^(2:ℕ)*x13*x17 + s0*u0^(3:ℕ)*x13*x17 + s0*x17 - s1*u0*x13 + s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13 + 2*s1*u0^(2:ℕ)*x13*x17 + s1*u0^(3:ℕ)*x13*x17 - s2*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13*x17 + s2*u0^(3:ℕ)*x13*x17 = 0 := by linear_combination (-s0)*h31 + (-s1)*h32 + (-s2)*h33
  have h35 : y2 = s0 := by linear_combination h20 + h34
  exact h35

/-- left cell balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + ((u 0) * ((n 0) - (n 1)))) = (s 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) _ _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 2) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .add 0 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 5) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 17 21 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 6 ⟨.ge, 3, 21⟩ rfl) rfl rfl rfl

theorem core1 (s0 s1 s2 u0 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y0 y1 y2 y3 y4 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = (u0 + x4))
    (ex6 : x6 = (s1 * x5))
    (ex7 : x7 = (s0 + s2))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (x6 + x8))
    (ex10 : x10 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (x4 + x11))
    (ex13 : x13 = x12⁻¹)
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = (u0 * x14))
    (ex16 : x16 = (s0 + x15))
    (ex17 : x17 = x5⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex19 : x19 = (s2 + x15))
    (ex20 : x20 = (x17 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g6 : x21 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x18 - x14))
    (ey1 : y1 = (x14 - x20))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = (u0 * y2))
    (ey4 : y4 = (x14 + y3))
    : y4 = s1 := by
  have h6 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g6 - ex21
  have h8 : x5 = 1 + u0 := by linear_combination ex5 + ex4
  have h9 : x6 = s1 + s1*u0 := by linear_combination ex6 + (s1)*h8
  have h10 : x8 = s0*u0 + s2*u0 := by linear_combination ex8 + (u0)*ex7
  have h11 : x9 = s0*u0 + s1 + s1*u0 + s2*u0 := by linear_combination ex9 + h9 + h10
  have h12 : x11 = 3*u0 := by linear_combination ex11 + (u0)*ex10
  have h13 : x12 = 1 + 3*u0 := by linear_combination ex12 + ex4 + h12
  have h14 : x14 = s0*u0*x13 + s1*u0*x13 + s1*x13 + s2*u0*x13 := by linear_combination ex14 + (x13)*h11
  have h15 : x15 = s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13 := by linear_combination ex15 + (u0)*h14
  have h16 : x16 = s0 + s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13 := by linear_combination ex16 + h15
  have h17 : x18 = s0*u0^(2:ℕ)*x13*x17 + s0*x17 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*u0^(2:ℕ)*x13*x17 := by linear_combination ex18 + (x17)*h16
  have h18 : x19 = s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2 + s2*u0^(2:ℕ)*x13 := by linear_combination ex19 + h15
  have h19 : x20 = s0*u0^(2:ℕ)*x13*x17 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*u0^(2:ℕ)*x13*x17 + s2*x17 := by linear_combination ex20 + (x17)*h18
  have h20 : y0 = -s0*u0*x13 + s0*u0^(2:ℕ)*x13*x17 + s0*x17 - s1*u0*x13 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 - s1*x13 - s2*u0*x13 + s2*u0^(2:ℕ)*x13*x17 := by linear_combination ey0 + h17 - h14
  have h21 : y1 = s0*u0*x13 - s0*u0^(2:ℕ)*x13*x17 + s1*u0*x13 - s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 + s1*x13 + s2*u0*x13 - s2*u0^(2:ℕ)*x13*x17 - s2*x17 := by linear_combination ey1 + h14 - h19
  have h22 : y2 = 2*s0*u0*x13 - 2*s0*u0^(2:ℕ)*x13*x17 - s0*x17 + 2*s1*u0*x13 - 2*s1*u0*x13*x17 - 2*s1*u0^(2:ℕ)*x13*x17 + 2*s1*x13 + 2*s2*u0*x13 - 2*s2*u0^(2:ℕ)*x13*x17 - s2*x17 := by linear_combination ey2 + h21 - h20
  have h23 : y3 = -s0*u0*x17 + 2*s0*u0^(2:ℕ)*x13 - 2*s0*u0^(3:ℕ)*x13*x17 + 2*s1*u0*x13 + 2*s1*u0^(2:ℕ)*x13 - 2*s1*u0^(2:ℕ)*x13*x17 - 2*s1*u0^(3:ℕ)*x13*x17 - s2*u0*x17 + 2*s2*u0^(2:ℕ)*x13 - 2*s2*u0^(3:ℕ)*x13*x17 := by linear_combination ey3 + (u0)*h22
  have h24 : y4 = s0*u0*x13 - s0*u0*x17 + 2*s0*u0^(2:ℕ)*x13 - 2*s0*u0^(3:ℕ)*x13*x17 + 3*s1*u0*x13 + 2*s1*u0^(2:ℕ)*x13 - 2*s1*u0^(2:ℕ)*x13*x17 - 2*s1*u0^(3:ℕ)*x13*x17 + s1*x13 + s2*u0*x13 - s2*u0*x17 + 2*s2*u0^(2:ℕ)*x13 - 2*s2*u0^(3:ℕ)*x13*x17 := by linear_combination ey4 + h14 + h23
  have h25 : (0:ℝ) < x4 := by linear_combination -ex4
  have h26 : (0:ℝ) < u0 := by linear_combination h6
  have h27 : (0:ℝ) < x10 := by linear_combination -ex10
  have h28 : (0:ℝ) < x11 := by linear_combination (mul_pos h26 h27) - ex11
  have h29 : (0:ℝ) < x12 := by linear_combination h25 + h28 - ex12
  have h30 : (0:ℝ) < 1 + 3*u0 := by linear_combination h29 + h13
  have h31 : (1 + 3*u0)*x13 = 1 := by linear_combination (rcp_rel ex13 h29.ne') + (-x13)*h13
  have h32 : (0:ℝ) < x5 := by linear_combination h26 + h25 - ex5
  have h33 : (0:ℝ) < 1 + u0 := by linear_combination h32 + h8
  have h34 : (1 + u0)*x17 = 1 := by linear_combination (rcp_rel ex17 h32.ne') + (-x17)*h8
  have h35 : 1 + u0 - 4*u0*x13 - 3*u0^(2:ℕ)*x13 - x13 = 0 := zero_of_mul (pow_pos h30 1).ne' (by linear_combination ((-1 - 4*u0 - 3*u0^(2:ℕ))*(1 + 3*u0)^(0:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ)))*h31)
  have h36 : 1 - 3*u0*x13 - 2*u0^(2:ℕ)*x13 + 2*u0^(2:ℕ)*x13*x17 + 2*u0^(3:ℕ)*x13*x17 - x13 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination h35 + ((2*u0^(2:ℕ)*x13 + 2*u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h34)
  have h37 : -u0 + u0*x13 + 3*u0^(2:ℕ)*x13 = 0 := zero_of_mul (pow_pos h30 1).ne' (by linear_combination ((u0 + 3*u0^(2:ℕ))*(1 + 3*u0)^(0:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ)))*h31)
  have h38 : u0*x13 - u0*x17 + 2*u0^(2:ℕ)*x13 - 2*u0^(3:ℕ)*x13*x17 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination h37 + ((-u0 - 2*u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h34)
  have h39 : s0*u0*x13 - s0*u0*x17 + 2*s0*u0^(2:ℕ)*x13 - 2*s0*u0^(3:ℕ)*x13*x17 - s1 + 3*s1*u0*x13 + 2*s1*u0^(2:ℕ)*x13 - 2*s1*u0^(2:ℕ)*x13*x17 - 2*s1*u0^(3:ℕ)*x13*x17 + s1*x13 + s2*u0*x13 - s2*u0*x17 + 2*s2*u0^(2:ℕ)*x13 - 2*s2*u0^(3:ℕ)*x13*x17 = 0 := by linear_combination (-s1)*h36 + (s0 + s2)*h38
  have h40 : y4 = s1 := by linear_combination h24 + h39
  exact h40

/-- middle cell balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 1) + ((u 0) * (((n 1) - (n 2)) - ((n 0) - (n 1))))) = (s 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) _ _ _ _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 2) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 6 10 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 4 11) rfl rfl) (Graph.row wf s u 9 13 (.una .rcp 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .add 0 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 5) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 2 15) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 17 19) rfl rfl) (Graph.row wf s u 17 21 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 6 ⟨.ge, 3, 21⟩ rfl) rfl rfl rfl rfl rfl

theorem core2 (s0 s1 s2 u0 x4 x5 x6 x7 x8 x9 x13 x14 x15 x17 x19 x20 x21 y0 y1 y2 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = (u0 + x4))
    (ex6 : x6 = (s1 * x5))
    (ex7 : x7 = (s0 + s2))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (x6 + x8))
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = (u0 * x14))
    (ex17 : x17 = x5⁻¹)
    (ex19 : x19 = (s2 + x15))
    (ex20 : x20 = (x17 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g6 : x21 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x14 - x20))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (x20 - y1))
    : y2 = s2 := by
  have h6 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g6 - ex21
  have h8 : x5 = 1 + u0 := by linear_combination ex5 + ex4
  have h9 : x6 = s1 + s1*u0 := by linear_combination ex6 + (s1)*h8
  have h10 : x8 = s0*u0 + s2*u0 := by linear_combination ex8 + (u0)*ex7
  have h11 : x9 = s0*u0 + s1 + s1*u0 + s2*u0 := by linear_combination ex9 + h9 + h10
  have h14 : x14 = s0*u0*x13 + s1*u0*x13 + s1*x13 + s2*u0*x13 := by linear_combination ex14 + (x13)*h11
  have h15 : x15 = s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13 := by linear_combination ex15 + (u0)*h14
  have h16 : x19 = s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2 + s2*u0^(2:ℕ)*x13 := by linear_combination ex19 + h15
  have h17 : x20 = s0*u0^(2:ℕ)*x13*x17 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*u0^(2:ℕ)*x13*x17 + s2*x17 := by linear_combination ex20 + (x17)*h16
  have h18 : y0 = s0*u0*x13 - s0*u0^(2:ℕ)*x13*x17 + s1*u0*x13 - s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 + s1*x13 + s2*u0*x13 - s2*u0^(2:ℕ)*x13*x17 - s2*x17 := by linear_combination ey0 + h14 - h17
  have h19 : y1 = s0*u0^(2:ℕ)*x13 - s0*u0^(3:ℕ)*x13*x17 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 - s1*u0^(2:ℕ)*x13*x17 - s1*u0^(3:ℕ)*x13*x17 - s2*u0*x17 + s2*u0^(2:ℕ)*x13 - s2*u0^(3:ℕ)*x13*x17 := by linear_combination ey1 + (u0)*h18
  have h20 : y2 = -s0*u0^(2:ℕ)*x13 + s0*u0^(2:ℕ)*x13*x17 + s0*u0^(3:ℕ)*x13*x17 - s1*u0*x13 + s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13 + 2*s1*u0^(2:ℕ)*x13*x17 + s1*u0^(3:ℕ)*x13*x17 + s2*u0*x17 - s2*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13*x17 + s2*u0^(3:ℕ)*x13*x17 + s2*x17 := by linear_combination ey2 + h17 - h19
  have h21 : (0:ℝ) < x4 := by linear_combination -ex4
  have h22 : (0:ℝ) < u0 := by linear_combination h6
  have h28 : (0:ℝ) < x5 := by linear_combination h22 + h21 - ex5
  have h29 : (0:ℝ) < 1 + u0 := by linear_combination h28 + h8
  have h30 : (1 + u0)*x17 = 1 := by linear_combination (rcp_rel ex17 h28.ne') + (-x17)*h8
  have h31 : 1 - u0*x17 + u0^(2:ℕ)*x13 - u0^(2:ℕ)*x13*x17 - u0^(3:ℕ)*x13*x17 - x17 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination ((-1 - u0 - u0^(2:ℕ)*x13 - u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h30)
  have h32 : u0*x13 - u0*x13*x17 + u0^(2:ℕ)*x13 - 2*u0^(2:ℕ)*x13*x17 - u0^(3:ℕ)*x13*x17 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination ((-u0*x13 - 2*u0^(2:ℕ)*x13 - u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h30)
  have h33 : u0^(2:ℕ)*x13 - u0^(2:ℕ)*x13*x17 - u0^(3:ℕ)*x13*x17 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination ((-u0^(2:ℕ)*x13 - u0^(3:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h30)
  have h34 : -s0*u0^(2:ℕ)*x13 + s0*u0^(2:ℕ)*x13*x17 + s0*u0^(3:ℕ)*x13*x17 - s1*u0*x13 + s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13 + 2*s1*u0^(2:ℕ)*x13*x17 + s1*u0^(3:ℕ)*x13*x17 - s2 + s2*u0*x17 - s2*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13*x17 + s2*u0^(3:ℕ)*x13*x17 + s2*x17 = 0 := by linear_combination (-s2)*h31 + (-s1)*h32 + (-s0)*h33
  have h35 : y2 = s2 := by linear_combination h20 + h34
  exact h35

/-- right cell balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 2) - ((u 0) * ((n 1) - (n 2)))) = (s 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) _ _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 2) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 5) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 2 15) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 17 19) rfl rfl) (Graph.row wf s u 17 21 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 6 ⟨.ge, 3, 21⟩ rfl) rfl rfl rfl

theorem core3 (s0 s1 s2 u0 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = (u0 + x4))
    (ex6 : x6 = (s1 * x5))
    (ex7 : x7 = (s0 + s2))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (x6 + x8))
    (ex10 : x10 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (x4 + x11))
    (ex13 : x13 = x12⁻¹)
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = (u0 * x14))
    (ex16 : x16 = (s0 + x15))
    (ex17 : x17 = x5⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex19 : x19 = (s2 + x15))
    (ex20 : x20 = (x17 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g6 : x21 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x18 + x14))
    (ey1 : y1 = (x20 + y0))
    (ey2 : y2 = (s0 + s1))
    (ey3 : y3 = (s2 + y2))
    : y1 = y3 := by
  have h6 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g6 - ex21
  have h8 : x5 = 1 + u0 := by linear_combination ex5 + ex4
  have h9 : x6 = s1 + s1*u0 := by linear_combination ex6 + (s1)*h8
  have h10 : x8 = s0*u0 + s2*u0 := by linear_combination ex8 + (u0)*ex7
  have h11 : x9 = s0*u0 + s1 + s1*u0 + s2*u0 := by linear_combination ex9 + h9 + h10
  have h12 : x11 = 3*u0 := by linear_combination ex11 + (u0)*ex10
  have h13 : x12 = 1 + 3*u0 := by linear_combination ex12 + ex4 + h12
  have h14 : x14 = s0*u0*x13 + s1*u0*x13 + s1*x13 + s2*u0*x13 := by linear_combination ex14 + (x13)*h11
  have h15 : x15 = s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13 := by linear_combination ex15 + (u0)*h14
  have h16 : x16 = s0 + s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2*u0^(2:ℕ)*x13 := by linear_combination ex16 + h15
  have h17 : x18 = s0*u0^(2:ℕ)*x13*x17 + s0*x17 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*u0^(2:ℕ)*x13*x17 := by linear_combination ex18 + (x17)*h16
  have h18 : x19 = s0*u0^(2:ℕ)*x13 + s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2 + s2*u0^(2:ℕ)*x13 := by linear_combination ex19 + h15
  have h19 : x20 = s0*u0^(2:ℕ)*x13*x17 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*u0^(2:ℕ)*x13*x17 + s2*x17 := by linear_combination ex20 + (x17)*h18
  have h20 : y0 = s0*u0*x13 + s0*u0^(2:ℕ)*x13*x17 + s0*x17 + s1*u0*x13 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s1*x13 + s2*u0*x13 + s2*u0^(2:ℕ)*x13*x17 := by linear_combination ey0 + h17 + h14
  have h21 : y1 = s0*u0*x13 + 2*s0*u0^(2:ℕ)*x13*x17 + s0*x17 + s1*u0*x13 + 2*s1*u0*x13*x17 + 2*s1*u0^(2:ℕ)*x13*x17 + s1*x13 + s2*u0*x13 + 2*s2*u0^(2:ℕ)*x13*x17 + s2*x17 := by linear_combination ey1 + h19 + h20
  have h22 : y3 = s0 + s1 + s2 := by linear_combination ey3 + ey2
  have h23 : (0:ℝ) < x4 := by linear_combination -ex4
  have h24 : (0:ℝ) < u0 := by linear_combination h6
  have h25 : (0:ℝ) < x10 := by linear_combination -ex10
  have h26 : (0:ℝ) < x11 := by linear_combination (mul_pos h24 h25) - ex11
  have h27 : (0:ℝ) < x12 := by linear_combination h23 + h26 - ex12
  have h28 : (0:ℝ) < 1 + 3*u0 := by linear_combination h27 + h13
  have h29 : (1 + 3*u0)*x13 = 1 := by linear_combination (rcp_rel ex13 h27.ne') + (-x13)*h13
  have h30 : (0:ℝ) < x5 := by linear_combination h24 + h23 - ex5
  have h31 : (0:ℝ) < 1 + u0 := by linear_combination h30 + h8
  have h32 : (1 + u0)*x17 = 1 := by linear_combination (rcp_rel ex17 h30.ne') + (-x17)*h8
  have h33 : u0 - u0*x13 - 3*u0^(2:ℕ)*x13 = 0 := zero_of_mul (pow_pos h28 1).ne' (by linear_combination ((-u0 - 3*u0^(2:ℕ))*(1 + 3*u0)^(0:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ)))*h29)
  have h34 : 1 - u0*x13 - 2*u0^(2:ℕ)*x13*x17 - x17 = 0 := zero_of_mul (pow_pos h31 1).ne' (by linear_combination h33 + ((-1 - 2*u0^(2:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h32)
  have h35 : 1 + u0 - 4*u0*x13 - 3*u0^(2:ℕ)*x13 - x13 = 0 := zero_of_mul (pow_pos h28 1).ne' (by linear_combination ((-1 - 4*u0 - 3*u0^(2:ℕ))*(1 + 3*u0)^(0:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ)))*h29)
  have h36 : 1 - u0*x13 - 2*u0*x13*x17 - 2*u0^(2:ℕ)*x13*x17 - x13 = 0 := zero_of_mul (pow_pos h31 1).ne' (by linear_combination h35 + ((-2*u0*x13 - 2*u0^(2:ℕ)*x13)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h32)
  have h37 : -s0 + s0*u0*x13 + 2*s0*u0^(2:ℕ)*x13*x17 + s0*x17 - s1 + s1*u0*x13 + 2*s1*u0*x13*x17 + 2*s1*u0^(2:ℕ)*x13*x17 + s1*x13 - s2 + s2*u0*x13 + 2*s2*u0^(2:ℕ)*x13*x17 + s2*x17 = 0 := by linear_combination (-s0 - s2)*h34 + (-s1)*h36
  have h38 : y1 = y3 := by linear_combination h21 - h22 + h37
  exact h38

/-- total heat is conserved -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 2) + ((n 0) + (n 1))) = ((s 2) + ((s 0) + (s 1)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) _ _ _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 2) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 6 10 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 4 11) rfl rfl) (Graph.row wf s u 9 13 (.una .rcp 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .add 0 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 5) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 2 15) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 17 19) rfl rfl) (Graph.row wf s u 17 21 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 6 ⟨.ge, 3, 21⟩ rfl) rfl rfl rfl rfl

theorem core4 (s0 s1 s2 u0 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = (u0 + x4))
    (ex6 : x6 = (s1 * x5))
    (ex7 : x7 = (s0 + s2))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (x6 + x8))
    (ex10 : x10 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (x4 + x11))
    (ex13 : x13 = x12⁻¹)
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = (u0 * x14))
    (ex16 : x16 = (s0 + x15))
    (ex17 : x17 = x5⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex19 : x19 = (s2 + x15))
    (ex20 : x20 = (x17 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g6 : x21 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 * s0))
    (ey1 : y1 = (s1 * s1))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s2 * s2))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x18 * x18))
    (ey6 : y6 = (x14 * x14))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (x20 * x20))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y4 - y9))
    (ey11 : y11 = (x18 - x14))
    (ey12 : y12 = (x14 - x20))
    (ey13 : y13 = (s0 - x18))
    (ey14 : y14 = (y13 * y13))
    (ey15 : y15 = (s1 - x14))
    (ey16 : y16 = (y15 * y15))
    (ey17 : y17 = (y14 + y16))
    (ey18 : y18 = (s2 - x20))
    (ey19 : y19 = (y18 * y18))
    (ey20 : y20 = (y17 + y19))
    (ey21 : y21 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey22 : y22 = (u0 * y21))
    (ey23 : y23 = (y11 * y11))
    (ey24 : y24 = (y12 * y12))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y22 * y25))
    (ey27 : y27 = (y20 + y26))
    : y10 = y27 := by
  have h6 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g6 - ex21
  have h8 : x5 = 1 + u0 := by linear_combination ex5 + ex4
  have h9 : x6 = s1 + s1*u0 := by linear_combination ex6 + (s1)*h8
  have h12 : x11 = 3*u0 := by linear_combination ex11 + (u0)*ex10
  have h13 : x12 = 1 + 3*u0 := by linear_combination ex12 + ex4 + h12
  have h37 : y22 = 2*u0 := by linear_combination ey22 + (u0)*ey21
  have h44 : s0 = -s2 + x7 := by linear_combination -ex7
  have h45 : y0 = -2*s2*x7 + s2^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey0 + (s0)*h44 + (-s2 + x7)*h44
  have h46 : y2 = s1^(2:ℕ) - 2*s2*x7 + s2^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey2 + h45 + ey1
  have h47 : y4 = s1^(2:ℕ) - 2*s2*x7 + 2*s2^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey4 + h46 + ey3
  have h48 : x9 = s1 + s1*u0 + u0*x7 := by linear_combination ex9 + h9 + ex8
  have h49 : x14 = s1*u0*x13 + s1*x13 + u0*x13*x7 := by linear_combination ex14 + (x13)*h48
  have h50 : x15 = s1*u0*x13 + s1*u0^(2:ℕ)*x13 + u0^(2:ℕ)*x13*x7 := by linear_combination ex15 + (u0)*h49
  have h51 : x16 = s1*u0*x13 + s1*u0^(2:ℕ)*x13 - s2 + u0^(2:ℕ)*x13*x7 + x7 := by linear_combination ex16 + h44 + h50
  have h52 : x18 = s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 - s2*x17 + u0^(2:ℕ)*x13*x17*x7 + x17*x7 := by linear_combination ex18 + (x17)*h51
  have h53 : y5 = -2*s1*s2*u0*x13*x17^(2:ℕ) - 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) + 2*s1*u0*x13*x17^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 - 2*s2*x17^(2:ℕ)*x7 + s2^(2:ℕ)*x17^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey5 + (x18)*h52 + (s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 - s2*x17 + u0^(2:ℕ)*x13*x17*x7 + x17*x7)*h52
  have h54 : y6 = 2*s1*u0*x13^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) + s1^(2:ℕ)*x13^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey6 + (x14)*h49 + (s1*u0*x13 + s1*x13 + u0*x13*x7)*h49
  have h55 : y7 = -2*s1*s2*u0*x13*x17^(2:ℕ) - 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) + 2*s1*u0*x13*x17^(2:ℕ)*x7 + 2*s1*u0*x13^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*x13^(2:ℕ) - 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 - 2*s2*x17^(2:ℕ)*x7 + s2^(2:ℕ)*x17^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey7 + h53 + h54
  have h56 : x19 = s1*u0*x13 + s1*u0^(2:ℕ)*x13 + s2 + u0^(2:ℕ)*x13*x7 := by linear_combination ex19 + h50
  have h57 : x20 = s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*x17 + u0^(2:ℕ)*x13*x17*x7 := by linear_combination ex20 + (x17)*h56
  have h58 : y8 = 2*s1*s2*u0*x13*x17^(2:ℕ) + 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + s2^(2:ℕ)*x17^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey8 + (x20)*h57 + (s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 + s2*x17 + u0^(2:ℕ)*x13*x17*x7)*h57
  have h59 : y9 = 2*s1*u0*x13*x17^(2:ℕ)*x7 + 2*s1*u0*x13^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + 4*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 4*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) + 2*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*x13^(2:ℕ) - 2*s2*x17^(2:ℕ)*x7 + 2*s2^(2:ℕ)*x17^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) + 2*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey9 + h55 + h58
  have h60 : y10 = -2*s1*u0*x13*x17^(2:ℕ)*x7 - 2*s1*u0*x13^(2:ℕ)*x7 - 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 - 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 - 4*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 - 4*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ) - 2*s1^(2:ℕ)*u0*x13^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) - 2*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - s1^(2:ℕ)*x13^(2:ℕ) + 2*s2*x17^(2:ℕ)*x7 - 2*s2*x7 + 2*s2^(2:ℕ) - 2*s2^(2:ℕ)*x17^(2:ℕ) - 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) - u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) - 2*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) - x17^(2:ℕ)*x7^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey10 + h47 - h59
  have h61 : y13 = -s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 - s2 + s2*x17 - u0^(2:ℕ)*x13*x17*x7 - x17*x7 + x7 := by linear_combination ey13 + h44 - h52
  have h62 : y14 = 2*s1*s2*u0*x13*x17 - 2*s1*s2*u0*x13*x17^(2:ℕ) + 2*s1*s2*u0^(2:ℕ)*x13*x17 - 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) - 2*s1*u0*x13*x17*x7 + 2*s1*u0*x13*x17^(2:ℕ)*x7 - 2*s1*u0^(2:ℕ)*x13*x17*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s2*u0^(2:ℕ)*x13*x17*x7 - 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 4*s2*x17*x7 - 2*s2*x17^(2:ℕ)*x7 - 2*s2*x7 + s2^(2:ℕ) - 2*s2^(2:ℕ)*x17 + s2^(2:ℕ)*x17^(2:ℕ) - 2*u0^(2:ℕ)*x13*x17*x7^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) - 2*x17*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey14 + (y13)*h61 + (-s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 - s2 + s2*x17 - u0^(2:ℕ)*x13*x17*x7 - x17*x7 + x7)*h61
  have h63 : y15 = s1 - s1*u0*x13 - s1*x13 - u0*x13*x7 := by linear_combination ey15 - h49
  have h64 : y16 = -2*s1*u0*x13*x7 + 2*s1*u0*x13^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + s1^(2:ℕ) - 2*s1^(2:ℕ)*u0*x13 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) - 2*s1^(2:ℕ)*x13 + s1^(2:ℕ)*x13^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey16 + (y15)*h63 + (s1 - s1*u0*x13 - s1*x13 - u0*x13*x7)*h63
  have h65 : y17 = 2*s1*s2*u0*x13*x17 - 2*s1*s2*u0*x13*x17^(2:ℕ) + 2*s1*s2*u0^(2:ℕ)*x13*x17 - 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) - 2*s1*u0*x13*x17*x7 + 2*s1*u0*x13*x17^(2:ℕ)*x7 - 2*s1*u0*x13*x7 + 2*s1*u0*x13^(2:ℕ)*x7 - 2*s1*u0^(2:ℕ)*x13*x17*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ) - 2*s1^(2:ℕ)*u0*x13 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s1^(2:ℕ)*x13 + s1^(2:ℕ)*x13^(2:ℕ) + 2*s2*u0^(2:ℕ)*x13*x17*x7 - 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 4*s2*x17*x7 - 2*s2*x17^(2:ℕ)*x7 - 2*s2*x7 + s2^(2:ℕ) - 2*s2^(2:ℕ)*x17 + s2^(2:ℕ)*x17^(2:ℕ) - 2*u0^(2:ℕ)*x13*x17*x7^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) - 2*x17*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey17 + h62 + h64
  have h66 : y18 = -s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 + s2 - s2*x17 - u0^(2:ℕ)*x13*x17*x7 := by linear_combination ey18 - h57
  have h67 : y19 = -2*s1*s2*u0*x13*x17 + 2*s1*s2*u0*x13*x17^(2:ℕ) - 2*s1*s2*u0^(2:ℕ)*x13*x17 + 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s2*u0^(2:ℕ)*x13*x17*x7 + 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + s2^(2:ℕ) - 2*s2^(2:ℕ)*x17 + s2^(2:ℕ)*x17^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey19 + (y18)*h66 + (-s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 + s2 - s2*x17 - u0^(2:ℕ)*x13*x17*x7)*h66
  have h68 : y20 = -2*s1*u0*x13*x17*x7 + 2*s1*u0*x13*x17^(2:ℕ)*x7 - 2*s1*u0*x13*x7 + 2*s1*u0*x13^(2:ℕ)*x7 - 2*s1*u0^(2:ℕ)*x13*x17*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + 4*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 4*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ) - 2*s1^(2:ℕ)*u0*x13 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) + 2*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s1^(2:ℕ)*x13 + s1^(2:ℕ)*x13^(2:ℕ) + 4*s2*x17*x7 - 2*s2*x17^(2:ℕ)*x7 - 2*s2*x7 + 2*s2^(2:ℕ) - 4*s2^(2:ℕ)*x17 + 2*s2^(2:ℕ)*x17^(2:ℕ) - 2*u0^(2:ℕ)*x13*x17*x7^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) + 2*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) - 2*x17*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey20 + h65 + h67
  have h69 : y11 = -s1*u0*x13 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 - s1*x13 - s2*x17 - u0*x13*x7 + u0^(2:ℕ)*x13*x17*x7 + x17*x7 := by linear_combination ey11 + h52 - h49
  have h70 : y23 = 2*s1*s2*u0*x13*x17 - 2*s1*s2*u0*x13*x17^(2:ℕ) - 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) + 2*s1*s2*x13*x17 - 2*s1*u0*x13*x17*x7 + 2*s1*u0*x13*x17^(2:ℕ)*x7 + 2*s1*u0*x13^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 - 4*s1*u0^(2:ℕ)*x13^(2:ℕ)*x17*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 - 4*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7 + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 - 2*s1*x13*x17*x7 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) - 2*s1^(2:ℕ)*u0*x13^(2:ℕ)*x17 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) - 4*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17 + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*x13^(2:ℕ) + 2*s2*u0*x13*x17*x7 - 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 - 2*s2*x17^(2:ℕ)*x7 + s2^(2:ℕ)*x17^(2:ℕ) - 2*u0*x13*x17*x7^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) - 2*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey23 + (y11)*h69 + (-s1*u0*x13 + s1*u0*x13*x17 + s1*u0^(2:ℕ)*x13*x17 - s1*x13 - s2*x17 - u0*x13*x7 + u0^(2:ℕ)*x13*x17*x7 + x17*x7)*h69
  have h71 : y12 = s1*u0*x13 - s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 + s1*x13 - s2*x17 + u0*x13*x7 - u0^(2:ℕ)*x13*x17*x7 := by linear_combination ey12 + h49 - h57
  have h72 : y24 = -2*s1*s2*u0*x13*x17 + 2*s1*s2*u0*x13*x17^(2:ℕ) + 2*s1*s2*u0^(2:ℕ)*x13*x17^(2:ℕ) - 2*s1*s2*x13*x17 + 2*s1*u0*x13^(2:ℕ)*x7 - 4*s1*u0^(2:ℕ)*x13^(2:ℕ)*x17*x7 + 2*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 - 4*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7 + 2*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1^(2:ℕ)*u0*x13^(2:ℕ) - 2*s1^(2:ℕ)*u0*x13^(2:ℕ)*x17 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) - 4*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17 + s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17 + 2*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + s1^(2:ℕ)*x13^(2:ℕ) - 2*s2*u0*x13*x17*x7 + 2*s2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + s2^(2:ℕ)*x17^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) - 2*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7^(2:ℕ) + u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey24 + (y12)*h71 + (s1*u0*x13 - s1*u0*x13*x17 - s1*u0^(2:ℕ)*x13*x17 + s1*x13 - s2*x17 + u0*x13*x7 - u0^(2:ℕ)*x13*x17*x7)*h71
  have h73 : y25 = -2*s1*u0*x13*x17*x7 + 2*s1*u0*x13*x17^(2:ℕ)*x7 + 4*s1*u0*x13^(2:ℕ)*x7 + 2*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 - 8*s1*u0^(2:ℕ)*x13^(2:ℕ)*x17*x7 + 4*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 - 8*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7 + 4*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 4*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 - 2*s1*x13*x17*x7 + 4*s1^(2:ℕ)*u0*x13^(2:ℕ) - 4*s1^(2:ℕ)*u0*x13^(2:ℕ)*x17 + 2*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) - 8*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17 + 2*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17 + 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*x13^(2:ℕ) - 2*s2*x17^(2:ℕ)*x7 + 2*s2^(2:ℕ)*x17^(2:ℕ) - 2*u0*x13*x17*x7^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + 2*u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) - 4*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7^(2:ℕ) + 2*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey25 + h70 + h72
  have h74 : y26 = -4*s1*u0*x13*x17*x7 - 4*s1*u0^(2:ℕ)*x13*x17*x7 + 4*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 8*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + 4*s1*u0^(3:ℕ)*x13*x17^(2:ℕ)*x7 - 16*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7 + 8*s1*u0^(3:ℕ)*x13^(2:ℕ)*x7 - 16*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17*x7 + 8*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 8*s1*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 4*s1^(2:ℕ)*u0*x13^(2:ℕ) + 8*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) - 8*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17 + 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ) - 16*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17 + 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 8*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17 + 8*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 4*s1^(2:ℕ)*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 4*s2*u0*x17^(2:ℕ)*x7 + 4*s2^(2:ℕ)*u0*x17^(2:ℕ) + 2*u0*x17^(2:ℕ)*x7^(2:ℕ) - 4*u0^(2:ℕ)*x13*x17*x7^(2:ℕ) + 4*u0^(3:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + 4*u0^(3:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) - 8*u0^(4:ℕ)*x13^(2:ℕ)*x17*x7^(2:ℕ) + 4*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) := by linear_combination ey26 + (y25)*h37 + (2*u0)*h73
  have h75 : y27 = -6*s1*u0*x13*x17*x7 + 2*s1*u0*x13*x17^(2:ℕ)*x7 - 2*s1*u0*x13*x7 + 2*s1*u0*x13^(2:ℕ)*x7 - 6*s1*u0^(2:ℕ)*x13*x17*x7 + 6*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 + 10*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 + 4*s1*u0^(3:ℕ)*x13*x17^(2:ℕ)*x7 - 16*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7 + 4*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 8*s1*u0^(3:ℕ)*x13^(2:ℕ)*x7 - 16*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17*x7 + 12*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 8*s1*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + s1^(2:ℕ) - 2*s1^(2:ℕ)*u0*x13 + 6*s1^(2:ℕ)*u0*x13^(2:ℕ) + 9*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) - 8*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17 + 2*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ) - 16*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17 + 8*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 8*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17 + 10*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 4*s1^(2:ℕ)*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*s1^(2:ℕ)*x13 + s1^(2:ℕ)*x13^(2:ℕ) - 4*s2*u0*x17^(2:ℕ)*x7 + 4*s2*x17*x7 - 2*s2*x17^(2:ℕ)*x7 - 2*s2*x7 + 2*s2^(2:ℕ) + 4*s2^(2:ℕ)*u0*x17^(2:ℕ) - 4*s2^(2:ℕ)*x17 + 2*s2^(2:ℕ)*x17^(2:ℕ) + 2*u0*x17^(2:ℕ)*x7^(2:ℕ) - 6*u0^(2:ℕ)*x13*x17*x7^(2:ℕ) + 2*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) + 4*u0^(3:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) + 4*u0^(3:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) - 8*u0^(4:ℕ)*x13^(2:ℕ)*x17*x7^(2:ℕ) + 2*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) + 4*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) - 2*x17*x7^(2:ℕ) + x17^(2:ℕ)*x7^(2:ℕ) + x7^(2:ℕ) := by linear_combination ey27 + h68 + h74
  have h76 : (0:ℝ) < x4 := by linear_combination -ex4
  have h77 : (0:ℝ) < u0 := by linear_combination h6
  have h78 : (0:ℝ) < x10 := by linear_combination -ex10
  have h79 : (0:ℝ) < x11 := by linear_combination (mul_pos h77 h78) - ex11
  have h80 : (0:ℝ) < x12 := by linear_combination h76 + h79 - ex12
  have h81 : (0:ℝ) < 1 + 3*u0 := by linear_combination h80 + h13
  have h82 : (1 + 3*u0)*x13 = 1 := by linear_combination (rcp_rel ex13 h80.ne') + (-x13)*h13
  have h83 : (0:ℝ) < x5 := by linear_combination h77 + h76 - ex5
  have h84 : (0:ℝ) < 1 + u0 := by linear_combination h83 + h8
  have h85 : (1 + u0)*x17 = 1 := by linear_combination (rcp_rel ex17 h83.ne') + (-x17)*h8
  have h86 : -u0^(2:ℕ)*x13 + u0^(2:ℕ)*x13^(2:ℕ) - u0^(3:ℕ)*x13 + 4*u0^(3:ℕ)*x13^(2:ℕ) + 3*u0^(4:ℕ)*x13^(2:ℕ) = 0 := zero_of_mul (pow_pos h81 2).ne' (by linear_combination ((-u0^(2:ℕ) - u0^(3:ℕ))*(1 + 3*u0)^(1:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ)) + (u0^(2:ℕ) + 4*u0^(3:ℕ) + 3*u0^(4:ℕ))*(1 + 3*u0)^(0:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ) + ((1 + 3*u0)*x13)^(1:ℕ)))*h82)
  have h87 : u0*x17^(2:ℕ) - 3*u0^(2:ℕ)*x13*x17 + 2*u0^(2:ℕ)*x13*x17^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ) + 2*u0^(3:ℕ)*x13*x17^(2:ℕ) + 2*u0^(3:ℕ)*x13^(2:ℕ) - 4*u0^(4:ℕ)*x13^(2:ℕ)*x17 + 2*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - x17 + x17^(2:ℕ) = 0 := zero_of_mul (pow_pos h84 2).ne' (by linear_combination h86 + ((1 + u0 + 2*u0^(2:ℕ)*x13 + 2*u0^(3:ℕ)*x13 + 2*u0^(4:ℕ)*x13^(2:ℕ) + 2*u0^(5:ℕ)*x13^(2:ℕ))*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ) + ((1 + u0)*x17)^(1:ℕ)) + (-1 - 3*u0^(2:ℕ)*x13 - 4*u0^(4:ℕ)*x13^(2:ℕ))*(1 + u0)^(1:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h85)
  have h88 : u0*x17^(2:ℕ) - x17 + x17^(2:ℕ) = 0 := zero_of_mul (pow_pos h84 2).ne' (by linear_combination ((1 + u0)*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ) + ((1 + u0)*x17)^(1:ℕ)) + (-1)*(1 + u0)^(1:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h85)
  have h89 : 2*u0*x13 - 2*u0*x13^(2:ℕ) + 4*u0^(2:ℕ)*x13 - 10*u0^(2:ℕ)*x13^(2:ℕ) + 2*u0^(3:ℕ)*x13 - 14*u0^(3:ℕ)*x13^(2:ℕ) - 6*u0^(4:ℕ)*x13^(2:ℕ) = 0 := zero_of_mul (pow_pos h81 2).ne' (by linear_combination ((2*u0 + 4*u0^(2:ℕ) + 2*u0^(3:ℕ))*(1 + 3*u0)^(1:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ)) + (-2*u0 - 10*u0^(2:ℕ) - 14*u0^(3:ℕ) - 6*u0^(4:ℕ))*(1 + 3*u0)^(0:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ) + ((1 + 3*u0)*x13)^(1:ℕ)))*h82)
  have h90 : u0*x13 + 3*u0*x13*x17 - 2*u0*x13*x17^(2:ℕ) - 2*u0*x13^(2:ℕ) + 3*u0^(2:ℕ)*x13*x17 - 4*u0^(2:ℕ)*x13*x17^(2:ℕ) - 6*u0^(2:ℕ)*x13^(2:ℕ) - 2*u0^(3:ℕ)*x13*x17^(2:ℕ) - 4*u0^(3:ℕ)*x13^(2:ℕ) + 8*u0^(3:ℕ)*x13^(2:ℕ)*x17 - 4*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 8*u0^(4:ℕ)*x13^(2:ℕ)*x17 - 8*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 4*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) = 0 := zero_of_mul (pow_pos h84 2).ne' (by linear_combination h89 + ((-2*u0*x13 - 4*u0^(2:ℕ)*x13 - 2*u0^(3:ℕ)*x13 - 4*u0^(3:ℕ)*x13^(2:ℕ) - 8*u0^(4:ℕ)*x13^(2:ℕ) - 4*u0^(5:ℕ)*x13^(2:ℕ))*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ) + ((1 + u0)*x17)^(1:ℕ)) + (3*u0*x13 + 3*u0^(2:ℕ)*x13 + 8*u0^(3:ℕ)*x13^(2:ℕ) + 8*u0^(4:ℕ)*x13^(2:ℕ))*(1 + u0)^(1:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h85)
  have h91 : 3*u0*x13 - 6*u0*x13^(2:ℕ) + 3*u0^(2:ℕ)*x13 - 12*u0^(2:ℕ)*x13^(2:ℕ) + u0^(3:ℕ)*x13 - 10*u0^(3:ℕ)*x13^(2:ℕ) - 3*u0^(4:ℕ)*x13^(2:ℕ) + x13 - x13^(2:ℕ) = 0 := zero_of_mul (pow_pos h81 2).ne' (by linear_combination ((-1 - 6*u0 - 12*u0^(2:ℕ) - 10*u0^(3:ℕ) - 3*u0^(4:ℕ))*(1 + 3*u0)^(0:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ) + ((1 + 3*u0)*x13)^(1:ℕ)) + (1 + 3*u0 + 3*u0^(2:ℕ) + u0^(3:ℕ))*(1 + 3*u0)^(1:ℕ)*(((1 + 3*u0)*x13)^(0:ℕ)))*h82)
  have h92 : u0*x13 - 4*u0*x13^(2:ℕ) - 5*u0^(2:ℕ)*x13^(2:ℕ) + 4*u0^(2:ℕ)*x13^(2:ℕ)*x17 - 2*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*u0^(3:ℕ)*x13^(2:ℕ) + 8*u0^(3:ℕ)*x13^(2:ℕ)*x17 - 6*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 4*u0^(4:ℕ)*x13^(2:ℕ)*x17 - 6*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 2*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + x13 - x13^(2:ℕ) = 0 := zero_of_mul (pow_pos h84 2).ne' (by linear_combination h91 + ((-2*u0^(2:ℕ)*x13^(2:ℕ) - 6*u0^(3:ℕ)*x13^(2:ℕ) - 6*u0^(4:ℕ)*x13^(2:ℕ) - 2*u0^(5:ℕ)*x13^(2:ℕ))*(1 + u0)^(0:ℕ)*(((1 + u0)*x17)^(0:ℕ) + ((1 + u0)*x17)^(1:ℕ)) + (4*u0^(2:ℕ)*x13^(2:ℕ) + 8*u0^(3:ℕ)*x13^(2:ℕ) + 4*u0^(4:ℕ)*x13^(2:ℕ))*(1 + u0)^(1:ℕ)*(((1 + u0)*x17)^(0:ℕ)))*h85)
  have h93 : 6*s1*u0*x13*x17*x7 - 4*s1*u0*x13*x17^(2:ℕ)*x7 + 2*s1*u0*x13*x7 - 4*s1*u0*x13^(2:ℕ)*x7 + 6*s1*u0^(2:ℕ)*x13*x17*x7 - 8*s1*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7 - 12*s1*u0^(2:ℕ)*x13^(2:ℕ)*x7 - 4*s1*u0^(3:ℕ)*x13*x17^(2:ℕ)*x7 + 16*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17*x7 - 8*s1*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 - 8*s1*u0^(3:ℕ)*x13^(2:ℕ)*x7 + 16*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17*x7 - 16*s1*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 - 8*s1*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7 + 2*s1^(2:ℕ)*u0*x13 - 8*s1^(2:ℕ)*u0*x13^(2:ℕ) - 10*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ) + 8*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17 - 4*s1^(2:ℕ)*u0^(2:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 4*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ) + 16*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17 - 12*s1^(2:ℕ)*u0^(3:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 8*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17 - 12*s1^(2:ℕ)*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) - 4*s1^(2:ℕ)*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ) + 2*s1^(2:ℕ)*x13 - 2*s1^(2:ℕ)*x13^(2:ℕ) + 4*s2*u0*x17^(2:ℕ)*x7 - 4*s2*x17*x7 + 4*s2*x17^(2:ℕ)*x7 - 4*s2^(2:ℕ)*u0*x17^(2:ℕ) + 4*s2^(2:ℕ)*x17 - 4*s2^(2:ℕ)*x17^(2:ℕ) - 2*u0*x17^(2:ℕ)*x7^(2:ℕ) + 6*u0^(2:ℕ)*x13*x17*x7^(2:ℕ) - 4*u0^(2:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) - 2*u0^(2:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) - 4*u0^(3:ℕ)*x13*x17^(2:ℕ)*x7^(2:ℕ) - 4*u0^(3:ℕ)*x13^(2:ℕ)*x7^(2:ℕ) + 8*u0^(4:ℕ)*x13^(2:ℕ)*x17*x7^(2:ℕ) - 4*u0^(4:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) - 4*u0^(5:ℕ)*x13^(2:ℕ)*x17^(2:ℕ)*x7^(2:ℕ) + 2*x17*x7^(2:ℕ) - 2*x17^(2:ℕ)*x7^(2:ℕ) = 0 := by linear_combination (-2*x7^(2:ℕ))*h87 + (4*s2*x7 - 4*s2^(2:ℕ))*h88 + (2*s1*x7)*h90 + (2*s1^(2:ℕ))*h92
  have h94 : y10 = y27 := by linear_combination h60 - h75 + h93
  exact h94

/-- squared norm loss -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2))) - ((((n 0) * (n 0)) + ((n 1) * (n 1))) + ((n 2) * (n 2)))) = ((((((s 0) - (n 0)) * ((s 0) - (n 0))) + (((s 1) - (n 1)) * ((s 1) - (n 1)))) + (((s 2) - (n 2)) * ((s 2) - (n 2)))) + (((u 0) * (2:ℝ)) * ((((n 0) - (n 1)) * ((n 0) - (n 1))) + (((n 1) - (n 2)) * ((n 1) - (n 2))))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 0 2) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 6 10 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 4 11) rfl rfl) (Graph.row wf s u 9 13 (.una .rcp 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .add 0 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 5) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 2 15) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 17 19) rfl rfl) (Graph.row wf s u 17 21 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 6 ⟨.ge, 3, 21⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.cut [.fwd 4 18] (3) (633825300114114700748351602688) (.cut [.fwd 5 2, .fwd 8 2, .fwd 11 10] (3) (316912650057057350374175801344) (.cut [.fwd 5 2, .fwd 8 2, .fwd 11 10] (3) (158456325028528675187087900672) (.leaf [.fwd 5 2, .fwd 8 2, .fwd 11 10]) (.leaf [.fwd 5 2, .fwd 8 2, .fwd 11 10])) (.leaf [.fwd 5 2, .fwd 8 2, .fwd 11 10])) (.leaf [.fwd 5 2, .fwd 8 2, .fwd 11 10]))
def gStep : StepCert := ⟨100, gPlan, [(0, 511181, 66), (1, 550503, 67), (2, 511181, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(511181, 66), (550503, 67), (511181, 66)], [], 1, [(511181, 66), (550503, 67), (511181, 66)], []⟩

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
def stepSource : Source := ⟨3, 1, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 3 4,
    .bin .mul 1 5,
    .bin .add 0 2,
    .bin .mul 3 7,
    .bin .add 6 8,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 3 10,
    .bin .add 4 11,
    .una .rcp 12,
    .bin .mul 9 13,
    .bin .mul 3 14,
    .bin .add 0 15,
    .una .rcp 5,
    .bin .mul 16 17,
    .bin .add 2 15,
    .bin .mul 17 19,
    .lit 0x3f50000000000000 (1) 1024],
  [18, 14, 20], [⟨.ge, 0, 4⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 4⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 21⟩, ⟨.le, 3, 4⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
