import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 4, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 2 5,
    .bin .mul 1 3,
    .bin .sub 4 6,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 8 9 10 9,
    .una .rcp 6,
    .bin .mul 11 12,
    .bin .sub 10 11,
    .una .rcp 4,
    .bin .mul 14 15,
    .bin .add 13 16,
    .bin .mul 7 17,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f60000000000000 (1) 512,
    .lit 0x3fc0000000000000 (1) 8],
  [18], [⟨.ge, 1, 5⟩, ⟨.le, 1, 19⟩, ⟨.ge, 2, 20⟩, ⟨.le, 2, 21⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 60, 28, [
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
    .ldF 59 7 0,
    .cvta 10 2,
    .madw 12 1 32 10,
    .ldF 5 12 0,
    .ldF 6 12 8,
    .ldF 7 12 16,
    .ldF 8 12 24,
    .immF 43 4602678819172646912,
    .bin .mul 9 6 43,
    .bin .mul 12 5 7,
    .bin .sub 15 8 9,
    .immF 29 4607182418800017408,
    .immF 22 0,
    .sel .gt 18 15 22 29 22,
    .una .rcp 23 9,
    .bin .mul 25 18 23,
    .bin .sub 28 29 18,
    .una .rcp 31 8,
    .bin .mul 33 28 31,
    .bin .add 36 25 33,
    .bin .mul 39 12 36,
    .bit .ge 15 5 43,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 45 4620693217682128896,
    .bit .le 19 5 45,
    .and32 20 16 19,
    .immF 47 4571153621781053440,
    .bit .ge 23 6 47,
    .and32 24 20 23,
    .immF 49 4598175219545276416,
    .bit .le 27 6 49,
    .and32 28 24 27,
    .immF 51 4562146422526312448,
    .bit .ge 31 7 51,
    .and32 32 28 31,
    .immF 53 4589168020290535424,
    .bit .le 35 7 53,
    .and32 36 32 35,
    .immF 55 4566650022153682944,
    .bit .ge 39 8 55,
    .and32 40 36 39,
    .immF 57 4593671619917905920,
    .bit .le 43 8 57,
    .and32 44 40 43,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0], .next⟩,
  ⟨some 3, true, [
    .and32 58 58 44,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 59 39], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 8 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 59,
    .st32 24 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 6, 7, 8, 0, 0, 11, 12, 13, 14, 15, 16, 17, 18, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(39, (.val 18))], [(58, (.flg true 0)), (44, (.flg false 255)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(59, (.val 0))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x24 y0 y1 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u0 * u2))
    (ex8 : x8 = (u3 - x6))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x9 < x8 → x11 = x10)
    (ex11b : x8 ≤ x9 → x11 = x9)
    (ex12 : x12 = x6⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x10 - x11))
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (x13 + x16))
    (ex18 : x18 = (x7 * x17))
    (ex20 : x20 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex22 : x22 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex24 : x24 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g0 : x5 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x20 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x22 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x24 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u2))
    (ey1 : y1 = (x18 * u3))
    : y0 ≤ y1 := by
  rcases lt_or_ge x9 x8 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g0 - ex5
    have h2 : (0:ℝ) ≤ -1/256 + u1 := by linear_combination g2 - ex20
    have h4 : (0:ℝ) ≤ -1/1024 + u2 := by linear_combination g4 - ex22
    have h8 : x6 = 1/2*u1 := by linear_combination ex6 + (u1)*ex5
    have h9 : x8 = -1/2*u1 + u3 := by linear_combination ex8 - h8
    have h10 : (0:ℝ) < -1/2*u1 + u3 := by linear_combination c0 - ex9 + h9
    have h11 : x11 = 1 := by linear_combination (ex11a c0) + ex10
    have h12 : x13 = x12 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 0 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = 0 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x12 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x12 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : y1 = u0*u2*u3*x12 := by linear_combination ey1 + (u3)*h16
    have h18 : (0:ℝ) < u0 := by linear_combination h0
    have h19 : (0:ℝ) < u2 := by linear_combination h4
    have h21 : (0:ℝ) < u1 := by linear_combination h2
    have h22 : (0:ℝ) < x5 := by linear_combination -ex5
    have h23 : (0:ℝ) < x6 := by linear_combination (mul_pos h21 h22) - ex6
    have h25 : (0:ℝ) < 1/2*u1 := by linear_combination h23 + h8
    have h26 : (1/2*u1)*x12 = 1 := by linear_combination (rcp_rel ex12 h23.ne') + (-x12)*h8
    have h27 : (0:ℝ) ≤ -1/2*u0*u1*u2 + u0*u2*u3 := by linear_combination (mul_nonneg (mul_pos h18 h19).le h10.le)
    have h28 : (0:ℝ) ≤ -u0*u2 + u0*u2*u3*x12 := nonneg_of_mul (pow_pos h25 1) (by linear_combination h27 + (-((u0*u2*u3)*(1/2*u1)^(0:ℕ)*(((1/2*u1)*x12)^(0:ℕ))))*h26)
    have h29 : y0 ≤ y1 := by linear_combination h28 + ey0 - h17
    exact h29
  · have h6 : (0:ℝ) ≤ -1/512 + u3 := by linear_combination g6 - ex24
    have h11 : x11 = 0 := by linear_combination (ex11b c0) + ex9
    have h12 : x13 = 0 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 1 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = x15 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x15 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x15 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : y1 = u0*u2*u3*x15 := by linear_combination ey1 + (u3)*h16
    have h20 : (0:ℝ) < u3 := by linear_combination h6
    have h22 : (u3)*x15 = 1 := by linear_combination (rcp_rel ex15 h20.ne')
    have h23 : (0:ℝ) ≤ 0 := by norm_num
    have h24 : (0:ℝ) ≤ -u0*u2 + u0*u2*u3*x15 := nonneg_of_mul (pow_pos h20 1) (by linear_combination h23 + (-((u0*u2*u3)*(u3)^(0:ℕ)*(((u3)*x15)^(0:ℕ))))*h22)
    have h25 : y0 ≤ y1 := by linear_combination h24 + ey0 - h17
    exact h25

/-- margin covers travel -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((u 0) * (u 2)) ≤ ((n 0) * (u 3))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 20) (g.valR s u 22) (g.valR s u 24) _ _ (Graph.row wf s u 0 5 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 4 6) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 12 (.una .rcp 6) rfl rfl) (Graph.row wf s u 8 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 10 11) rfl rfl) (Graph.row wf s u 10 15 (.una .rcp 4) rfl rfl) (Graph.row wf s u 11 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .add 13 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 15 20 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 17 22 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 19 24 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 0 ⟨.ge, 1, 5⟩ rfl) (h.get 2 ⟨.ge, 2, 20⟩ rfl) (h.get 4 ⟨.ge, 3, 22⟩ rfl) (h.get 6 ⟨.ge, 4, 24⟩ rfl) rfl rfl

theorem core1 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x24 y0 y1 y2 y3 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u0 * u2))
    (ex8 : x8 = (u3 - x6))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x9 < x8 → x11 = x10)
    (ex11b : x8 ≤ x9 → x11 = x9)
    (ex12 : x12 = x6⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x10 - x11))
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (x13 + x16))
    (ex18 : x18 = (x7 * x17))
    (ex20 : x20 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex22 : x22 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex24 : x24 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g0 : x5 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x20 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x22 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x24 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u2))
    (ey1 : y1 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey2 : y2 = (u1 * y1))
    (ey3 : y3 = (x18 * y2))
    : y0 ≤ y3 := by
  rcases lt_or_ge x9 x8 with c0 | c0
  · have h2 : (0:ℝ) ≤ -1/256 + u1 := by linear_combination g2 - ex20
    have h8 : x6 = 1/2*u1 := by linear_combination ex6 + (u1)*ex5
    have h11 : x11 = 1 := by linear_combination (ex11a c0) + ex10
    have h12 : x13 = x12 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 0 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = 0 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x12 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x12 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : y2 = 1/2*u1 := by linear_combination ey2 + (u1)*ey1
    have h18 : y3 = 1/2*u0*u1*u2*x12 := by linear_combination ey3 + (y2)*h16 + (u0*u2*x12)*h17
    have h20 : (0:ℝ) < u1 := by linear_combination h2
    have h22 : (0:ℝ) < x5 := by linear_combination -ex5
    have h23 : (0:ℝ) < x6 := by linear_combination (mul_pos h20 h22) - ex6
    have h25 : (0:ℝ) < 1/2*u1 := by linear_combination h23 + h8
    have h26 : (1/2*u1)*x12 = 1 := by linear_combination (rcp_rel ex12 h23.ne') + (-x12)*h8
    have h27 : (0:ℝ) ≤ 0 := by norm_num
    have h28 : (0:ℝ) ≤ 1/2*u0*u1*u2*x12 - u0*u2 := nonneg_of_mul (pow_pos h25 1) (by linear_combination h27 + (-((1/2*u0*u1*u2)*(1/2*u1)^(0:ℕ)*(((1/2*u1)*x12)^(0:ℕ))))*h26)
    have h29 : y0 ≤ y3 := by linear_combination h28 + ey0 - h18
    exact h29
  · have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g0 - ex5
    have h4 : (0:ℝ) ≤ -1/1024 + u2 := by linear_combination g4 - ex22
    have h6 : (0:ℝ) ≤ -1/512 + u3 := by linear_combination g6 - ex24
    have h8 : x6 = 1/2*u1 := by linear_combination ex6 + (u1)*ex5
    have h9 : x8 = -1/2*u1 + u3 := by linear_combination ex8 - h8
    have h10 : (0:ℝ) ≤ 1/2*u1 - u3 := by linear_combination c0 - h9 + ex9
    have h11 : x11 = 0 := by linear_combination (ex11b c0) + ex9
    have h12 : x13 = 0 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 1 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = x15 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x15 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x15 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : y2 = 1/2*u1 := by linear_combination ey2 + (u1)*ey1
    have h18 : y3 = 1/2*u0*u1*u2*x15 := by linear_combination ey3 + (y2)*h16 + (u0*u2*x15)*h17
    have h19 : (0:ℝ) < u0 := by linear_combination h0
    have h21 : (0:ℝ) < u2 := by linear_combination h4
    have h22 : (0:ℝ) < u3 := by linear_combination h6
    have h24 : (u3)*x15 = 1 := by linear_combination (rcp_rel ex15 h22.ne')
    have h25 : (0:ℝ) ≤ 1/2*u0*u1*u2 - u0*u2*u3 := by linear_combination (mul_nonneg (mul_pos h19 h21).le h10)
    have h26 : (0:ℝ) ≤ 1/2*u0*u1*u2*x15 - u0*u2 := nonneg_of_mul (pow_pos h22 1) (by linear_combination h25 + (-((1/2*u0*u1*u2)*(u3)^(0:ℕ)*(((u3)*x15)^(0:ℕ))))*h24)
    have h27 : y0 ≤ y3 := by linear_combination h26 + ey0 - h18
    exact h27

/-- half thickness covers travel -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((u 0) * (u 2)) ≤ ((n 0) * ((u 1) * (1/2:ℝ)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 20) (g.valR s u 22) (g.valR s u 24) _ (1/2:ℝ) _ _ (Graph.row wf s u 0 5 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 4 6) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 12 (.una .rcp 6) rfl rfl) (Graph.row wf s u 8 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 10 11) rfl rfl) (Graph.row wf s u 10 15 (.una .rcp 4) rfl rfl) (Graph.row wf s u 11 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .add 13 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 15 20 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 17 22 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 19 24 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 0 ⟨.ge, 1, 5⟩ rfl) (h.get 2 ⟨.ge, 2, 20⟩ rfl) (h.get 4 ⟨.ge, 3, 22⟩ rfl) (h.get 6 ⟨.ge, 4, 24⟩ rfl) rfl (by norm_num) rfl rfl

theorem core2 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x24 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u0 * u2))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x9 < x8 → x11 = x10)
    (ex11b : x8 ≤ x9 → x11 = x9)
    (ex12 : x12 = x6⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x10 - x11))
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (x13 + x16))
    (ex18 : x18 = (x7 * x17))
    (ex20 : x20 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex24 : x24 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g2 : x20 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x24 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (u1 * y0))
    (ey2 : y2 = (u0 * u2))
    (ey3 : y3 = (x18 * u3))
    (ey4 : y4 = (x18 * y1))
    (ey5 : y5 = (y3 - y2))
    (ey6 : y6 = (y4 - y2))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  rcases lt_or_ge x9 x8 with c0 | c0
  · have h2 : (0:ℝ) ≤ -1/256 + u1 := by linear_combination g2 - ex20
    have h8 : x6 = 1/2*u1 := by linear_combination ex6 + (u1)*ex5
    have h11 : x11 = 1 := by linear_combination (ex11a c0) + ex10
    have h12 : x13 = x12 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 0 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = 0 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x12 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x12 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : y1 = 1/2*u1 := by linear_combination ey1 + (u1)*ey0
    have h18 : y3 = u0*u2*u3*x12 := by linear_combination ey3 + (u3)*h16
    have h19 : y4 = 1/2*u0*u1*u2*x12 := by linear_combination ey4 + (y1)*h16 + (u0*u2*x12)*h17
    have h20 : y5 = -u0*u2 + u0*u2*u3*x12 := by linear_combination ey5 + h18 - ey2
    have h21 : y6 = 1/2*u0*u1*u2*x12 - u0*u2 := by linear_combination ey6 + h19 - ey2
    have h22 : y7 = 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*u3*x12^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*x12 + u0^(2:ℕ)*u2^(2:ℕ) - u0^(2:ℕ)*u2^(2:ℕ)*u3*x12 := by linear_combination ey7 + (y6)*h20 + (-u0*u2 + u0*u2*u3*x12)*h21
    have h23 : (0:ℝ) < u1 := by linear_combination h2
    have h24 : (0:ℝ) < x5 := by linear_combination -ex5
    have h25 : (0:ℝ) < x6 := by linear_combination (mul_pos h23 h24) - ex6
    have h26 : (0:ℝ) < 1/2*u1 := by linear_combination h25 + h8
    have h27 : (1/2*u1)*x12 = 1 := by linear_combination (rcp_rel ex12 h25.ne') + (-x12)*h8
    have h28 : u1*x12^(2:ℕ) - 2*x12 = 0 := zero_of_mul (pow_pos h26 2).ne' (by linear_combination ((u1)*(1/2*u1)^(0:ℕ)*(((1/2*u1)*x12)^(0:ℕ) + ((1/2*u1)*x12)^(1:ℕ)) + (-2)*(1/2*u1)^(1:ℕ)*(((1/2*u1)*x12)^(0:ℕ)))*h27)
    have h29 : 1 - 1/2*u1*x12 = 0 := zero_of_mul (pow_pos h26 1).ne' (by linear_combination ((-1/2*u1)*(1/2*u1)^(0:ℕ)*(((1/2*u1)*x12)^(0:ℕ)))*h27)
    have h30 : 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*u3*x12^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*x12 + u0^(2:ℕ)*u2^(2:ℕ) - u0^(2:ℕ)*u2^(2:ℕ)*u3*x12 = 0 := by linear_combination (1/2*u0^(2:ℕ)*u2^(2:ℕ)*u3)*h28 + (u0^(2:ℕ)*u2^(2:ℕ))*h29
    have h31 : y7 = y8 := by linear_combination h22 - ey8 + h30
    exact h31
  · have h6 : (0:ℝ) ≤ -1/512 + u3 := by linear_combination g6 - ex24
    have h11 : x11 = 0 := by linear_combination (ex11b c0) + ex9
    have h12 : x13 = 0 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 1 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = x15 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x15 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x15 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : y1 = 1/2*u1 := by linear_combination ey1 + (u1)*ey0
    have h18 : y3 = u0*u2*u3*x15 := by linear_combination ey3 + (u3)*h16
    have h19 : y4 = 1/2*u0*u1*u2*x15 := by linear_combination ey4 + (y1)*h16 + (u0*u2*x15)*h17
    have h20 : y5 = -u0*u2 + u0*u2*u3*x15 := by linear_combination ey5 + h18 - ey2
    have h21 : y6 = 1/2*u0*u1*u2*x15 - u0*u2 := by linear_combination ey6 + h19 - ey2
    have h22 : y7 = 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*u3*x15^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*x15 + u0^(2:ℕ)*u2^(2:ℕ) - u0^(2:ℕ)*u2^(2:ℕ)*u3*x15 := by linear_combination ey7 + (y6)*h20 + (-u0*u2 + u0*u2*u3*x15)*h21
    have h23 : (0:ℝ) < u3 := by linear_combination h6
    have h24 : (u3)*x15 = 1 := by linear_combination (rcp_rel ex15 h23.ne')
    have h25 : u3*x15^(2:ℕ) - x15 = 0 := zero_of_mul (pow_pos h23 2).ne' (by linear_combination ((u3)*(u3)^(0:ℕ)*(((u3)*x15)^(0:ℕ) + ((u3)*x15)^(1:ℕ)) + (-1)*(u3)^(1:ℕ)*(((u3)*x15)^(0:ℕ)))*h24)
    have h26 : 1 - u3*x15 = 0 := zero_of_mul (pow_pos h23 1).ne' (by linear_combination ((-u3)*(u3)^(0:ℕ)*(((u3)*x15)^(0:ℕ)))*h24)
    have h27 : 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*u3*x15^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u2^(2:ℕ)*x15 + u0^(2:ℕ)*u2^(2:ℕ) - u0^(2:ℕ)*u2^(2:ℕ)*u3*x15 = 0 := by linear_combination (1/2*u0^(2:ℕ)*u1*u2^(2:ℕ))*h25 + (u0^(2:ℕ)*u2^(2:ℕ))*h26
    have h28 : y7 = y8 := by linear_combination h22 - ey8 + h27
    exact h28

/-- at least one distance limit is tight -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((n 0) * (u 3)) - ((u 0) * (u 2))) * (((n 0) * ((u 1) * (1/2:ℝ))) - ((u 0) * (u 2)))) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 20) (g.valR s u 24) (1/2:ℝ) _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 5 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 12 (.una .rcp 6) rfl rfl) (Graph.row wf s u 8 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 10 11) rfl rfl) (Graph.row wf s u 10 15 (.una .rcp 4) rfl rfl) (Graph.row wf s u 11 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .add 13 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 15 20 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 19 24 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 2 ⟨.ge, 2, 20⟩ rfl) (h.get 6 ⟨.ge, 4, 24⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core3 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 y0 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u0 * u2))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x9 < x8 → x11 = x10)
    (ex11b : x8 ≤ x9 → x11 = x9)
    (ex12 : x12 = x6⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x10 - x11))
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (x13 + x16))
    (ex18 : x18 = (x7 * x17))
    (ex20 : x20 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex22 : x22 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex24 : x24 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (ex25 : x25 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x5 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x20 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g4 : x22 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x24 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x25 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    : y0 ≤ x18 := by
  rcases lt_or_ge x9 x8 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g0 - ex5
    have h2 : (0:ℝ) ≤ -1/256 + u1 := by linear_combination g2 - ex20
    have h3 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g3 + ex21
    have h4 : (0:ℝ) ≤ -1/1024 + u2 := by linear_combination g4 - ex22
    have h8 : x6 = 1/2*u1 := by linear_combination ex6 + (u1)*ex5
    have h11 : x11 = 1 := by linear_combination (ex11a c0) + ex10
    have h12 : x13 = x12 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 0 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = 0 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x12 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x12 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : (0:ℝ) < u1 := by linear_combination h2
    have h18 : (0:ℝ) < x5 := by linear_combination -ex5
    have h19 : (0:ℝ) < x6 := by linear_combination (mul_pos h17 h18) - ex6
    have h20 : (0:ℝ) < 1/2*u1 := by linear_combination h19 + h8
    have h21 : (1/2*u1)*x12 = 1 := by linear_combination (rcp_rel ex12 h19.ne') + (-x12)*h8
    have h22 : (0:ℝ) < u0 := by linear_combination h0
    have h24 : (0:ℝ) ≤ u0*u2 - 1/512*u1 := by linear_combination 1/1024*h0 + 1/512*h3 + (mul_nonneg h22.le h4)
    have h25 : (0:ℝ) ≤ -1/256 + u0*u2*x12 := nonneg_of_mul (pow_pos h20 1) (by linear_combination h24 + (-((u0*u2)*(1/2*u1)^(0:ℕ)*(((1/2*u1)*x12)^(0:ℕ))))*h21)
    have h26 : y0 ≤ x18 := by linear_combination h25 + ey0 - h16
    exact h26
  · have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g0 - ex5
    have h4 : (0:ℝ) ≤ -1/1024 + u2 := by linear_combination g4 - ex22
    have h6 : (0:ℝ) ≤ -1/512 + u3 := by linear_combination g6 - ex24
    have h7 : (0:ℝ) ≤ 1/8 - u3 := by linear_combination g7 + ex25
    have h11 : x11 = 0 := by linear_combination (ex11b c0) + ex9
    have h12 : x13 = 0 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 1 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = x15 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x15 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x15 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h17 : (0:ℝ) < u3 := by linear_combination h6
    have h18 : (u3)*x15 = 1 := by linear_combination (rcp_rel ex15 h17.ne')
    have h19 : (0:ℝ) < u0 := by linear_combination h0
    have h21 : (0:ℝ) ≤ u0*u2 - 1/256*u3 := by linear_combination 1/1024*h0 + 1/256*h7 + (mul_nonneg h19.le h4)
    have h22 : (0:ℝ) ≤ -1/256 + u0*u2*x15 := nonneg_of_mul (pow_pos h17 1) (by linear_combination h21 + (-((u0*u2)*(u3)^(0:ℕ)*(((u3)*x15)^(0:ℕ))))*h18)
    have h23 : y0 ≤ x18 := by linear_combination h22 + ey0 - h16
    exact h23

/-- minimum sampling ratio -/
def Fact3 (s u n : Nat → ℝ) : Prop := (1/256:ℝ) ≤ (n 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 24) (g.valR s u 25) (1/256:ℝ) (Graph.row wf s u 0 5 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 12 (.una .rcp 6) rfl rfl) (Graph.row wf s u 8 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 10 11) rfl rfl) (Graph.row wf s u 10 15 (.una .rcp 4) rfl rfl) (Graph.row wf s u 11 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .add 13 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 15 20 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 17 22 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 19 24 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (Graph.row wf s u 20 25 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 0 ⟨.ge, 1, 5⟩ rfl) (h.get 2 ⟨.ge, 2, 20⟩ rfl) (h.get 3 ⟨.le, 2, 21⟩ rfl) (h.get 4 ⟨.ge, 3, 22⟩ rfl) (h.get 6 ⟨.ge, 4, 24⟩ rfl) (h.get 7 ⟨.le, 4, 25⟩ rfl) (by norm_num)

theorem core4 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 y0 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex6 : x6 = (u1 * x5))
    (ex7 : x7 = (u0 * u2))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x9 < x8 → x11 = x10)
    (ex11b : x8 ≤ x9 → x11 = x9)
    (ex12 : x12 = x6⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x10 - x11))
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (x13 + x16))
    (ex18 : x18 = (x7 * x17))
    (ex19 : x19 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex22 : x22 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex23 : x23 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex24 : x24 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g1 : u0 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g2 : x20 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x22 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x23 + ((0:ℕ):ℝ)/2^0)
    (g6 : x24 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    : x18 ≤ y0 := by
  rcases lt_or_ge x9 x8 with c0 | c0
  · have h1 : (0:ℝ) ≤ 8 - u0 := by linear_combination g1 + ex19
    have h2 : (0:ℝ) ≤ -1/256 + u1 := by linear_combination g2 - ex20
    have h4 : (0:ℝ) ≤ -1/1024 + u2 := by linear_combination g4 - ex22
    have h5 : (0:ℝ) ≤ 1/16 - u2 := by linear_combination g5 + ex23
    have h8 : x6 = 1/2*u1 := by linear_combination ex6 + (u1)*ex5
    have h11 : x11 = 1 := by linear_combination (ex11a c0) + ex10
    have h12 : x13 = x12 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 0 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = 0 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x12 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x12 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h18 : (0:ℝ) < u2 := by linear_combination h4
    have h19 : (0:ℝ) < u1 := by linear_combination h2
    have h20 : (0:ℝ) < x5 := by linear_combination -ex5
    have h21 : (0:ℝ) < x6 := by linear_combination (mul_pos h19 h20) - ex6
    have h23 : (0:ℝ) < 1/2*u1 := by linear_combination h21 + h8
    have h24 : (1/2*u1)*x12 = 1 := by linear_combination (rcp_rel ex12 h21.ne') + (-x12)*h8
    have h25 : (0:ℝ) ≤ -u0*u2 + 128*u1 := by linear_combination 128*h2 + 8*h5 + (mul_nonneg h18.le h1)
    have h26 : (0:ℝ) ≤ 256 - u0*u2*x12 := nonneg_of_mul (pow_pos h23 1) (by linear_combination h25 + (-((-u0*u2)*(1/2*u1)^(0:ℕ)*(((1/2*u1)*x12)^(0:ℕ))))*h24)
    have h27 : x18 ≤ y0 := by linear_combination h26 + h16 - ey0
    exact h27
  · have h1 : (0:ℝ) ≤ 8 - u0 := by linear_combination g1 + ex19
    have h4 : (0:ℝ) ≤ -1/1024 + u2 := by linear_combination g4 - ex22
    have h5 : (0:ℝ) ≤ 1/16 - u2 := by linear_combination g5 + ex23
    have h6 : (0:ℝ) ≤ -1/512 + u3 := by linear_combination g6 - ex24
    have h11 : x11 = 0 := by linear_combination (ex11b c0) + ex9
    have h12 : x13 = 0 := by linear_combination ex13 + (x12)*h11
    have h13 : x14 = 1 := by linear_combination ex14 + ex10 - h11
    have h14 : x16 = x15 := by linear_combination ex16 + (x15)*h13
    have h15 : x17 = x15 := by linear_combination ex17 + h12 + h14
    have h16 : x18 = u0*u2*x15 := by linear_combination ex18 + (x17)*ex7 + (u0*u2)*h15
    have h18 : (0:ℝ) < u2 := by linear_combination h4
    have h19 : (0:ℝ) < u3 := by linear_combination h6
    have h21 : (u3)*x15 = 1 := by linear_combination (rcp_rel ex15 h19.ne')
    have h22 : (0:ℝ) ≤ -u0*u2 + 256*u3 := by linear_combination 8*h5 + 256*h6 + (mul_nonneg h18.le h1)
    have h23 : (0:ℝ) ≤ 256 - u0*u2*x15 := nonneg_of_mul (pow_pos h19 1) (by linear_combination h22 + (-((-u0*u2)*(u3)^(0:ℕ)*(((u3)*x15)^(0:ℕ))))*h21)
    have h24 : x18 ≤ y0 := by linear_combination h23 + h16 - ey0
    exact h24

/-- maximum sampling ratio -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (256:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (256:ℝ) (Graph.row wf s u 0 5 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 6 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 11 (.ite .gt 8 9 10 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 12 (.una .rcp 6) rfl rfl) (Graph.row wf s u 8 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 10 11) rfl rfl) (Graph.row wf s u 10 15 (.una .rcp 4) rfl rfl) (Graph.row wf s u 11 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .add 13 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 14 19 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 15 20 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 17 22 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 18 23 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 19 24 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 1 ⟨.le, 1, 19⟩ rfl) (h.get 2 ⟨.ge, 2, 20⟩ rfl) (h.get 4 ⟨.ge, 3, 22⟩ rfl) (h.get 5 ⟨.le, 3, 23⟩ rfl) (h.get 6 ⟨.ge, 4, 24⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.branch [.fwd 5 21] (11) (.leaf [.fwd 11 1, .fwd 13 2, .fwd 16 3]) (.leaf [.fwd 11 1, .fwd 13 2, .fwd 16 3]))
def gStep : StepCert := ⟨100, gPlan, [(0, 786433, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [(6, 1040385, 75)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(786433, 62)], [(6, 1040385, 75)], 1, [(786433, 62)], [(6, 1040385, 75)]⟩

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
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 1 4,
    .bin .mul 0 2,
    .bin .sub 3 5,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 7 8 9 8,
    .una .rcp 5,
    .bin .mul 10 11,
    .bin .sub 9 10,
    .una .rcp 3,
    .bin .mul 13 14,
    .bin .add 12 15,
    .bin .mul 6 16,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f60000000000000 (1) 512,
    .lit 0x3fc0000000000000 (1) 8],
  [17], [⟨.ge, 0, 4⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 19⟩, ⟨.le, 1, 20⟩, ⟨.ge, 2, 21⟩, ⟨.le, 2, 22⟩, ⟨.ge, 3, 23⟩, ⟨.le, 3, 24⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
