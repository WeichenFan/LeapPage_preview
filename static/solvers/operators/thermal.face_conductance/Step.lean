import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 6, [
    .una .rcp 4,
    .bin .mul 3 8,
    .una .rcp 6,
    .bin .mul 5 10,
    .bin .add 9 11,
    .una .rcp 12,
    .bin .mul 2 13,
    .una .rcp 7,
    .bin .add 12 15,
    .una .rcp 16,
    .bin .mul 2 17,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4070000000000000 (256) 1],
  [14, 18], [⟨.ge, 2, 19⟩, ⟨.le, 2, 20⟩, ⟨.ge, 3, 21⟩, ⟨.le, 3, 22⟩, ⟨.ge, 4, 23⟩, ⟨.le, 4, 24⟩, ⟨.ge, 5, 21⟩, ⟨.le, 5, 22⟩, ⟨.ge, 6, 23⟩, ⟨.le, 6, 24⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 71, 32, [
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
    .ldF 69 7 0,
    .ldF 70 7 8,
    .cvta 11 2,
    .madw 13 1 48 11,
    .ldF 9 13 0,
    .ldF 10 13 8,
    .ldF 11 13 16,
    .ldF 12 13 24,
    .ldF 13 13 32,
    .ldF 14 13 40,
    .una .rcp 15 11,
    .bin .mul 17 10 15,
    .una .rcp 20 13,
    .bin .mul 22 12 20,
    .bin .add 25 17 22,
    .una .rcp 28 25,
    .bin .mul 30 9 28,
    .una .rcp 33 14,
    .bin .add 35 25 33,
    .una .rcp 38 35,
    .bin .mul 40 9 38,
    .immF 44 4580160821035794432,
    .bit .ge 15 9 44,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 46 4598175219545276416,
    .bit .le 19 9 46,
    .and32 20 16 19,
    .immF 56 4575657221408423936,
    .bit .ge 23 10 56,
    .and32 24 20 23,
    .immF 58 4589168020290535424,
    .bit .le 27 10 58,
    .and32 28 24 27,
    .immF 60 4602678819172646912,
    .bit .ge 31 11 60,
    .and32 32 28 31,
    .immF 64 4620693217682128896,
    .bit .le 35 11 64,
    .and32 36 32 35,
    .bit .ge 39 12 56,
    .and32 40 36 39,
    .bit .le 43 12 58,
    .and32 44 40 43,
    .bit .ge 47 13 60,
    .and32 48 44 47,
    .bit .le 51 13 64,
    .and32 52 48 51,
    .bit .ge 55 14 64,
    .and32 56 52 55,
    .immF 66 4643211215818981376,
    .bit .le 59 14 66,
    .and32 60 56 59,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0], .next⟩,
  ⟨some 3, true, [
    .and32 74 74 60,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 69 30,
    .movF 70 40], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 21 3,
    .madw 23 1 16 21,
    .cvta 25 4,
    .madw 27 1 4 25,
    .stF 23 0 69,
    .stF 23 8 70,
    .st32 27 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 0, 11, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(30, (.val 14)), (40, (.val 18))], [(74, (.flg true 0)), (60, (.flg false 4095)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(69, (.val 0)), (70, (.val 1))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 x8 x9 x10 x11 x12 x13 x14 x21 x23 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex8 : x8 = u2⁻¹)
    (ex9 : x9 = (u1 * x8))
    (ex10 : x10 = u4⁻¹)
    (ex11 : x11 = (u3 * x10))
    (ex12 : x12 = (x9 + x11))
    (ex13 : x13 = x12⁻¹)
    (ex14 : x14 = (u0 * x13))
    (ex21 : x21 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g2 : x21 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x23 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x21 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x23 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u1 * u4))
    (ey1 : y1 = (u2 * u3))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x14 * y2))
    (ey4 : y4 = (u0 * u2))
    (ey5 : y5 = (u4 * y4))
    : y3 = y5 := by
  have h2 : (0:ℝ) ≤ -1/128 + u1 := by linear_combination g2 - ex21
  have h4 : (0:ℝ) ≤ -1/2 + u2 := by linear_combination g4 - ex23
  have h6 : (0:ℝ) ≤ -1/128 + u3 := by linear_combination g6 - ex21
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex23
  have h10 : x12 = u1*x8 + u3*x10 := by linear_combination ex12 + ex9 + ex11
  have h11 : y2 = u1*u4 + u2*u3 := by linear_combination ey2 + ey0 + ey1
  have h12 : y3 = u0*u1*u4*x13 + u0*u2*u3*x13 := by linear_combination ey3 + (y2)*ex14 + (u0*x13)*h11
  have h13 : y5 = u0*u2*u4 := by linear_combination ey5 + (u4)*ey4
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h15 : (0:ℝ) < u2 := by linear_combination h4
  have h16 : (0:ℝ) < x8 := rcp_pos ex8 h15
  have h17 : (0:ℝ) < x9 := by linear_combination (mul_pos h14 h16) - ex9
  have h18 : (0:ℝ) < u3 := by linear_combination h6
  have h19 : (0:ℝ) < u4 := by linear_combination h8
  have h20 : (0:ℝ) < x10 := rcp_pos ex10 h19
  have h21 : (0:ℝ) < x11 := by linear_combination (mul_pos h18 h20) - ex11
  have h22 : (0:ℝ) < x12 := by linear_combination h17 + h21 - ex12
  have h23 : (0:ℝ) < u1*x8 + u3*x10 := by linear_combination h22 + h10
  have h24 : (u1*x8 + u3*x10)*x13 = 1 := by linear_combination (rcp_rel ex13 h22.ne') + (-x13)*h10
  have h25 : (u4)*x10 = 1 := by linear_combination (rcp_rel ex10 h19.ne')
  have h26 : (u2)*x8 = 1 := by linear_combination (rcp_rel ex8 h15.ne')
  have h27 : 1 - u2*x8 = 0 := zero_of_mul (pow_pos h15 1).ne' (by linear_combination ((-u2)*(u2)^(0:ℕ)*(((u2)*x8)^(0:ℕ)))*h26)
  have h28 : u2*u4*x8 - u4 = 0 := by linear_combination (-u4)*h27
  have h29 : 1 - u4*x10 = 0 := zero_of_mul (pow_pos h19 1).ne' (by linear_combination ((-u4)*(u4)^(0:ℕ)*(((u4)*x10)^(0:ℕ)))*h25)
  have h30 : u2 - u2*u4*x10 = 0 := by linear_combination (u2)*h29
  have h31 : -u1*u2*u4*x8 + u1*u4 + u2*u3 - u2*u3*u4*x10 = 0 := by linear_combination (-u1)*h28 + (u3)*h30
  have h32 : u1*u4*x13 + u2*u3*x13 - u2*u4 = 0 := zero_of_mul (pow_pos h23 1).ne' (by linear_combination h31 + ((u1*u4 + u2*u3)*(u1*x8 + u3*x10)^(0:ℕ)*(((u1*x8 + u3*x10)*x13)^(0:ℕ)))*h24)
  have h33 : u0*u1*u4*x13 + u0*u2*u3*x13 - u0*u2*u4 = 0 := by linear_combination (u0)*h32
  have h34 : y3 = y5 := by linear_combination h12 - h13 + h33
  exact h34

/-- half cell resistance balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) * (((u 1) * (u 4)) + ((u 2) * (u 3)))) = ((u 4) * ((u 0) * (u 2)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 3 5 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core0 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 21) (g.valR s u 23) _ _ _ _ _ _ (Graph.row wf s u 0 8 (.una .rcp 4) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 2 10 (.una .rcp 6) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .add 9 11) rfl rfl) (Graph.row wf s u 5 13 (.una .rcp 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 2 13) rfl rfl) (Graph.row wf s u 13 21 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 2 ⟨.ge, 3, 21⟩ rfl) (h.get 4 ⟨.ge, 4, 23⟩ rfl) (h.get 6 ⟨.ge, 5, 21⟩ rfl) (h.get 8 ⟨.ge, 6, 23⟩ rfl) rfl rfl rfl rfl rfl rfl

theorem core1 (u0 u1 u2 u3 u4 u5 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x23 x24 y0 y1 y2 y3 : ℝ)
    (ex8 : x8 = u2⁻¹)
    (ex9 : x9 = (u1 * x8))
    (ex10 : x10 = u4⁻¹)
    (ex11 : x11 = (u3 * x10))
    (ex12 : x12 = (x9 + x11))
    (ex13 : x13 = x12⁻¹)
    (ex14 : x14 = (u0 * x13))
    (ex15 : x15 = u5⁻¹)
    (ex16 : x16 = (x12 + x15))
    (ex17 : x17 = x16⁻¹)
    (ex18 : x18 = (u0 * x17))
    (ex21 : x21 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex24 : x24 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x21 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x23 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x21 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x23 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x24 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u5))
    (ey1 : y1 = (x14 - x18))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (x14 * x18))
    : y2 = y3 := by
  have h2 : (0:ℝ) ≤ -1/128 + u1 := by linear_combination g2 - ex21
  have h4 : (0:ℝ) ≤ -1/2 + u2 := by linear_combination g4 - ex23
  have h6 : (0:ℝ) ≤ -1/128 + u3 := by linear_combination g6 - ex21
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex23
  have h10 : (0:ℝ) ≤ -8 + u5 := by linear_combination g10 - ex24
  have h12 : x12 = u1*x8 + u3*x10 := by linear_combination ex12 + ex9 + ex11
  have h13 : x16 = u1*x8 + u3*x10 + x15 := by linear_combination ex16 + h12
  have h14 : y1 = u0*x13 - u0*x17 := by linear_combination ey1 + ex14 - ex18
  have h15 : y2 = u0^(2:ℕ)*u5*x13 - u0^(2:ℕ)*u5*x17 := by linear_combination ey2 + (y1)*ey0 + (u0*u5)*h14
  have h16 : y3 = u0^(2:ℕ)*x13*x17 := by linear_combination ey3 + (x18)*ex14 + (u0*x13)*ex18
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) < u2 := by linear_combination h4
  have h19 : (0:ℝ) < x8 := rcp_pos ex8 h18
  have h20 : (0:ℝ) < x9 := by linear_combination (mul_pos h17 h19) - ex9
  have h21 : (0:ℝ) < u3 := by linear_combination h6
  have h22 : (0:ℝ) < u4 := by linear_combination h8
  have h23 : (0:ℝ) < x10 := rcp_pos ex10 h22
  have h24 : (0:ℝ) < x11 := by linear_combination (mul_pos h21 h23) - ex11
  have h25 : (0:ℝ) < x12 := by linear_combination h20 + h24 - ex12
  have h26 : (0:ℝ) < u5 := by linear_combination h10
  have h27 : (0:ℝ) < x15 := rcp_pos ex15 h26
  have h28 : (0:ℝ) < x16 := by linear_combination h25 + h27 - ex16
  have h29 : (0:ℝ) < u1*x8 + u3*x10 + x15 := by linear_combination h28 + h13
  have h30 : (u1*x8 + u3*x10 + x15)*x17 = 1 := by linear_combination (rcp_rel ex17 h28.ne') + (-x17)*h13
  have h31 : (0:ℝ) < u1*x8 + u3*x10 := by linear_combination h25 + h12
  have h32 : (u1*x8 + u3*x10)*x13 = 1 := by linear_combination (rcp_rel ex13 h25.ne') + (-x13)*h12
  have h35 : (u5)*x15 = 1 := by linear_combination (rcp_rel ex15 h26.ne')
  have h36 : 1 - u1*x13*x8 - u3*x10*x13 = 0 := zero_of_mul (pow_pos h31 1).ne' (by linear_combination ((-u1*x8 - u3*x10)*(u1*x8 + u3*x10)^(0:ℕ)*(((u1*x8 + u3*x10)*x13)^(0:ℕ)))*h32)
  have h37 : u1*u5^(2:ℕ)*x13*x8 + u3*u5^(2:ℕ)*x10*x13 - u5^(2:ℕ) = 0 := by linear_combination (-u5^(2:ℕ))*h36
  have h38 : u1*u5*x13*x8 + u3*u5*x10*x13 - u5 + u5*x13*x15 - x13 = 0 := zero_of_mul (pow_pos h26 1).ne' (by linear_combination h37 + ((u5*x13)*(u5)^(0:ℕ)*(((u5)*x15)^(0:ℕ)))*h35)
  have h39 : u5*x13 - u5*x17 - x13*x17 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination h38 + ((-u5 - x13)*(u1*x8 + u3*x10 + x15)^(0:ℕ)*(((u1*x8 + u3*x10 + x15)*x17)^(0:ℕ)))*h30)
  have h40 : u0^(2:ℕ)*u5*x13 - u0^(2:ℕ)*u5*x17 - u0^(2:ℕ)*x13*x17 = 0 := by linear_combination (u0^(2:ℕ))*h39
  have h41 : y2 = y3 := by linear_combination h15 - h16 + h40
  exact h41

/-- additional interface resistance balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((u 0) * (u 5)) * ((n 0) - (n 1))) = ((n 0) * (n 1))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 5 7 rfl rfl)]
  exact core1 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) (g.valR s u 23) (g.valR s u 24) _ _ _ _ (Graph.row wf s u 0 8 (.una .rcp 4) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 2 10 (.una .rcp 6) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .add 9 11) rfl rfl) (Graph.row wf s u 5 13 (.una .rcp 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 2 13) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 12 15) rfl rfl) (Graph.row wf s u 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 2 17) rfl rfl) (Graph.row wf s u 13 21 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 16 24 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 2 ⟨.ge, 3, 21⟩ rfl) (h.get 4 ⟨.ge, 4, 23⟩ rfl) (h.get 6 ⟨.ge, 5, 21⟩ rfl) (h.get 8 ⟨.ge, 6, 23⟩ rfl) (h.get 10 ⟨.ge, 7, 24⟩ rfl) rfl rfl rfl rfl

theorem core2 (u0 u1 u2 u3 u4 u5 x8 x9 x10 x11 x12 x15 x16 x17 x18 x19 x21 x23 x24 y0 : ℝ)
    (ex8 : x8 = u2⁻¹)
    (ex9 : x9 = (u1 * x8))
    (ex10 : x10 = u4⁻¹)
    (ex11 : x11 = (u3 * x10))
    (ex12 : x12 = (x9 + x11))
    (ex15 : x15 = u5⁻¹)
    (ex16 : x16 = (x12 + x15))
    (ex17 : x17 = x16⁻¹)
    (ex18 : x18 = (u0 * x17))
    (ex19 : x19 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex24 : x24 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x19 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x21 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x23 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x21 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x23 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x24 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x18 := by
  have h0 : (0:ℝ) ≤ -1/64 + u0 := by linear_combination g0 - ex19
  have h2 : (0:ℝ) ≤ -1/128 + u1 := by linear_combination g2 - ex21
  have h4 : (0:ℝ) ≤ -1/2 + u2 := by linear_combination g4 - ex23
  have h6 : (0:ℝ) ≤ -1/128 + u3 := by linear_combination g6 - ex21
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex23
  have h10 : (0:ℝ) ≤ -8 + u5 := by linear_combination g10 - ex24
  have h14 : (0:ℝ) < u0 := by linear_combination h0
  have h15 : (0:ℝ) < u1 := by linear_combination h2
  have h16 : (0:ℝ) < u2 := by linear_combination h4
  have h17 : (0:ℝ) < x8 := rcp_pos ex8 h16
  have h18 : (0:ℝ) < x9 := by linear_combination (mul_pos h15 h17) - ex9
  have h19 : (0:ℝ) < u3 := by linear_combination h6
  have h20 : (0:ℝ) < u4 := by linear_combination h8
  have h21 : (0:ℝ) < x10 := rcp_pos ex10 h20
  have h22 : (0:ℝ) < x11 := by linear_combination (mul_pos h19 h21) - ex11
  have h23 : (0:ℝ) < x12 := by linear_combination h18 + h22 - ex12
  have h24 : (0:ℝ) < u5 := by linear_combination h10
  have h25 : (0:ℝ) < x15 := rcp_pos ex15 h24
  have h26 : (0:ℝ) < x16 := by linear_combination h23 + h25 - ex16
  have h27 : (0:ℝ) < x17 := rcp_pos ex17 h26
  have h28 : (0:ℝ) < u0*x17 := by linear_combination (mul_pos h14 h27)
  have h29 : y0 < x18 := by linear_combination h28 + ey0 - ex18
  exact h29

/-- positive contact conductance -/
def Fact2 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 1)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 23) (g.valR s u 24) (0:ℝ) (Graph.row wf s u 0 8 (.una .rcp 4) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 2 10 (.una .rcp 6) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .add 9 11) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 12 15) rfl rfl) (Graph.row wf s u 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 2 17) rfl rfl) (Graph.row wf s u 11 19 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s u 13 21 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 16 24 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 0 ⟨.ge, 2, 19⟩ rfl) (h.get 2 ⟨.ge, 3, 21⟩ rfl) (h.get 4 ⟨.ge, 4, 23⟩ rfl) (h.get 6 ⟨.ge, 5, 21⟩ rfl) (h.get 8 ⟨.ge, 6, 23⟩ rfl) (h.get 10 ⟨.ge, 7, 24⟩ rfl) (by norm_num)

theorem core3 (u0 u1 u2 u3 u4 u5 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 : ℝ)
    (ex8 : x8 = u2⁻¹)
    (ex9 : x9 = (u1 * x8))
    (ex10 : x10 = u4⁻¹)
    (ex11 : x11 = (u3 * x10))
    (ex12 : x12 = (x9 + x11))
    (ex13 : x13 = x12⁻¹)
    (ex14 : x14 = (u0 * x13))
    (ex15 : x15 = u5⁻¹)
    (ex16 : x16 = (x12 + x15))
    (ex17 : x17 = x16⁻¹)
    (ex18 : x18 = (u0 * x17))
    (ex19 : x19 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex24 : x24 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x19 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x21 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x23 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x21 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x23 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x24 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    : x18 < x14 := by
  have h0 : (0:ℝ) ≤ -1/64 + u0 := by linear_combination g0 - ex19
  have h2 : (0:ℝ) ≤ -1/128 + u1 := by linear_combination g2 - ex21
  have h4 : (0:ℝ) ≤ -1/2 + u2 := by linear_combination g4 - ex23
  have h6 : (0:ℝ) ≤ -1/128 + u3 := by linear_combination g6 - ex21
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex23
  have h10 : (0:ℝ) ≤ -8 + u5 := by linear_combination g10 - ex24
  have h12 : x12 = u1*x8 + u3*x10 := by linear_combination ex12 + ex9 + ex11
  have h13 : x16 = u1*x8 + u3*x10 + x15 := by linear_combination ex16 + h12
  have h14 : (0:ℝ) < u0 := by linear_combination h0
  have h15 : (0:ℝ) < u1 := by linear_combination h2
  have h16 : (0:ℝ) < u2 := by linear_combination h4
  have h17 : (0:ℝ) < x8 := rcp_pos ex8 h16
  have h18 : (0:ℝ) < x9 := by linear_combination (mul_pos h15 h17) - ex9
  have h19 : (0:ℝ) < u3 := by linear_combination h6
  have h20 : (0:ℝ) < u4 := by linear_combination h8
  have h21 : (0:ℝ) < x10 := rcp_pos ex10 h20
  have h22 : (0:ℝ) < x11 := by linear_combination (mul_pos h19 h21) - ex11
  have h23 : (0:ℝ) < x12 := by linear_combination h18 + h22 - ex12
  have h25 : (0:ℝ) < u5 := by linear_combination h10
  have h26 : (0:ℝ) < x15 := rcp_pos ex15 h25
  have h27 : (0:ℝ) < x16 := by linear_combination h23 + h26 - ex16
  have h29 : (0:ℝ) < u1*x8 + u3*x10 + x15 := by linear_combination h27 + h13
  have h30 : (u1*x8 + u3*x10 + x15)*x17 = 1 := by linear_combination (rcp_rel ex17 h27.ne') + (-x17)*h13
  have h31 : (u5)*x15 = 1 := by linear_combination (rcp_rel ex15 h25.ne')
  have h32 : (0:ℝ) < u1*x8 + u3*x10 := by linear_combination h23 + h12
  have h33 : (u1*x8 + u3*x10)*x13 = 1 := by linear_combination (rcp_rel ex13 h23.ne') + (-x13)*h12
  have h34 : (0:ℝ) < u0*u1*u5*x13*x8 + u0*u3*u5*x10*x13 - u0*u5 + u0*x13 := pos_of_mul (pow_pos h32 1) (by linear_combination h14 + (-((u0 + u0*u1*u5*x8 + u0*u3*u5*x10)*(u1*x8 + u3*x10)^(0:ℕ)*(((u1*x8 + u3*x10)*x13)^(0:ℕ))))*h33)
  have h35 : (0:ℝ) < -u0 + u0*u1*x13*x8 + u0*u3*x10*x13 + u0*x13*x15 := pos_of_mul (pow_pos h25 1) (by linear_combination h34 + (-((u0*x13)*(u5)^(0:ℕ)*(((u5)*x15)^(0:ℕ))))*h31)
  have h36 : (0:ℝ) < u0*x13 - u0*x17 := pos_of_mul (pow_pos h29 1) (by linear_combination h35 + (-((-u0)*(u1*x8 + u3*x10 + x15)^(0:ℕ)*(((u1*x8 + u3*x10 + x15)*x17)^(0:ℕ))))*h30)
  have h37 : x18 < x14 := by linear_combination h36 + ex18 - ex14
  exact h37

/-- finite contact reduces conductance -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 1) < (n 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 23) (g.valR s u 24) (Graph.row wf s u 0 8 (.una .rcp 4) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 2 10 (.una .rcp 6) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .add 9 11) rfl rfl) (Graph.row wf s u 5 13 (.una .rcp 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 2 13) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 12 15) rfl rfl) (Graph.row wf s u 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 2 17) rfl rfl) (Graph.row wf s u 11 19 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s u 13 21 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 16 24 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 0 ⟨.ge, 2, 19⟩ rfl) (h.get 2 ⟨.ge, 3, 21⟩ rfl) (h.get 4 ⟨.ge, 4, 23⟩ rfl) (h.get 6 ⟨.ge, 5, 21⟩ rfl) (h.get 8 ⟨.ge, 6, 23⟩ rfl) (h.get 10 ⟨.ge, 7, 24⟩ rfl)

theorem core4 (u0 u1 u2 u3 u4 u5 x8 x9 x10 x11 x12 x15 x16 x17 x18 x19 x21 x23 x24 U0 U1 U2 U3 U4 U5 X8 X9 X10 X11 X12 X15 X16 X17 X18 X24 : ℝ)
    (ex8 : x8 = u2⁻¹)
    (ex9 : x9 = (u1 * x8))
    (ex10 : x10 = u4⁻¹)
    (ex11 : x11 = (u3 * x10))
    (ex12 : x12 = (x9 + x11))
    (ex15 : x15 = u5⁻¹)
    (ex16 : x16 = (x12 + x15))
    (ex17 : x17 = x16⁻¹)
    (ex18 : x18 = (u0 * x17))
    (ex19 : x19 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex24 : x24 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x19 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x21 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x23 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x21 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x23 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x24 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eX8 : X8 = U2⁻¹)
    (eX9 : X9 = (U1 * X8))
    (eX10 : X10 = U4⁻¹)
    (eX11 : X11 = (U3 * X10))
    (eX12 : X12 = (X9 + X11))
    (eX15 : X15 = U5⁻¹)
    (eX16 : X16 = (X12 + X15))
    (eX17 : X17 = X16⁻¹)
    (eX18 : X18 = (U0 * X17))
    (eX24 : X24 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (G10 : X24 ≤ U5 + ((0:ℕ):ℝ)/2^0)
    (hl : u5 ≤ U5)
    : x18 ≤ X18 := by
  have h0 : (0:ℝ) ≤ -1/64 + u0 := by linear_combination g0 - ex19
  have h2 : (0:ℝ) ≤ -1/128 + u1 := by linear_combination g2 - ex21
  have h4 : (0:ℝ) ≤ -1/2 + u2 := by linear_combination g4 - ex23
  have h6 : (0:ℝ) ≤ -1/128 + u3 := by linear_combination g6 - ex21
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex23
  have h10 : (0:ℝ) ≤ -8 + u5 := by linear_combination g10 - ex24
  have h12 : (0:ℝ) ≤ -8 + U5 := by linear_combination G10 - eX24
  have h14 : (0:ℝ) ≤ U5 - u5 := by linear_combination hl
  have h15 : x12 = u1*x8 + u3*x10 := by linear_combination ex12 + ex9 + ex11
  have h16 : x16 = u1*x8 + u3*x10 + x15 := by linear_combination ex16 + h15
  have h17 : U2 = u2 := by linear_combination eU2
  have h18 : X8 = x8 := eX8.trans ((congrArg Inv.inv h17).trans ex8.symm)
  have h19 : X9 = u1*x8 := by linear_combination eX9 + (X8)*eU1 + (u1)*h18
  have h20 : U4 = u4 := by linear_combination eU4
  have h21 : X10 = x10 := eX10.trans ((congrArg Inv.inv h20).trans ex10.symm)
  have h22 : X11 = u3*x10 := by linear_combination eX11 + (X10)*eU3 + (u3)*h21
  have h23 : X12 = u1*x8 + u3*x10 := by linear_combination eX12 + h19 + h22
  have h24 : X16 = X15 + u1*x8 + u3*x10 := by linear_combination eX16 + h23
  have h25 : X18 = X17*u0 := by linear_combination eX18 + (X17)*eU0
  have h26 : (0:ℝ) < u1 := by linear_combination h2
  have h27 : (0:ℝ) < U1 := by linear_combination h26 - eU1
  have h28 : (0:ℝ) < u2 := by linear_combination h4
  have h29 : (0:ℝ) < U2 := by linear_combination h28 - eU2
  have h30 : (0:ℝ) < X8 := rcp_pos eX8 h29
  have h31 : (0:ℝ) < X9 := by linear_combination (mul_pos h27 h30) - eX9
  have h32 : (0:ℝ) < u3 := by linear_combination h6
  have h33 : (0:ℝ) < U3 := by linear_combination h32 - eU3
  have h34 : (0:ℝ) < u4 := by linear_combination h8
  have h35 : (0:ℝ) < U4 := by linear_combination h34 - eU4
  have h36 : (0:ℝ) < X10 := rcp_pos eX10 h35
  have h37 : (0:ℝ) < X11 := by linear_combination (mul_pos h33 h36) - eX11
  have h38 : (0:ℝ) < X12 := by linear_combination h31 + h37 - eX12
  have h39 : (0:ℝ) < U5 := by linear_combination h12
  have h40 : (0:ℝ) < X15 := rcp_pos eX15 h39
  have h41 : (0:ℝ) < X16 := by linear_combination h38 + h40 - eX16
  have h43 : (0:ℝ) < u0 := by linear_combination h0
  have h44 : (0:ℝ) < x8 := rcp_pos ex8 h28
  have h45 : (0:ℝ) < x9 := by linear_combination (mul_pos h26 h44) - ex9
  have h46 : (0:ℝ) < x10 := rcp_pos ex10 h34
  have h47 : (0:ℝ) < x11 := by linear_combination (mul_pos h32 h46) - ex11
  have h48 : (0:ℝ) < x12 := by linear_combination h45 + h47 - ex12
  have h49 : (0:ℝ) < u5 := by linear_combination h10
  have h50 : (0:ℝ) < x15 := rcp_pos ex15 h49
  have h51 : (0:ℝ) < x16 := by linear_combination h48 + h50 - ex16
  have h53 : (0:ℝ) < X15 + u1*x8 + u3*x10 := by linear_combination h41 + h24
  have h54 : (X15 + u1*x8 + u3*x10)*X17 = 1 := by linear_combination (rcp_rel eX17 h41.ne') + (-X17)*h24
  have h55 : (U5)*X15 = 1 := by linear_combination (rcp_rel eX15 h39.ne')
  have h56 : (0:ℝ) < u1*x8 + u3*x10 + x15 := by linear_combination h51 + h16
  have h57 : (u1*x8 + u3*x10 + x15)*x17 = 1 := by linear_combination (rcp_rel ex17 h51.ne') + (-x17)*h16
  have h58 : (u5)*x15 = 1 := by linear_combination (rcp_rel ex15 h49.ne')
  have h59 : (0:ℝ) ≤ U5*u0 - u0*u5 := by linear_combination (mul_nonneg h43.le h14)
  have h60 : (0:ℝ) ≤ U5*u0*x15 - u0 := nonneg_of_mul (pow_pos h49 1) (by linear_combination h59 + (-((U5*u0)*(u5)^(0:ℕ)*(((u5)*x15)^(0:ℕ))))*h58)
  have h61 : (0:ℝ) ≤ U5*u0 - U5*u0*u1*x17*x8 - U5*u0*u3*x10*x17 - u0*x17 := nonneg_of_mul (pow_pos h56 1) (by linear_combination h60 + (-((-U5*u0*u1*x8 - U5*u0*u3*x10 - u0)*(u1*x8 + u3*x10 + x15)^(0:ℕ)*(((u1*x8 + u3*x10 + x15)*x17)^(0:ℕ))))*h57)
  have h62 : (0:ℝ) ≤ -X15*u0*x17 + u0 - u0*u1*x17*x8 - u0*u3*x10*x17 := nonneg_of_mul (pow_pos h39 1) (by linear_combination h61 + (-((-u0*x17)*(U5)^(0:ℕ)*(((U5)*X15)^(0:ℕ))))*h55)
  have h63 : (0:ℝ) ≤ X17*u0 - u0*x17 := nonneg_of_mul (pow_pos h53 1) (by linear_combination h62 + (-((u0)*(X15 + u1*x8 + u3*x10)^(0:ℕ)*(((X15 + u1*x8 + u3*x10)*X17)^(0:ℕ))))*h54)
  have h64 : x18 ≤ X18 := by linear_combination h63 + ex18 - h25
  exact h64

/-- conductance increases with the interface coefficient -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 5 → u' i = u i) → u 5 ≤ u' 5 → (n 1) ≤ (n' 1)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 23) (g.valR s u 24) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 24) (Graph.row wf s u 0 8 (.una .rcp 4) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 2 10 (.una .rcp 6) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .add 9 11) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 12 15) rfl rfl) (Graph.row wf s u 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 2 17) rfl rfl) (Graph.row wf s u 11 19 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s u 13 21 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 16 24 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 0 ⟨.ge, 2, 19⟩ rfl) (h.get 2 ⟨.ge, 3, 21⟩ rfl) (h.get 4 ⟨.ge, 4, 23⟩ rfl) (h.get 6 ⟨.ge, 5, 21⟩ rfl) (h.get 8 ⟨.ge, 6, 23⟩ rfl) (h.get 10 ⟨.ge, 7, 24⟩ rfl) ((Graph.input wf s' u' 0 2 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 2 rfl rfl).symm)) ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 2 4 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 4 rfl rfl).symm)) ((Graph.input wf s' u' 3 5 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 5 rfl rfl).symm)) ((Graph.input wf s' u' 4 6 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 6 rfl rfl).symm)) (Graph.row wf s' u' 0 8 (.una .rcp 4) rfl rfl) (Graph.row wf s' u' 1 9 (.bin .mul 3 8) rfl rfl) (Graph.row wf s' u' 2 10 (.una .rcp 6) rfl rfl) (Graph.row wf s' u' 3 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s' u' 4 12 (.bin .add 9 11) rfl rfl) (Graph.row wf s' u' 7 15 (.una .rcp 7) rfl rfl) (Graph.row wf s' u' 8 16 (.bin .add 12 15) rfl rfl) (Graph.row wf s' u' 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s' u' 10 18 (.bin .mul 2 17) rfl rfl) (Graph.row wf s' u' 16 24 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h'.get 10 ⟨.ge, 7, 24⟩ rfl) ((Graph.input wf s u 5 7 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 5 7 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fun _ _ h' => fact4 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 18])
def gStep : StepCert := ⟨100, gPlan, [(0, 655361, 63), (1, 524289, 64)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(655361, 63), (524289, 64)], [], 1, [(655361, 63), (524289, 64)], []⟩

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
def stepSource : Source := ⟨2, 6, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .una .rcp 2,
    .bin .mul 1 6,
    .una .rcp 4,
    .bin .mul 3 8,
    .bin .add 7 9,
    .una .rcp 10,
    .bin .mul 0 11,
    .una .rcp 5,
    .bin .add 10 13,
    .una .rcp 14,
    .bin .mul 0 15,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4070000000000000 (256) 1],
  [12, 16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 19⟩, ⟨.le, 1, 20⟩, ⟨.ge, 2, 21⟩, ⟨.le, 2, 22⟩, ⟨.ge, 3, 19⟩, ⟨.le, 3, 20⟩, ⟨.ge, 4, 21⟩, ⟨.le, 4, 22⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩]⟩
def stepIds : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
