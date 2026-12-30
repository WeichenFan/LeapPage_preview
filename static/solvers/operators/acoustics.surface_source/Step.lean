import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 5, [
    .bin .mul 3 5,
    .bin .mul 1 3,
    .bin .mul 2 4,
    .bin .add 9 10,
    .bin .mul 6 11,
    .bin .mul 0 8,
    .bin .mul 7 7,
    .una .rcp 14,
    .bin .mul 13 15,
    .bin .sub 12 16,
    .bin .mul 0 3,
    .bin .mul 6 8,
    .bin .mul 1 19,
    .bin .sub 18 20,
    .bin .mul 0 4,
    .bin .mul 2 19,
    .bin .sub 22 23,
    .lit 0xc070000000000000 (-256) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4050000000000000 (64) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4080000000000000 (512) 1],
  [17, 21, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 27⟩, ⟨.le, 1, 28⟩, ⟨.ge, 2, 27⟩, ⟨.le, 2, 28⟩, ⟨.ge, 3, 27⟩, ⟨.le, 3, 28⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 28⟩, ⟨.ge, 5, 29⟩, ⟨.le, 5, 30⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 31⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 32⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 94, 118, 33, [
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
    .ldF 115 7 0,
    .ldF 116 7 8,
    .ldF 117 7 16,
    .cvta 12 2,
    .madw 14 1 40 12,
    .ldF 22 14 0,
    .ldF 23 14 8,
    .ldF 24 14 16,
    .ldF 25 14 24,
    .ldF 26 14 32,
    .bin .mul 27 22 24,
    .bin .mul 30 26 26,
    .una .rcp 33 30,
    .bin .mul 35 25 27,
    .immF 43 13830554455654793216,
    .bit .ge 15 22 43,
    .imm32 93 1,
    .and32 16 93 15,
    .immF 51 4607182418800017408,
    .bit .le 19 22 51,
    .and32 20 16 19,
    .bit .ge 23 23 43,
    .and32 24 20 23,
    .bit .le 27 23 51,
    .and32 28 24 27,
    .immF 47 0,
    .bit .ge 31 24 47,
    .and32 32 28 31,
    .immF 49 4634204016564240384,
    .bit .le 35 24 49,
    .and32 36 32 35,
    .bit .ge 39 25 51,
    .and32 40 36 39,
    .immF 53 4611686018427387904,
    .bit .le 43 25 53,
    .and32 44 40 43,
    .immF 55 4643211215818981376,
    .bit .ge 47 26 55,
    .and32 48 44 47,
    .immF 57 4647714815446351872,
    .bit .le 51 26 57,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 93 1,
    .imm32 91 0,
    .movF 112 117,
    .movF 113 116,
    .movF 114 115], .next⟩,
  ⟨some 3, true, [
    .and32 58 93 52,
    .bin .mul 58 113 22,
    .bin .mul 61 112 23,
    .bin .add 64 58 61,
    .bin .mul 67 25 64,
    .bin .mul 70 114 27,
    .bin .mul 73 70 33,
    .bin .sub 115 67 73,
    .bin .mul 79 114 22,
    .bin .mul 82 113 35,
    .bin .sub 116 79 82,
    .bin .mul 88 114 23,
    .bin .mul 91 112 35,
    .bin .sub 117 88 91,
    .immF 98 13866583252673757184,
    .bit .ge 61 114 98,
    .and32 62 58 61,
    .immF 100 4643211215818981376,
    .bit .le 65 114 100,
    .and32 66 62 65,
    .immF 106 13830554455654793216,
    .bit .ge 69 113 106,
    .and32 70 66 69,
    .immF 108 4607182418800017408,
    .bit .le 73 113 108,
    .and32 74 70 73,
    .bit .ge 77 112 106,
    .and32 78 74 77,
    .bit .le 81 112 108,
    .and32 93 78 81,
    .add32 91 91 1,
    .setpR .lt 3 91 8,
    .movF 112 117,
    .movF 113 116,
    .movF 114 115], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 21 3,
    .madw 23 1 24 21,
    .cvta 25 4,
    .madw 27 1 4 25,
    .stF 23 0 115,
    .stF 23 8 116,
    .stF 23 16 117,
    .st32 27 0 93], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 14, 15, 19, 25, 26, 27, 28, 29, 30, 31, 32],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 8, 14, 15, 19, 0, 6, 0, 0, 0, 7, 0, 8, 0, 9, 0, 0, 10, 0, 0, 11, 0, 12, 0, 0, 13, 0, 0, 14, 0, 0, 15, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(113, (.val 1)), (22, (.val 3)), (112, (.val 2)), (23, (.val 4)), (25, (.val 6)), (114, (.val 0)), (27, (.val 8)), (33, (.val 15)), (35, (.val 19))], [(93, (.flg true 0)), (52, (.flg false 65472)), (91, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(115, (.val 0)), (116, (.val 1)), (117, (.val 2))], [(1, .env), (93, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 u0 u1 u2 u3 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x26 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex8 : x8 = (u0 * u2))
    (ex9 : x9 = (s1 * u0))
    (ex10 : x10 = (s2 * u1))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (u3 * x11))
    (ex13 : x13 = (s0 * x8))
    (ex14 : x14 = (u4 * u4))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (x13 * x15))
    (ex17 : x17 = (x12 - x16))
    (ex26 : x26 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (g14 : x26 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 * u0))
    (ey1 : y1 = (s2 * u1))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u3 * y2))
    (ey4 : y4 = (u4 * u4))
    (ey5 : y5 = (y3 - x17))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = (u0 * u2))
    (ey8 : y8 = (s0 * y7))
    : y6 = y8 := by
  have h14 : (0:ℝ) ≤ -256 + u4 := by linear_combination g14 - ex26
  have h16 : x13 = s0*u0*u2 := by linear_combination ex13 + (s0)*ex8
  have h17 : x16 = s0*u0*u2*x15 := by linear_combination ex16 + (x15)*h16
  have h18 : x11 = s1*u0 + s2*u1 := by linear_combination ex11 + ex9 + ex10
  have h19 : x12 = s1*u0*u3 + s2*u1*u3 := by linear_combination ex12 + (u3)*h18
  have h20 : x17 = -s0*u0*u2*x15 + s1*u0*u3 + s2*u1*u3 := by linear_combination ex17 + h19 - h17
  have h21 : y2 = s1*u0 + s2*u1 := by linear_combination ey2 + ey0 + ey1
  have h22 : y3 = s1*u0*u3 + s2*u1*u3 := by linear_combination ey3 + (u3)*h21
  have h23 : y5 = s0*u0*u2*x15 := by linear_combination ey5 + h22 - h20
  have h24 : y6 = s0*u0*u2*u4^(2:ℕ)*x15 := by linear_combination ey6 + (y5)*ey4 + (u4^(2:ℕ))*h23
  have h25 : y8 = s0*u0*u2 := by linear_combination ey8 + (s0)*ey7
  have h26 : (0:ℝ) < u4 := by linear_combination h14
  have h27 : (0:ℝ) < x14 := by linear_combination (mul_pos h26 h26) - ex14
  have h28 : (0:ℝ) < u4^(2:ℕ) := by linear_combination h27 + ex14
  have h29 : (u4^(2:ℕ))*x15 = 1 := by linear_combination (rcp_rel ex15 h27.ne') + (-x15)*ex14
  have h30 : 1 - u4^(2:ℕ)*x15 = 0 := zero_of_mul (pow_pos h28 1).ne' (by linear_combination ((-u4^(2:ℕ))*(u4^(2:ℕ))^(0:ℕ)*(((u4^(2:ℕ))*x15)^(0:ℕ)))*h29)
  have h31 : -s0*u0*u2 + s0*u0*u2*u4^(2:ℕ)*x15 = 0 := by linear_combination (-s0*u0*u2)*h30
  have h32 : y6 = y8 := by linear_combination h24 - h25 + h31
  exact h32

/-- mass balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((u 4) * (u 4)) * (((u 3) * (((s 1) * (u 0)) + ((s 2) * (u 1)))) - (n 0))) = ((s 0) * ((u 0) * (u 2)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 5 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 26) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 3 5) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 6 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 18 26 (.lit 0x4070000000000000 (256) 1) rfl rfl) (h.get 14 ⟨.ge, 7, 26⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 u0 u1 u2 u3 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex8 : x8 = (u0 * u2))
    (ex9 : x9 = (s1 * u0))
    (ex10 : x10 = (s2 * u1))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (u3 * x11))
    (ex13 : x13 = (s0 * x8))
    (ex14 : x14 = (u4 * u4))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (x13 * x15))
    (ex17 : x17 = (x12 - x16))
    (ex18 : x18 = (s0 * u0))
    (ex19 : x19 = (u3 * x8))
    (ex20 : x20 = (s1 * x19))
    (ex21 : x21 = (x18 - x20))
    (ex22 : x22 = (s0 * u1))
    (ex23 : x23 = (s2 * x19))
    (ex24 : x24 = (x22 - x23))
    (ex26 : x26 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (g14 : x26 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u2))
    (ey1 : y1 = (u4 * u4))
    (ey2 : y2 = (x21 * u0))
    (ey3 : y3 = (x24 * u1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x17 * y0))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (y1 * y6))
    (ey8 : y8 = (u0 * u0))
    (ey9 : y9 = (u1 * u1))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (y1 * y10))
    (ey12 : y12 = (y0 * y0))
    (ey13 : y13 = (y11 - y12))
    (ey14 : y14 = (s0 * y13))
    : y7 = y14 := by
  have h14 : (0:ℝ) ≤ -256 + u4 := by linear_combination g14 - ex26
  have h16 : x11 = s1*u0 + s2*u1 := by linear_combination ex11 + ex9 + ex10
  have h17 : x12 = s1*u0*u3 + s2*u1*u3 := by linear_combination ex12 + (u3)*h16
  have h18 : x13 = s0*u0*u2 := by linear_combination ex13 + (s0)*ex8
  have h19 : x16 = s0*u0*u2*x15 := by linear_combination ex16 + (x15)*h18
  have h20 : x17 = -s0*u0*u2*x15 + s1*u0*u3 + s2*u1*u3 := by linear_combination ex17 + h17 - h19
  have h21 : x19 = u0*u2*u3 := by linear_combination ex19 + (u3)*ex8
  have h22 : x20 = s1*u0*u2*u3 := by linear_combination ex20 + (s1)*h21
  have h23 : x21 = s0*u0 - s1*u0*u2*u3 := by linear_combination ex21 + ex18 - h22
  have h24 : x23 = s2*u0*u2*u3 := by linear_combination ex23 + (s2)*h21
  have h25 : x24 = s0*u1 - s2*u0*u2*u3 := by linear_combination ex24 + ex22 - h24
  have h26 : y2 = s0*u0^(2:ℕ) - s1*u0^(2:ℕ)*u2*u3 := by linear_combination ey2 + (u0)*h23
  have h27 : y3 = s0*u1^(2:ℕ) - s2*u0*u1*u2*u3 := by linear_combination ey3 + (u1)*h25
  have h28 : y4 = s0*u0^(2:ℕ) + s0*u1^(2:ℕ) - s1*u0^(2:ℕ)*u2*u3 - s2*u0*u1*u2*u3 := by linear_combination ey4 + h26 + h27
  have h29 : y5 = -s0*u0^(2:ℕ)*u2^(2:ℕ)*x15 + s1*u0^(2:ℕ)*u2*u3 + s2*u0*u1*u2*u3 := by linear_combination ey5 + (y0)*h20 + (-s0*u0*u2*x15 + s1*u0*u3 + s2*u1*u3)*ey0
  have h30 : y6 = s0*u0^(2:ℕ) - s0*u0^(2:ℕ)*u2^(2:ℕ)*x15 + s0*u1^(2:ℕ) := by linear_combination ey6 + h28 + h29
  have h31 : y10 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey10 + ey8 + ey9
  have h32 : y11 = u0^(2:ℕ)*u4^(2:ℕ) + u1^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey11 + (y10)*ey1 + (u4^(2:ℕ))*h31
  have h33 : y12 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey12 + (y0)*ey0 + (u0*u2)*ey0
  have h34 : y13 = -u0^(2:ℕ)*u2^(2:ℕ) + u0^(2:ℕ)*u4^(2:ℕ) + u1^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey13 + h32 - h33
  have h35 : y7 = -s0*u0^(2:ℕ)*u2^(2:ℕ)*u4^(2:ℕ)*x15 + s0*u0^(2:ℕ)*u4^(2:ℕ) + s0*u1^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey7 + (y6)*ey1 + (u4^(2:ℕ))*h30
  have h36 : y14 = -s0*u0^(2:ℕ)*u2^(2:ℕ) + s0*u0^(2:ℕ)*u4^(2:ℕ) + s0*u1^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey14 + (s0)*h34
  have h37 : (0:ℝ) < u4 := by linear_combination h14
  have h38 : (0:ℝ) < x14 := by linear_combination (mul_pos h37 h37) - ex14
  have h39 : (0:ℝ) < u4^(2:ℕ) := by linear_combination h38 + ex14
  have h40 : (u4^(2:ℕ))*x15 = 1 := by linear_combination (rcp_rel ex15 h38.ne') + (-x15)*ex14
  have h41 : 1 - u4^(2:ℕ)*x15 = 0 := zero_of_mul (pow_pos h39 1).ne' (by linear_combination ((-u4^(2:ℕ))*(u4^(2:ℕ))^(0:ℕ)*(((u4^(2:ℕ))*x15)^(0:ℕ)))*h40)
  have h42 : s0*u0^(2:ℕ)*u2^(2:ℕ) - s0*u0^(2:ℕ)*u2^(2:ℕ)*u4^(2:ℕ)*x15 = 0 := by linear_combination (s0*u0^(2:ℕ)*u2^(2:ℕ))*h41
  have h43 : y7 = y14 := by linear_combination h35 - h36 + h42
  exact h43

/-- normal momentum and mass balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((u 4) * (u 4)) * ((((n 1) * (u 0)) + ((n 2) * (u 1))) + ((n 0) * ((u 0) * (u 2))))) = ((s 0) * ((((u 4) * (u 4)) * (((u 0) * (u 0)) + ((u 1) * (u 1)))) - (((u 0) * (u 2)) * ((u 0) * (u 2)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 26) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 3 5) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 6 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 1 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .sub 18 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 0 4) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 2 19) rfl rfl) (Graph.row wf s u 16 24 (.bin .sub 22 23) rfl rfl) (Graph.row wf s u 18 26 (.lit 0x4070000000000000 (256) 1) rfl rfl) (h.get 14 ⟨.ge, 7, 26⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 s1 s2 u0 u1 u2 u3 x8 x18 x19 x20 x21 x22 x23 x24 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex8 : x8 = (u0 * u2))
    (ex18 : x18 = (s0 * u0))
    (ex19 : x19 = (u3 * x8))
    (ex20 : x20 = (s1 * x19))
    (ex21 : x21 = (x18 - x20))
    (ex22 : x22 = (s0 * u1))
    (ex23 : x23 = (s2 * x19))
    (ex24 : x24 = (x22 - x23))
    (ey0 : y0 = (x24 * u0))
    (ey1 : y1 = (x21 * u1))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (u0 * u2))
    (ey4 : y4 = (u3 * y3))
    (ey5 : y5 = (s1 * u1))
    (ey6 : y6 = (s2 * u0))
    (ey7 : y7 = (y5 - y6))
    (ey8 : y8 = (y4 * y7))
    : y2 = y8 := by
  have h14 : x19 = u0*u2*u3 := by linear_combination ex19 + (u3)*ex8
  have h15 : x20 = s1*u0*u2*u3 := by linear_combination ex20 + (s1)*h14
  have h16 : x21 = s0*u0 - s1*u0*u2*u3 := by linear_combination ex21 + ex18 - h15
  have h17 : x23 = s2*u0*u2*u3 := by linear_combination ex23 + (s2)*h14
  have h18 : x24 = s0*u1 - s2*u0*u2*u3 := by linear_combination ex24 + ex22 - h17
  have h19 : y0 = s0*u0*u1 - s2*u0^(2:ℕ)*u2*u3 := by linear_combination ey0 + (u0)*h18
  have h20 : y1 = s0*u0*u1 - s1*u0*u1*u2*u3 := by linear_combination ey1 + (u1)*h16
  have h21 : y7 = s1*u1 - s2*u0 := by linear_combination ey7 + ey5 - ey6
  have h22 : y2 = s1*u0*u1*u2*u3 - s2*u0^(2:ℕ)*u2*u3 := by linear_combination ey2 + h19 - h20
  have h23 : y4 = u0*u2*u3 := by linear_combination ey4 + (u3)*ey3
  have h24 : y8 = s1*u0*u1*u2*u3 - s2*u0^(2:ℕ)*u2*u3 := by linear_combination ey8 + (y7)*h23 + (u0*u2*u3)*h21
  have h25 : y2 = y8 := by linear_combination h22 - h24
  exact h25

/-- tangential momentum balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 2) * (u 0)) - ((n 1) * (u 1))) = (((u 3) * ((u 0) * (u 2))) * (((s 1) * (u 1)) - ((s 2) * (u 0))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 8) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 3 5) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 0 3) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 1 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .sub 18 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 0 4) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 2 19) rfl rfl) (Graph.row wf s u 16 24 (.bin .sub 22 23) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 s1 s2 u0 u1 u2 u3 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x27 x28 x29 x30 x31 y0 y1 y2 : ℝ)
    (ex8 : x8 = (u0 * u2))
    (ex9 : x9 = (s1 * u0))
    (ex10 : x10 = (s2 * u1))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (u3 * x11))
    (ex13 : x13 = (s0 * x8))
    (ex14 : x14 = (u4 * u4))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (x13 * x15))
    (ex17 : x17 = (x12 - x16))
    (ex25 : x25 = ((-256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((64:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x25 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x26 + ((0:ℕ):ℝ)/2^0)
    (g2 : x27 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g4 : x27 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g6 : x27 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g7 : u0 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g8 : x27 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g9 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g10 : x29 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g11 : u2 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g12 : x28 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g13 : u3 ≤ x31 + ((0:ℕ):ℝ)/2^0)
    (g14 : x26 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-17:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x17 * y1))
    : y0 ≤ y2 := by
  have h0 : (0:ℝ) ≤ 256 + s0 := by linear_combination g0 - ex25
  have h1 : (0:ℝ) ≤ 256 - s0 := by linear_combination g1 + ex26
  have h2 : (0:ℝ) ≤ 1 + s1 := by linear_combination g2 - ex27
  have h3 : (0:ℝ) ≤ 1 - s1 := by linear_combination g3 + ex28
  have h4 : (0:ℝ) ≤ 1 + s2 := by linear_combination g4 - ex27
  have h5 : (0:ℝ) ≤ 1 - s2 := by linear_combination g5 + ex28
  have h6 : (0:ℝ) ≤ 1 + u0 := by linear_combination g6 - ex27
  have h7 : (0:ℝ) ≤ 1 - u0 := by linear_combination g7 + ex28
  have h8 : (0:ℝ) ≤ 1 + u1 := by linear_combination g8 - ex27
  have h9 : (0:ℝ) ≤ 1 - u1 := by linear_combination g9 + ex28
  have h10 : (0:ℝ) ≤ u2 := by linear_combination g10 - ex29
  have h11 : (0:ℝ) ≤ 64 - u2 := by linear_combination g11 + ex30
  have h12 : (0:ℝ) ≤ -1 + u3 := by linear_combination g12 - ex28
  have h13 : (0:ℝ) ≤ 2 - u3 := by linear_combination g13 + ex31
  have h14 : (0:ℝ) ≤ -256 + u4 := by linear_combination g14 - ex26
  have h16 : x11 = s1*u0 + s2*u1 := by linear_combination ex11 + ex9 + ex10
  have h17 : x12 = s1*u0*u3 + s2*u1*u3 := by linear_combination ex12 + (u3)*h16
  have h18 : x13 = s0*u0*u2 := by linear_combination ex13 + (s0)*ex8
  have h19 : x16 = s0*u0*u2*x15 := by linear_combination ex16 + (x15)*h18
  have h20 : x17 = -s0*u0*u2*x15 + s1*u0*u3 + s2*u1*u3 := by linear_combination ex17 + h17 - h19
  have h21 : y2 = -4*s0*u0*u2*x15 + 4*s1*u0*u3 + 4*s2*u1*u3 := by linear_combination ey2 + (y1)*h20 + (-s0*u0*u2*x15 + s1*u0*u3 + s2*u1*u3)*ey1
  have h22 : (0:ℝ) < u4 := by linear_combination h14
  have h23 : (0:ℝ) < x14 := by linear_combination (mul_pos h22 h22) - ex14
  have h24 : (0:ℝ) < u4^(2:ℕ) := by linear_combination h23 + ex14
  have h25 : (u4^(2:ℕ))*x15 = 1 := by linear_combination (rcp_rel ex15 h23.ne') + (-x15)*ex14
  have h26 : (0:ℝ) < u3 := by linear_combination h12
  have h27 : (0:ℝ) ≤ -4*s0*u0*u2 + 4*s1*u0*u3*u4^(2:ℕ) + 4*s2*u1*u3*u4^(2:ℕ) + 17*u4^(2:ℕ) := by linear_combination 1/64*(mul_nonneg (pow_pos h22 2).le h11) + 8*(mul_nonneg (pow_pos h22 2).le h13) + 4*(mul_nonneg h10 h14) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h2 h6)) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h3 h7)) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h4 h8)) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h5 h9)) + 2*(mul_nonneg h10 (mul_nonneg h0 h7)) + 2*(mul_nonneg h10 (mul_nonneg h1 h6)) + 1/64*(mul_nonneg (mul_nonneg h10 h22.le) h14)
  have h28 : (0:ℝ) ≤ 17 - 4*s0*u0*u2*x15 + 4*s1*u0*u3 + 4*s2*u1*u3 := nonneg_of_mul (pow_pos h24 1) (by linear_combination h27 + (-((-4*s0*u0*u2)*(u4^(2:ℕ))^(0:ℕ)*(((u4^(2:ℕ))*x15)^(0:ℕ))))*h25)
  have h29 : y0 ≤ y2 := by linear_combination h28 + ey0 - h21
  exact h29

/-- mass source lower bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (-17:ℝ) ≤ ((n 0) * (4:ℝ))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (-17:ℝ) (4:ℝ) _ (Graph.row wf s u 0 8 (.bin .mul 3 5) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 6 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 17 25 (.lit 0xc070000000000000 (-256) 1) rfl rfl) (Graph.row wf s u 18 26 (.lit 0x4070000000000000 (256) 1) rfl rfl) (Graph.row wf s u 19 27 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 20 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 21 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 30 (.lit 0x4050000000000000 (64) 1) rfl rfl) (Graph.row wf s u 23 31 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 25⟩ rfl) (h.get 1 ⟨.le, 0, 26⟩ rfl) (h.get 2 ⟨.ge, 1, 27⟩ rfl) (h.get 3 ⟨.le, 1, 28⟩ rfl) (h.get 4 ⟨.ge, 2, 27⟩ rfl) (h.get 5 ⟨.le, 2, 28⟩ rfl) (h.get 6 ⟨.ge, 3, 27⟩ rfl) (h.get 7 ⟨.le, 3, 28⟩ rfl) (h.get 8 ⟨.ge, 4, 27⟩ rfl) (h.get 9 ⟨.le, 4, 28⟩ rfl) (h.get 10 ⟨.ge, 5, 29⟩ rfl) (h.get 11 ⟨.le, 5, 30⟩ rfl) (h.get 12 ⟨.ge, 6, 28⟩ rfl) (h.get 13 ⟨.le, 6, 31⟩ rfl) (h.get 14 ⟨.ge, 7, 26⟩ rfl) (by norm_num) (by norm_num) rfl

theorem core4 (s0 s1 s2 u0 u1 u2 u3 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x27 x28 x29 x30 x31 y0 y1 y2 : ℝ)
    (ex8 : x8 = (u0 * u2))
    (ex9 : x9 = (s1 * u0))
    (ex10 : x10 = (s2 * u1))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (u3 * x11))
    (ex13 : x13 = (s0 * x8))
    (ex14 : x14 = (u4 * u4))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (x13 * x15))
    (ex17 : x17 = (x12 - x16))
    (ex25 : x25 = ((-256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((64:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x25 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x26 + ((0:ℕ):ℝ)/2^0)
    (g2 : x27 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g4 : x27 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g6 : x27 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g7 : u0 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g8 : x27 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g9 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g10 : x29 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g11 : u2 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g12 : x28 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g13 : u3 ≤ x31 + ((0:ℕ):ℝ)/2^0)
    (g14 : x26 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x17 * y0))
    (ey2 : y2 = ((17:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h0 : (0:ℝ) ≤ 256 + s0 := by linear_combination g0 - ex25
  have h1 : (0:ℝ) ≤ 256 - s0 := by linear_combination g1 + ex26
  have h2 : (0:ℝ) ≤ 1 + s1 := by linear_combination g2 - ex27
  have h3 : (0:ℝ) ≤ 1 - s1 := by linear_combination g3 + ex28
  have h4 : (0:ℝ) ≤ 1 + s2 := by linear_combination g4 - ex27
  have h5 : (0:ℝ) ≤ 1 - s2 := by linear_combination g5 + ex28
  have h6 : (0:ℝ) ≤ 1 + u0 := by linear_combination g6 - ex27
  have h7 : (0:ℝ) ≤ 1 - u0 := by linear_combination g7 + ex28
  have h8 : (0:ℝ) ≤ 1 + u1 := by linear_combination g8 - ex27
  have h9 : (0:ℝ) ≤ 1 - u1 := by linear_combination g9 + ex28
  have h10 : (0:ℝ) ≤ u2 := by linear_combination g10 - ex29
  have h11 : (0:ℝ) ≤ 64 - u2 := by linear_combination g11 + ex30
  have h12 : (0:ℝ) ≤ -1 + u3 := by linear_combination g12 - ex28
  have h13 : (0:ℝ) ≤ 2 - u3 := by linear_combination g13 + ex31
  have h14 : (0:ℝ) ≤ -256 + u4 := by linear_combination g14 - ex26
  have h16 : x11 = s1*u0 + s2*u1 := by linear_combination ex11 + ex9 + ex10
  have h17 : x12 = s1*u0*u3 + s2*u1*u3 := by linear_combination ex12 + (u3)*h16
  have h18 : x13 = s0*u0*u2 := by linear_combination ex13 + (s0)*ex8
  have h19 : x16 = s0*u0*u2*x15 := by linear_combination ex16 + (x15)*h18
  have h20 : x17 = -s0*u0*u2*x15 + s1*u0*u3 + s2*u1*u3 := by linear_combination ex17 + h17 - h19
  have h21 : y1 = -4*s0*u0*u2*x15 + 4*s1*u0*u3 + 4*s2*u1*u3 := by linear_combination ey1 + (y0)*h20 + (-s0*u0*u2*x15 + s1*u0*u3 + s2*u1*u3)*ey0
  have h22 : (0:ℝ) < u4 := by linear_combination h14
  have h23 : (0:ℝ) < x14 := by linear_combination (mul_pos h22 h22) - ex14
  have h24 : (0:ℝ) < u4^(2:ℕ) := by linear_combination h23 + ex14
  have h25 : (u4^(2:ℕ))*x15 = 1 := by linear_combination (rcp_rel ex15 h23.ne') + (-x15)*ex14
  have h26 : (0:ℝ) < u3 := by linear_combination h12
  have h27 : (0:ℝ) ≤ 4*s0*u0*u2 - 4*s1*u0*u3*u4^(2:ℕ) - 4*s2*u1*u3*u4^(2:ℕ) + 17*u4^(2:ℕ) := by linear_combination 1/64*(mul_nonneg (pow_pos h22 2).le h11) + 8*(mul_nonneg (pow_pos h22 2).le h13) + 4*(mul_nonneg h10 h14) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h2 h7)) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h3 h6)) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h4 h9)) + 2*(mul_nonneg (mul_pos h26 (pow_pos h22 2)).le (mul_nonneg h5 h8)) + 2*(mul_nonneg h10 (mul_nonneg h0 h6)) + 2*(mul_nonneg h10 (mul_nonneg h1 h7)) + 1/64*(mul_nonneg (mul_nonneg h10 h22.le) h14)
  have h28 : (0:ℝ) ≤ 17 + 4*s0*u0*u2*x15 - 4*s1*u0*u3 - 4*s2*u1*u3 := nonneg_of_mul (pow_pos h24 1) (by linear_combination h27 + (-((4*s0*u0*u2)*(u4^(2:ℕ))^(0:ℕ)*(((u4^(2:ℕ))*x15)^(0:ℕ))))*h25)
  have h29 : y1 ≤ y2 := by linear_combination h28 + h21 - ey2
  exact h29

/-- mass source upper bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 0) * (4:ℝ)) ≤ (17:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (4:ℝ) _ (17:ℝ) (Graph.row wf s u 0 8 (.bin .mul 3 5) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 6 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 17 25 (.lit 0xc070000000000000 (-256) 1) rfl rfl) (Graph.row wf s u 18 26 (.lit 0x4070000000000000 (256) 1) rfl rfl) (Graph.row wf s u 19 27 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 20 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 21 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 30 (.lit 0x4050000000000000 (64) 1) rfl rfl) (Graph.row wf s u 23 31 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 25⟩ rfl) (h.get 1 ⟨.le, 0, 26⟩ rfl) (h.get 2 ⟨.ge, 1, 27⟩ rfl) (h.get 3 ⟨.le, 1, 28⟩ rfl) (h.get 4 ⟨.ge, 2, 27⟩ rfl) (h.get 5 ⟨.le, 2, 28⟩ rfl) (h.get 6 ⟨.ge, 3, 27⟩ rfl) (h.get 7 ⟨.le, 3, 28⟩ rfl) (h.get 8 ⟨.ge, 4, 27⟩ rfl) (h.get 9 ⟨.le, 4, 28⟩ rfl) (h.get 10 ⟨.ge, 5, 29⟩ rfl) (h.get 11 ⟨.le, 5, 30⟩ rfl) (h.get 12 ⟨.ge, 6, 28⟩ rfl) (h.get 13 ⟨.le, 6, 31⟩ rfl) (h.get 14 ⟨.ge, 7, 26⟩ rfl) (by norm_num) rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 25])
def gStep : StepCert := ⟨100, gPlan, [(0, 573441, 68), (1, 524289, 62), (2, 524289, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(573441, 68), (524289, 62), (524289, 62)], [], 1, [(573441, 68), (524289, 62), (524289, 62)], []⟩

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
def stepSource : Source := ⟨3, 5, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 3 5,
    .bin .mul 1 3,
    .bin .mul 2 4,
    .bin .add 9 10,
    .bin .mul 6 11,
    .bin .mul 0 8,
    .bin .mul 7 7,
    .una .rcp 14,
    .bin .mul 13 15,
    .bin .sub 12 16,
    .bin .mul 0 3,
    .bin .mul 6 8,
    .bin .mul 1 19,
    .bin .sub 18 20,
    .bin .mul 0 4,
    .bin .mul 2 19,
    .bin .sub 22 23,
    .lit 0xc070000000000000 (-256) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4050000000000000 (64) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4080000000000000 (512) 1],
  [17, 21, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 27⟩, ⟨.le, 1, 28⟩, ⟨.ge, 2, 27⟩, ⟨.le, 2, 28⟩, ⟨.ge, 3, 27⟩, ⟨.le, 3, 28⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 28⟩, ⟨.ge, 5, 29⟩, ⟨.le, 5, 30⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 31⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 32⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
