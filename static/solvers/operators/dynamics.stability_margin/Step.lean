import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 9, [
    .bin .mul 2 8,
    .bin .add 0 11,
    .bin .mul 3 7,
    .bin .add 1 13,
    .bin .mul 7 7,
    .bin .mul 4 15,
    .bin .add 14 16,
    .bin .mul 5 9,
    .bin .add 17 18,
    .bin .mul 6 10,
    .bin .add 19 20,
    .lit 0xc410000000000000 (-73786976294838206464) 1,
    .lit 0x4410000000000000 (73786976294838206464) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2],
  [12, 21], [⟨.ge, 0, 22⟩, ⟨.le, 0, 23⟩, ⟨.ge, 1, 22⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 22⟩, ⟨.le, 4, 23⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩, ⟨.ge, 6, 22⟩, ⟨.le, 6, 23⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩, ⟨.ge, 8, 26⟩, ⟨.le, 8, 27⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 27⟩, ⟨.ge, 10, 26⟩, ⟨.le, 10, 27⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 118, 108, 35, [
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
    .ldF 106 7 0,
    .ldF 107 7 8,
    .cvta 11 2,
    .madw 13 1 72 11,
    .ldF 16 13 0,
    .ldF 17 13 8,
    .ldF 18 13 16,
    .ldF 19 13 24,
    .ldF 20 13 32,
    .ldF 21 13 40,
    .ldF 22 13 48,
    .ldF 23 13 56,
    .ldF 24 13 64,
    .bin .mul 25 16 22,
    .bin .mul 28 17 21,
    .bin .mul 31 21 21,
    .bin .mul 34 18 31,
    .bin .mul 37 19 23,
    .bin .mul 40 20 24,
    .immF 60 14127792031061245952,
    .bit .ge 15 16 60,
    .imm32 117 1,
    .and32 16 117 15,
    .immF 62 4904419994206470144,
    .bit .le 19 16 62,
    .and32 20 16 19,
    .bit .ge 23 17 60,
    .and32 24 20 23,
    .bit .le 27 17 62,
    .and32 28 24 27,
    .bit .ge 31 18 60,
    .and32 32 28 31,
    .bit .le 35 18 62,
    .and32 36 32 35,
    .bit .ge 39 19 60,
    .and32 40 36 39,
    .bit .le 43 19 62,
    .and32 44 40 43,
    .bit .ge 47 20 60,
    .and32 48 44 47,
    .bit .le 51 20 62,
    .and32 52 48 51,
    .immF 64 4593671619917905920,
    .bit .ge 55 21 64,
    .and32 56 52 55,
    .immF 66 4643211215818981376,
    .bit .le 59 21 66,
    .and32 60 56 59,
    .immF 76 13826050856027422720,
    .bit .ge 63 22 76,
    .and32 64 60 63,
    .immF 78 4602678819172646912,
    .bit .le 67 22 78,
    .and32 68 64 67,
    .bit .ge 71 23 76,
    .and32 72 68 71,
    .bit .le 75 23 78,
    .and32 76 72 75,
    .bit .ge 79 24 76,
    .and32 80 76 79,
    .bit .le 83 24 78,
    .and32 84 80 83,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 117 1,
    .imm32 115 0,
    .movF 104 107,
    .movF 105 106], .next⟩,
  ⟨some 3, true, [
    .and32 90 117 84,
    .bin .add 106 105 25,
    .bin .add 82 104 28,
    .bin .add 85 82 34,
    .bin .add 88 85 37,
    .bin .add 107 88 40,
    .immF 99 14127792031061245952,
    .bit .ge 93 105 99,
    .and32 94 90 93,
    .immF 101 4904419994206470144,
    .bit .le 97 105 101,
    .and32 98 94 97,
    .bit .ge 101 104 99,
    .and32 102 98 101,
    .bit .le 105 104 101,
    .and32 117 102 105,
    .add32 115 115 1,
    .setpR .lt 3 115 8,
    .movF 104 107,
    .movF 105 106], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 24 3,
    .madw 26 1 16 24,
    .cvta 28 4,
    .madw 30 1 4 28,
    .stF 26 0 106,
    .stF 26 8 107,
    .st32 30 0 117], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 20, 0, 4, 0, 0, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0, 14, 0, 0, 15, 0, 0, 16, 0, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 0],
  [0, 0, 0, 0],
  [0, 12, 14, 17, 19, 21, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(105, (.val 0)), (25, (.val 11)), (104, (.val 1)), (28, (.val 13)), (34, (.val 16)), (37, (.val 18)), (40, (.val 20))], [(117, (.flg true 0)), (84, (.flg false 4194288)), (115, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(106, (.val 0)), (107, (.val 1))], [(1, .env), (117, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u6 x11 x12 y0 y1 : ℝ)
    (ex11 : x11 = (u0 * u6))
    (ex12 : x12 = (s0 + x11))
    (ey0 : y0 = (x12 - s0))
    (ey1 : y1 = (u0 * u6))
    : y0 = y1 := by
  have h6 : x12 = s0 + u0*u6 := by linear_combination ex12 + ex11
  have h7 : y0 = u0*u6 := by linear_combination ey0 + h6
  have h8 : y0 = y1 := by linear_combination h7 - ey1
  exact h8

/-- dry mass balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = ((u 0) * (u 6))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 6 8 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 2) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) _ _ (Graph.row wf s u 0 11 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 1 12 (.bin .add 0 11) rfl rfl) rfl rfl

theorem core1 (s1 u1 u2 u3 u4 u5 u7 u8 x13 x14 x15 x16 x17 x18 x19 x20 x21 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex13 : x13 = (u1 * u5))
    (ex14 : x14 = (s1 + x13))
    (ex15 : x15 = (u5 * u5))
    (ex16 : x16 = (u2 * x15))
    (ex17 : x17 = (x14 + x16))
    (ex18 : x18 = (u3 * u7))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (u4 * u8))
    (ex21 : x21 = (x19 + x20))
    (ey0 : y0 = (u3 * u7))
    (ey1 : y1 = (u4 * u8))
    (ey2 : y2 = (x21 - s1))
    (ey3 : y3 = (y2 - y0))
    (ey4 : y4 = (y3 - y1))
    (ey5 : y5 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (u5 * y5))
    (ey7 : y7 = (u2 * y6))
    (ey8 : y8 = (u1 + y7))
    (ey9 : y9 = (u5 * y8))
    (ey10 : y10 = (y9 - y4))
    (ey11 : y11 = (u5 * u5))
    (ey12 : y12 = (u2 * y11))
    : y10 = y12 := by
  have h16 : x14 = s1 + u1*u5 := by linear_combination ex14 + ex13
  have h17 : x16 = u2*u5^(2:ℕ) := by linear_combination ex16 + (u2)*ex15
  have h18 : x17 = s1 + u1*u5 + u2*u5^(2:ℕ) := by linear_combination ex17 + h16 + h17
  have h19 : x19 = s1 + u1*u5 + u2*u5^(2:ℕ) + u3*u7 := by linear_combination ex19 + h18 + ex18
  have h20 : x21 = s1 + u1*u5 + u2*u5^(2:ℕ) + u3*u7 + u4*u8 := by linear_combination ex21 + h19 + ex20
  have h21 : y2 = u1*u5 + u2*u5^(2:ℕ) + u3*u7 + u4*u8 := by linear_combination ey2 + h20
  have h22 : y3 = u1*u5 + u2*u5^(2:ℕ) + u4*u8 := by linear_combination ey3 + h21 - ey0
  have h23 : y4 = u1*u5 + u2*u5^(2:ℕ) := by linear_combination ey4 + h22 - ey1
  have h24 : y6 = 2*u5 := by linear_combination ey6 + (u5)*ey5
  have h25 : y7 = 2*u2*u5 := by linear_combination ey7 + (u2)*h24
  have h26 : y8 = u1 + 2*u2*u5 := by linear_combination ey8 + h25
  have h27 : y9 = u1*u5 + 2*u2*u5^(2:ℕ) := by linear_combination ey9 + (u5)*h26
  have h28 : y10 = u2*u5^(2:ℕ) := by linear_combination ey10 + h27 - h23
  have h29 : y12 = u2*u5^(2:ℕ) := by linear_combination ey12 + (u2)*ey11
  have h30 : y10 = y12 := by linear_combination h28 - h29
  exact h30

/-- quadratic speed residual -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((u 5) * ((u 1) + ((u 2) * ((u 5) * (2:ℝ))))) - ((((n 1) - (s 1)) - ((u 3) * (u 7))) - ((u 4) * (u 8)))) = ((u 2) * ((u 5) * (u 5)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 5 7 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 3 5 rfl rfl), ← (Graph.input wf s u 7 9 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl), ← (Graph.input wf s u 8 10 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 2 13 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 3 14 (.bin .add 1 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 5 16 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 6 17 (.bin .add 14 16) rfl rfl) (Graph.row wf s u 7 18 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 8 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 10 21 (.bin .add 19 20) rfl rfl) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 u0 u6 x11 x12 x26 x27 y0 y1 y2 y3 y4 : ℝ)
    (ex11 : x11 = (u0 * u6))
    (ex12 : x12 = (s0 + x11))
    (ex26 : x26 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex27 : x27 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g16 : x26 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g17 : u6 ≤ x27 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x12 - s0))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (u0 * u0))
    : y3 ≤ y4 := by
  have h4 : (0:ℝ) ≤ 1/2 + u6 := by linear_combination g16 - ex26
  have h5 : (0:ℝ) ≤ 1/2 - u6 := by linear_combination g17 + ex27
  have h6 : x12 = s0 + u0*u6 := by linear_combination ex12 + ex11
  have h7 : y0 = u0*u6 := by linear_combination ey0 + h6
  have h8 : y1 = u0^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey1 + (y0)*h7 + (u0*u6)*h7
  have h9 : y3 = 4*u0^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey3 + (y2)*h8 + (u0^(2:ℕ)*u6^(2:ℕ))*ey2
  have h10 : (0:ℝ) ≤ 2 - 4*u6 := by linear_combination 4*h5
  have h11 : (0:ℝ) ≤ 1 - 4*u6^(2:ℕ) := by linear_combination (mul_nonneg h4 h10)
  have h12 : (0:ℝ) ≤ u0^(2:ℕ) - 4*u0^(2:ℕ)*u6^(2:ℕ) := by linear_combination (mul_nonneg (sq_nonneg (u0^(1:ℕ))) h11)
  have h13 : y3 ≤ y4 := by linear_combination h12 + h9 - ey4
  exact h13

/-- dry mass correction bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((n 0) - (s 0)) * ((n 0) - (s 0))) * (4:ℝ)) ≤ ((u 0) * (u 0))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 2) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 26) (g.valR s u 27) _ _ (4:ℝ) _ _ (Graph.row wf s u 0 11 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 1 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 15 26 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 16 ⟨.ge, 8, 26⟩ rfl) (h.get 17 ⟨.le, 8, 27⟩ rfl) rfl rfl (by norm_num) rfl rfl

theorem core3 (s1 u1 u2 u3 u4 u5 u7 u8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x27 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex13 : x13 = (u1 * u5))
    (ex14 : x14 = (s1 + x13))
    (ex15 : x15 = (u5 * u5))
    (ex16 : x16 = (u2 * x15))
    (ex17 : x17 = (x14 + x16))
    (ex18 : x18 = (u3 * u7))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (u4 * u8))
    (ex21 : x21 = (x19 + x20))
    (ex26 : x26 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex27 : x27 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g18 : x26 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g19 : u7 ≤ x27 + ((0:ℕ):ℝ)/2^0)
    (g20 : x26 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g21 : u8 ≤ x27 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x21 - s1))
    (ey1 : y1 = (u2 * u5))
    (ey2 : y2 = (u1 + y1))
    (ey3 : y3 = (u5 * y2))
    (ey4 : y4 = (y0 - y3))
    (ey5 : y5 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y4 * y4))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = (u3 * u3))
    (ey9 : y9 = (u4 * u4))
    (ey10 : y10 = (y8 + y9))
    : y7 ≤ y10 := by
  have h12 : (0:ℝ) ≤ 1/2 + u7 := by linear_combination g18 - ex26
  have h13 : (0:ℝ) ≤ 1/2 - u7 := by linear_combination g19 + ex27
  have h14 : (0:ℝ) ≤ 1/2 + u8 := by linear_combination g20 - ex26
  have h15 : (0:ℝ) ≤ 1/2 - u8 := by linear_combination g21 + ex27
  have h16 : x14 = s1 + u1*u5 := by linear_combination ex14 + ex13
  have h17 : x16 = u2*u5^(2:ℕ) := by linear_combination ex16 + (u2)*ex15
  have h18 : x17 = s1 + u1*u5 + u2*u5^(2:ℕ) := by linear_combination ex17 + h16 + h17
  have h19 : x19 = s1 + u1*u5 + u2*u5^(2:ℕ) + u3*u7 := by linear_combination ex19 + h18 + ex18
  have h20 : x21 = s1 + u1*u5 + u2*u5^(2:ℕ) + u3*u7 + u4*u8 := by linear_combination ex21 + h19 + ex20
  have h21 : y0 = u1*u5 + u2*u5^(2:ℕ) + u3*u7 + u4*u8 := by linear_combination ey0 + h20
  have h22 : y2 = u1 + u2*u5 := by linear_combination ey2 + ey1
  have h23 : y3 = u1*u5 + u2*u5^(2:ℕ) := by linear_combination ey3 + (u5)*h22
  have h24 : y4 = u3*u7 + u4*u8 := by linear_combination ey4 + h21 - h23
  have h25 : y6 = 2*u3*u4*u7*u8 + u3^(2:ℕ)*u7^(2:ℕ) + u4^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey6 + (y4)*h24 + (u3*u7 + u4*u8)*h24
  have h26 : y7 = 4*u3*u4*u7*u8 + 2*u3^(2:ℕ)*u7^(2:ℕ) + 2*u4^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey7 + (y6)*ey5 + (2)*h25
  have h27 : y10 = u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey10 + ey8 + ey9
  have h28 : (0:ℝ) ≤ -4*u3*u4*u7*u8 + u3^(2:ℕ) - 2*u3^(2:ℕ)*u7^(2:ℕ) + u4^(2:ℕ) - 2*u4^(2:ℕ)*u8^(2:ℕ) := by linear_combination 4*(mul_nonneg (sq_nonneg (u3^(1:ℕ))) (mul_nonneg h12 h13)) + 4*(mul_nonneg (sq_nonneg (u4^(1:ℕ))) (mul_nonneg h14 h15)) + 2*(sq_nonneg (u3*u7 - u4*u8))
  have h29 : y7 ≤ y10 := by linear_combination h28 + h26 - h27
  exact h29

/-- combined stiffness correction bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((((n 1) - (s 1)) - ((u 5) * ((u 1) + ((u 2) * (u 5))))) * (((n 1) - (s 1)) - ((u 5) * ((u 1) + ((u 2) * (u 5))))))) ≤ (((u 3) * (u 3)) + ((u 4) * (u 4)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 5 7 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 3 5 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) _ _ _ _ _ (2:ℝ) _ _ _ _ _ (Graph.row wf s u 2 13 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 3 14 (.bin .add 1 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 5 16 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 6 17 (.bin .add 14 16) rfl rfl) (Graph.row wf s u 7 18 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 8 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 10 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s u 15 26 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 18 ⟨.ge, 9, 26⟩ rfl) (h.get 19 ⟨.le, 9, 27⟩ rfl) (h.get 20 ⟨.ge, 10, 26⟩ rfl) (h.get 21 ⟨.le, 10, 27⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 11 17])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 5), (1, 2694897664, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 5), (2694897664, 0)], [], 1, [(524289, 5), (2694897664, 0)], []⟩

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
def stepSource : Source := ⟨2, 9, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .inp 8,
    .bin .mul 2 8,
    .bin .add 0 11,
    .bin .mul 3 7,
    .bin .add 1 13,
    .bin .mul 7 7,
    .bin .mul 4 15,
    .bin .add 14 16,
    .bin .mul 5 9,
    .bin .add 17 18,
    .bin .mul 6 10,
    .bin .add 19 20,
    .lit 0xc410000000000000 (-73786976294838206464) 1,
    .lit 0x4410000000000000 (73786976294838206464) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2],
  [12, 21], [⟨.ge, 0, 22⟩, ⟨.le, 0, 23⟩, ⟨.ge, 1, 22⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 22⟩, ⟨.le, 4, 23⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩, ⟨.ge, 6, 22⟩, ⟨.le, 6, 23⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩, ⟨.ge, 8, 26⟩, ⟨.le, 8, 27⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 27⟩, ⟨.ge, 10, 26⟩, ⟨.le, 10, 27⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
