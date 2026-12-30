import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 4, [
    .bin .mul 4 7,
    .una .rcp 5,
    .bin .mul 8 9,
    .bin .add 0 10,
    .bin .mul 4 6,
    .bin .mul 11 12,
    .bin .mul 9 13,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 14 15,
    .una .rcp 16,
    .bin .mul 11 17,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 4 19,
    .bin .mul 7 20,
    .bin .add 0 11,
    .bin .mul 21 22,
    .bin .add 1 23,
    .bin .mul 5 19,
    .bin .sub 11 18,
    .bin .mul 25 26,
    .bin .add 11 18,
    .bin .mul 27 28,
    .bin .add 2 29,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4060000000000000 (128) 1,
    .lit 0x3f10000000000000 (1) 16384,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3ee0000000000000 (1) 131072,
    .lit 0x3f00000000000000 (1) 32768],
  [18, 24, 30, 14], [⟨.ge, 0, 31⟩, ⟨.le, 0, 32⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 33⟩, ⟨.ge, 2, 31⟩, ⟨.le, 2, 33⟩, ⟨.ge, 4, 34⟩, ⟨.le, 4, 35⟩, ⟨.ge, 5, 36⟩, ⟨.le, 5, 37⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 39⟩, ⟨.ge, 7, 31⟩, ⟨.le, 7, 19⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 86, 129, 34, [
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
    .madw 7 1 32 5,
    .ldF 125 7 0,
    .ldF 126 7 8,
    .ldF 127 7 16,
    .ldF 128 7 24,
    .cvta 13 2,
    .madw 15 1 32 13,
    .ldF 25 15 0,
    .ldF 26 15 8,
    .ldF 27 15 16,
    .ldF 28 15 24,
    .bin .mul 29 25 28,
    .una .rcp 32 26,
    .bin .mul 34 29 32,
    .bin .mul 37 25 27,
    .immF 64 4602678819172646912,
    .bin .mul 40 25 64,
    .bin .mul 43 28 40,
    .bin .mul 46 26 64,
    .immF 50 4544132024016830464,
    .bit .ge 15 25 50,
    .imm32 85 1,
    .and32 16 85 15,
    .immF 52 4593671619917905920,
    .bit .le 19 25 52,
    .and32 20 16 19,
    .immF 54 4562146422526312448,
    .bit .ge 23 26 54,
    .and32 24 20 23,
    .immF 56 4571153621781053440,
    .bit .le 27 26 56,
    .and32 28 24 27,
    .immF 58 4530621225134718976,
    .bit .ge 31 27 58,
    .and32 32 28 31,
    .immF 60 4539628424389459968,
    .bit .le 35 27 60,
    .and32 36 32 35,
    .immF 62 0,
    .bit .ge 39 28 62,
    .and32 40 36 39,
    .bit .le 43 28 64,
    .and32 44 40 43,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 85 1,
    .imm32 83 0,
    .movF 122 127,
    .movF 123 126,
    .movF 124 125], .next⟩,
  ⟨some 3, true, [
    .and32 50 85 44,
    .bin .add 65 124 34,
    .bin .mul 68 65 37,
    .bin .mul 128 32 68,
    .immF 76 4607182418800017408,
    .bin .add 74 128 76,
    .una .rcp 77 74,
    .bin .mul 125 65 77,
    .bin .add 82 124 65,
    .bin .mul 85 43 82,
    .bin .add 126 123 85,
    .bin .sub 91 65 125,
    .bin .mul 94 46 91,
    .bin .add 97 65 125,
    .bin .mul 100 94 97,
    .bin .add 127 122 100,
    .immF 115 0,
    .bit .ge 53 124 115,
    .and32 54 50 53,
    .immF 109 4643211215818981376,
    .bit .le 57 124 109,
    .and32 58 54 57,
    .bit .ge 61 123 115,
    .and32 62 58 61,
    .immF 117 4638707616191610880,
    .bit .le 65 123 117,
    .and32 66 62 65,
    .bit .ge 69 122 115,
    .and32 70 66 69,
    .bit .le 73 122 117,
    .and32 85 70 73,
    .add32 83 83 1,
    .setpR .lt 3 83 8,
    .movF 122 127,
    .movF 123 126,
    .movF 124 125], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 21 3,
    .madw 23 1 32 21,
    .cvta 25 4,
    .madw 27 1 4 25,
    .stF 23 0 125,
    .stF 23 8 126,
    .stF 23 16 127,
    .stF 23 24 128,
    .st32 27 0 85], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 20, 21, 25, 31, 32, 33, 34, 35, 36, 37, 38, 39],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 12, 0, 20, 21, 25, 0, 6, 0, 0, 0, 7, 0, 0, 8, 0, 0, 9, 0, 0, 10, 0, 0, 11, 0, 0, 12, 0, 13, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 11, 13, 14, 0, 16, 17, 18, 22, 23, 24, 26, 27, 28, 29, 30, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(124, (.val 0)), (34, (.val 10)), (37, (.val 12)), (32, (.val 9)), (43, (.val 21)), (123, (.val 1)), (46, (.val 25)), (122, (.val 2))], [(85, (.flg true 0)), (44, (.flg false 16320)), (83, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(125, (.val 0)), (126, (.val 1)), (127, (.val 2)), (128, (.val 3))], [(1, .env), (85, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 u2 u3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 x34 x36 x38 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex8 : x8 = (u0 * u3))
    (ex9 : x9 = u1⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 + x10))
    (ex12 : x12 = (u0 * u2))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = x16⁻¹)
    (ex18 : x18 = (x11 * x17))
    (ex31 : x31 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((1:ℤ):ℝ)/((16384:ℕ):ℝ))
    (ex36 : x36 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((131072:ℕ):ℝ))
    (g0 : x31 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x34 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x38 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g12 : x31 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u3))
    (ey1 : y1 = (u0 * u2))
    (ey2 : y2 = (s0 * u1))
    (ey3 : y3 = (y0 + y2))
    (ey4 : y4 = (u1 * u1))
    (ey5 : y5 = (y1 * y3))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (x18 * y6))
    (ey8 : y8 = (u1 * y3))
    : y7 = y8 := by
  have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex31
  have h2 : (0:ℝ) ≤ -1/16384 + u0 := by linear_combination g6 - ex34
  have h4 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g8 - ex36
  have h6 : (0:ℝ) ≤ -1/131072 + u2 := by linear_combination g10 - ex38
  have h8 : (0:ℝ) ≤ u3 := by linear_combination g12 - ex31
  have h10 : x10 = u0*u3*x9 := by linear_combination ex10 + (x9)*ex8
  have h11 : x11 = s0 + u0*u3*x9 := by linear_combination ex11 + h10
  have h12 : x13 = s0*u0*u2 + u0^(2:ℕ)*u2*u3*x9 := by linear_combination ex13 + (x12)*h11 + (s0 + u0*u3*x9)*ex12
  have h13 : x14 = s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination ex14 + (x9)*h12
  have h14 : x16 = 1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination ex16 + h13 + ex15
  have h15 : x18 = s0*x17 + u0*u3*x17*x9 := by linear_combination ex18 + (x17)*h11
  have h16 : y3 = s0*u1 + u0*u3 := by linear_combination ey3 + ey0 + ey2
  have h17 : y5 = s0*u0*u1*u2 + u0^(2:ℕ)*u2*u3 := by linear_combination ey5 + (y3)*ey1 + (u0*u2)*h16
  have h18 : y6 = s0*u0*u1*u2 + u0^(2:ℕ)*u2*u3 + u1^(2:ℕ) := by linear_combination ey6 + ey4 + h17
  have h19 : y7 = s0*u0^(2:ℕ)*u1*u2*u3*x17*x9 + s0*u0^(2:ℕ)*u2*u3*x17 + s0*u1^(2:ℕ)*x17 + s0^(2:ℕ)*u0*u1*u2*x17 + u0*u1^(2:ℕ)*u3*x17*x9 + u0^(3:ℕ)*u2*u3^(2:ℕ)*x17*x9 := by linear_combination ey7 + (y6)*h15 + (s0*x17 + u0*u3*x17*x9)*h18
  have h20 : y8 = s0*u1^(2:ℕ) + u0*u1*u3 := by linear_combination ey8 + (u1)*h16
  have h21 : (0:ℝ) < u1 := by linear_combination h4
  have h22 : (u1)*x9 = 1 := by linear_combination (rcp_rel ex9 h21.ne')
  have h23 : (0:ℝ) < x9 := rcp_pos ex9 h21
  have h24 : (0:ℝ) < u0 := by linear_combination h2
  have h25 : (0:ℝ) ≤ x8 := by linear_combination (mul_nonneg h24.le h8) - ex8
  have h27 : (0:ℝ) ≤ x10 := by linear_combination (mul_nonneg h25 h23.le) - ex10
  have h29 : (0:ℝ) ≤ x11 := by linear_combination h0 + h27 - ex11
  have h31 : (0:ℝ) < u2 := by linear_combination h6
  have h32 : (0:ℝ) < x12 := by linear_combination (mul_pos h24 h31) - ex12
  have h33 : (0:ℝ) ≤ x13 := by linear_combination (mul_nonneg h29 h32.le) - ex13
  have h35 : (0:ℝ) ≤ x14 := by linear_combination (mul_nonneg h23.le h33) - ex14
  have h37 : (0:ℝ) < x15 := by linear_combination -ex15
  have h38 : (0:ℝ) < x16 := by linear_combination h35 + h37 - ex16
  have h39 : (0:ℝ) < 1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination h38 + h14
  have h40 : (1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))*x17 = 1 := by linear_combination (rcp_rel ex17 h38.ne') + (-x17)*h14
  have h41 : 1 - u1^(2:ℕ)*x9^(2:ℕ) = 0 := zero_of_mul (pow_pos h21 2).ne' (by linear_combination ((-u1^(2:ℕ))*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ) + ((u1)*x9)^(1:ℕ)))*h22)
  have h42 : u1 - u1^(2:ℕ)*x9 = 0 := zero_of_mul (pow_pos h21 1).ne' (by linear_combination ((-u1^(2:ℕ))*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ)))*h22)
  have h43 : u1*x9^(2:ℕ) - x9 = 0 := zero_of_mul (pow_pos h21 2).ne' (by linear_combination ((-1)*(u1)^(1:ℕ)*(((u1)*x9)^(0:ℕ)) + (u1)*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ) + ((u1)*x9)^(1:ℕ)))*h22)
  have h44 : -s0*u0^(2:ℕ)*u1^(2:ℕ)*u2*u3*x9^(2:ℕ) + s0*u0^(2:ℕ)*u2*u3 + s0^(2:ℕ)*u0*u1*u2 - s0^(2:ℕ)*u0*u1^(2:ℕ)*u2*x9 - u0*u1*u3 + u0*u1^(2:ℕ)*u3*x9 - u0^(3:ℕ)*u1*u2*u3^(2:ℕ)*x9^(2:ℕ) + u0^(3:ℕ)*u2*u3^(2:ℕ)*x9 = 0 := by linear_combination (s0*u0^(2:ℕ)*u2*u3)*h41 + (s0^(2:ℕ)*u0*u2 - u0*u3)*h42 + (-u0^(3:ℕ)*u2*u3^(2:ℕ))*h43
  have h45 : s0*u0^(2:ℕ)*u1*u2*u3*x17*x9 + s0*u0^(2:ℕ)*u2*u3*x17 - s0*u1^(2:ℕ) + s0*u1^(2:ℕ)*x17 + s0^(2:ℕ)*u0*u1*u2*x17 - u0*u1*u3 + u0*u1^(2:ℕ)*u3*x17*x9 + u0^(3:ℕ)*u2*u3^(2:ℕ)*x17*x9 = 0 := zero_of_mul (pow_pos h39 1).ne' (by linear_combination h44 + ((s0*u0^(2:ℕ)*u1*u2*u3*x9 + s0*u0^(2:ℕ)*u2*u3 + s0*u1^(2:ℕ) + s0^(2:ℕ)*u0*u1*u2 + u0*u1^(2:ℕ)*u3*x9 + u0^(3:ℕ)*u2*u3^(2:ℕ)*x9)*(1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))^(0:ℕ)*(((1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))*x17)^(0:ℕ)))*h40)
  have h46 : y7 = y8 := by linear_combination h19 - h20 + h45
  exact h46

/-- quadratic drag speed residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) * (((u 1) * (u 1)) + (((u 0) * (u 2)) * (((u 0) * (u 3)) + ((s 0) * (u 1)))))) = ((u 1) * (((u 0) * (u 3)) + ((s 0) * (u 1))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 31) (g.valR s u 34) (g.valR s u 36) (g.valR s u 38) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 1 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 0 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 7 15 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 23 31 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 34 (.lit 0x3f10000000000000 (1) 16384) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 30 38 (.lit 0x3ee0000000000000 (1) 131072) rfl rfl) (h.get 0 ⟨.ge, 0, 31⟩ rfl) (h.get 6 ⟨.ge, 4, 34⟩ rfl) (h.get 8 ⟨.ge, 5, 36⟩ rfl) (h.get 10 ⟨.ge, 6, 38⟩ rfl) (h.get 12 ⟨.ge, 7, 31⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 u0 u1 u3 x8 x9 x10 x11 x19 x20 x21 x22 x23 x24 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex8 : x8 = (u0 * u3))
    (ex9 : x9 = u1⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 + x10))
    (ex19 : x19 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex20 : x20 = (u0 * x19))
    (ex21 : x21 = (u3 * x20))
    (ex22 : x22 = (s0 + x11))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (s1 + x23))
    (ex36 : x36 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g8 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u1 * y0))
    (ey2 : y2 = (x24 - s1))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (u0 * u3))
    (ey5 : y5 = (s0 * u1))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (y4 * y7))
    : y3 = y8 := by
  have h6 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g8 - ex36
  have h10 : x10 = u0*u3*x9 := by linear_combination ex10 + (x9)*ex8
  have h11 : x11 = s0 + u0*u3*x9 := by linear_combination ex11 + h10
  have h12 : x20 = 1/2*u0 := by linear_combination ex20 + (u0)*ex19
  have h13 : x21 = 1/2*u0*u3 := by linear_combination ex21 + (u3)*h12
  have h14 : x22 = 2*s0 + u0*u3*x9 := by linear_combination ex22 + h11
  have h15 : x23 = s0*u0*u3 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ex23 + (x22)*h13 + (1/2*u0*u3)*h14
  have h16 : x24 = s0*u0*u3 + s1 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ex24 + h15
  have h17 : y1 = 2*u1 := by linear_combination ey1 + (u1)*ey0
  have h18 : y6 = s0*u1 + u0*u3 := by linear_combination ey6 + ey4 + ey5
  have h19 : y7 = 2*s0*u1 + u0*u3 := by linear_combination ey7 + ey5 + h18
  have h20 : y2 = s0*u0*u3 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ey2 + h16
  have h21 : y3 = 2*s0*u0*u1*u3 + u0^(2:ℕ)*u1*u3^(2:ℕ)*x9 := by linear_combination ey3 + (y2)*h17 + (2*u1)*h20
  have h22 : y8 = 2*s0*u0*u1*u3 + u0^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey8 + (y7)*ey4 + (u0*u3)*h19
  have h23 : (0:ℝ) < u1 := by linear_combination h6
  have h24 : (u1)*x9 = 1 := by linear_combination (rcp_rel ex9 h23.ne')
  have h25 : 1 - u1*x9 = 0 := zero_of_mul (pow_pos h23 1).ne' (by linear_combination ((-u1)*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ)))*h24)
  have h26 : u0^(2:ℕ)*u1*u3^(2:ℕ)*x9 - u0^(2:ℕ)*u3^(2:ℕ) = 0 := by linear_combination (-u0^(2:ℕ)*u3^(2:ℕ))*h25
  have h27 : y3 = y8 := by linear_combination h21 - h22 + h26
  exact h27

/-- shaft work from angular impulse -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((u 1) * (2:ℝ)) * ((n 1) - (s 1))) = (((u 0) * (u 3)) * (((s 0) * (u 1)) + (((u 0) * (u 3)) + ((s 0) * (u 1)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 36) (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 1 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 0 10) rfl rfl) (Graph.row wf s u 11 19 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 4 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 7 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 16 24 (.bin .add 1 23) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 8 ⟨.ge, 5, 36⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 s1 s2 u0 u1 u3 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex8 : x8 = (u0 * u3))
    (ex9 : x9 = u1⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 + x10))
    (ex18 : x18 = (x11 * x17))
    (ex19 : x19 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex20 : x20 = (u0 * x19))
    (ex21 : x21 = (u3 * x20))
    (ex22 : x22 = (s0 + x11))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (s1 + x23))
    (ex25 : x25 = (u1 * x19))
    (ex26 : x26 = (x11 - x18))
    (ex27 : x27 = (x25 * x26))
    (ex28 : x28 = (x11 + x18))
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (s2 + x29))
    (ex36 : x36 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g8 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x24 - s1))
    (ey2 : y2 = (x30 - s2))
    (ey3 : y3 = (y1 - y2))
    (ey4 : y4 = (y0 * y3))
    (ey5 : y5 = (x18 * x18))
    (ey6 : y6 = (s0 * s0))
    (ey7 : y7 = (y5 - y6))
    (ey8 : y8 = (u1 * y7))
    : y4 = y8 := by
  have h8 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g8 - ex36
  have h14 : x10 = u0*u3*x9 := by linear_combination ex10 + (x9)*ex8
  have h15 : x11 = s0 + u0*u3*x9 := by linear_combination ex11 + h14
  have h16 : x20 = 1/2*u0 := by linear_combination ex20 + (u0)*ex19
  have h17 : x21 = 1/2*u0*u3 := by linear_combination ex21 + (u3)*h16
  have h18 : x22 = 2*s0 + u0*u3*x9 := by linear_combination ex22 + h15
  have h19 : x23 = s0*u0*u3 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ex23 + (x22)*h17 + (1/2*u0*u3)*h18
  have h20 : x24 = s0*u0*u3 + s1 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ex24 + h19
  have h21 : x25 = 1/2*u1 := by linear_combination ex25 + (u1)*ex19
  have h25 : x18 = s0*x17 + u0*u3*x17*x9 := by linear_combination ex18 + (x17)*h15
  have h26 : x26 = s0 - s0*x17 - u0*u3*x17*x9 + u0*u3*x9 := by linear_combination ex26 + h15 - h25
  have h27 : x27 = 1/2*s0*u1 - 1/2*s0*u1*x17 - 1/2*u0*u1*u3*x17*x9 + 1/2*u0*u1*u3*x9 := by linear_combination ex27 + (x26)*h21 + (1/2*u1)*h26
  have h28 : x28 = s0 + s0*x17 + u0*u3*x17*x9 + u0*u3*x9 := by linear_combination ex28 + h15 + h25
  have h29 : x29 = -s0*u0*u1*u3*x17^(2:ℕ)*x9 + s0*u0*u1*u3*x9 + 1/2*s0^(2:ℕ)*u1 - 1/2*s0^(2:ℕ)*u1*x17^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) + 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) := by linear_combination ex29 + (x28)*h27 + (1/2*s0*u1 - 1/2*s0*u1*x17 - 1/2*u0*u1*u3*x17*x9 + 1/2*u0*u1*u3*x9)*h28
  have h30 : x30 = -s0*u0*u1*u3*x17^(2:ℕ)*x9 + s0*u0*u1*u3*x9 + 1/2*s0^(2:ℕ)*u1 - 1/2*s0^(2:ℕ)*u1*x17^(2:ℕ) + s2 - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) + 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) := by linear_combination ex30 + h29
  have h31 : y1 = s0*u0*u3 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ey1 + h20
  have h32 : y2 = -s0*u0*u1*u3*x17^(2:ℕ)*x9 + s0*u0*u1*u3*x9 + 1/2*s0^(2:ℕ)*u1 - 1/2*s0^(2:ℕ)*u1*x17^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) + 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) := by linear_combination ey2 + h30
  have h33 : y3 = s0*u0*u1*u3*x17^(2:ℕ)*x9 - s0*u0*u1*u3*x9 + s0*u0*u3 - 1/2*s0^(2:ℕ)*u1 + 1/2*s0^(2:ℕ)*u1*x17^(2:ℕ) + 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ey3 + h31 - h32
  have h34 : y5 = 2*s0*u0*u3*x17^(2:ℕ)*x9 + s0^(2:ℕ)*x17^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) := by linear_combination ey5 + (x18)*h25 + (s0*x17 + u0*u3*x17*x9)*h25
  have h35 : y7 = 2*s0*u0*u3*x17^(2:ℕ)*x9 - s0^(2:ℕ) + s0^(2:ℕ)*x17^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) := by linear_combination ey7 + h34 - ey6
  have h36 : y4 = 2*s0*u0*u1*u3*x17^(2:ℕ)*x9 - 2*s0*u0*u1*u3*x9 + 2*s0*u0*u3 - s0^(2:ℕ)*u1 + s0^(2:ℕ)*u1*x17^(2:ℕ) + u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) - u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ey4 + (y3)*ey0 + (2)*h33
  have h37 : y8 = 2*s0*u0*u1*u3*x17^(2:ℕ)*x9 - s0^(2:ℕ)*u1 + s0^(2:ℕ)*u1*x17^(2:ℕ) + u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) := by linear_combination ey8 + (u1)*h35
  have h38 : (0:ℝ) < u1 := by linear_combination h8
  have h39 : (u1)*x9 = 1 := by linear_combination (rcp_rel ex9 h38.ne')
  have h40 : 1 - u1*x9 = 0 := zero_of_mul (pow_pos h38 1).ne' (by linear_combination ((-u1)*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ)))*h39)
  have h41 : u1*x9^(2:ℕ) - x9 = 0 := zero_of_mul (pow_pos h38 2).ne' (by linear_combination ((-1)*(u1)^(1:ℕ)*(((u1)*x9)^(0:ℕ)) + (u1)*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ) + ((u1)*x9)^(1:ℕ)))*h39)
  have h42 : -2*s0*u0*u1*u3*x9 + 2*s0*u0*u3 - u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x9 = 0 := by linear_combination (2*s0*u0*u3)*h40 + (-u0^(2:ℕ)*u3^(2:ℕ))*h41
  have h43 : y4 = y8 := by linear_combination h36 - h37 + h42
  exact h43

/-- rotor energy balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * (((n 1) - (s 1)) - ((n 2) - (s 2)))) = ((u 1) * (((n 0) * (n 0)) - ((s 0) * (s 0))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 36) (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 1 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 0 10) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 11 19 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 4 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 7 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 16 24 (.bin .add 1 23) rfl rfl) (Graph.row wf s u 17 25 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 18 26 (.bin .sub 11 18) rfl rfl) (Graph.row wf s u 19 27 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .add 11 18) rfl rfl) (Graph.row wf s u 21 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 30 (.bin .add 2 29) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 8 ⟨.ge, 5, 36⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 u0 u1 u2 u3 x8 x9 x10 x11 x12 x13 x14 x36 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex8 : x8 = (u0 * u3))
    (ex9 : x9 = u1⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 + x10))
    (ex12 : x12 = (u0 * u2))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 * x13))
    (ex36 : x36 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g8 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u1 * u1))
    (ey1 : y1 = (x14 * y0))
    (ey2 : y2 = (u0 * u3))
    (ey3 : y3 = (u0 * u2))
    (ey4 : y4 = (s0 * u1))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (y3 * y5))
    : y1 = y6 := by
  have h4 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g8 - ex36
  have h10 : x10 = u0*u3*x9 := by linear_combination ex10 + (x9)*ex8
  have h11 : x11 = s0 + u0*u3*x9 := by linear_combination ex11 + h10
  have h12 : x13 = s0*u0*u2 + u0^(2:ℕ)*u2*u3*x9 := by linear_combination ex13 + (x12)*h11 + (s0 + u0*u3*x9)*ex12
  have h13 : x14 = s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination ex14 + (x9)*h12
  have h14 : y5 = s0*u1 + u0*u3 := by linear_combination ey5 + ey2 + ey4
  have h15 : y1 = s0*u0*u1^(2:ℕ)*u2*x9 + u0^(2:ℕ)*u1^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination ey1 + (y0)*h13 + (s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))*ey0
  have h16 : y6 = s0*u0*u1*u2 + u0^(2:ℕ)*u2*u3 := by linear_combination ey6 + (y5)*ey3 + (u0*u2)*h14
  have h17 : (0:ℝ) < u1 := by linear_combination h4
  have h18 : (u1)*x9 = 1 := by linear_combination (rcp_rel ex9 h17.ne')
  have h19 : u1 - u1^(2:ℕ)*x9 = 0 := zero_of_mul (pow_pos h17 1).ne' (by linear_combination ((-u1^(2:ℕ))*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ)))*h18)
  have h20 : 1 - u1^(2:ℕ)*x9^(2:ℕ) = 0 := zero_of_mul (pow_pos h17 2).ne' (by linear_combination ((-u1^(2:ℕ))*(u1)^(0:ℕ)*(((u1)*x9)^(0:ℕ) + ((u1)*x9)^(1:ℕ)))*h18)
  have h21 : -s0*u0*u1*u2 + s0*u0*u1^(2:ℕ)*u2*x9 + u0^(2:ℕ)*u1^(2:ℕ)*u2*u3*x9^(2:ℕ) - u0^(2:ℕ)*u2*u3 = 0 := by linear_combination (-s0*u0*u2)*h19 + (-u0^(2:ℕ)*u2*u3)*h20
  have h22 : y1 = y6 := by linear_combination h15 - h16 + h21
  exact h22

/-- drag ratio from angular momentum -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 3) * ((u 1) * (u 1))) = (((u 0) * (u 2)) * (((u 0) * (u 3)) + ((s 0) * (u 1))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 36) _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 1 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 0 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 8 ⟨.ge, 5, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 u0 u1 u2 u3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 x34 x36 x38 y0 : ℝ)
    (ex8 : x8 = (u0 * u3))
    (ex9 : x9 = u1⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 + x10))
    (ex12 : x12 = (u0 * u2))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = x16⁻¹)
    (ex18 : x18 = (x11 * x17))
    (ex31 : x31 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((1:ℤ):ℝ)/((16384:ℕ):ℝ))
    (ex36 : x36 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((131072:ℕ):ℝ))
    (g0 : x31 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x34 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x38 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g12 : x31 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x18 := by
  have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex31
  have h2 : (0:ℝ) ≤ -1/16384 + u0 := by linear_combination g6 - ex34
  have h4 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g8 - ex36
  have h6 : (0:ℝ) ≤ -1/131072 + u2 := by linear_combination g10 - ex38
  have h8 : (0:ℝ) ≤ u3 := by linear_combination g12 - ex31
  have h10 : x10 = u0*u3*x9 := by linear_combination ex10 + (x9)*ex8
  have h11 : x11 = s0 + u0*u3*x9 := by linear_combination ex11 + h10
  have h15 : x18 = s0*x17 + u0*u3*x17*x9 := by linear_combination ex18 + (x17)*h11
  have h16 : (0:ℝ) < u1 := by linear_combination h4
  have h17 : (0:ℝ) < x9 := rcp_pos ex9 h16
  have h18 : (0:ℝ) < u0 := by linear_combination h2
  have h19 : (0:ℝ) ≤ x8 := by linear_combination (mul_nonneg h18.le h8) - ex8
  have h21 : (0:ℝ) ≤ x10 := by linear_combination (mul_nonneg h19 h17.le) - ex10
  have h23 : (0:ℝ) ≤ x11 := by linear_combination h0 + h21 - ex11
  have h25 : (0:ℝ) < u2 := by linear_combination h6
  have h26 : (0:ℝ) < x12 := by linear_combination (mul_pos h18 h25) - ex12
  have h27 : (0:ℝ) ≤ x13 := by linear_combination (mul_nonneg h23 h26.le) - ex13
  have h29 : (0:ℝ) ≤ x14 := by linear_combination (mul_nonneg h17.le h27) - ex14
  have h31 : (0:ℝ) < x15 := by linear_combination -ex15
  have h32 : (0:ℝ) < x16 := by linear_combination h29 + h31 - ex16
  have h33 : (0:ℝ) < x17 := rcp_pos ex17 h32
  have h34 : (0:ℝ) ≤ s0*x17 + u0*u3*x17*x9 := by linear_combination (mul_nonneg h0 h33.le) + (mul_nonneg (mul_nonneg (mul_nonneg h18.le h8) h33.le) h17.le)
  have h35 : y0 ≤ x18 := by linear_combination h34 + ey0 - h15
  exact h35

/-- forward rotation -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 31) (g.valR s u 34) (g.valR s u 36) (g.valR s u 38) (0:ℝ) (Graph.row wf s u 0 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 1 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 0 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 7 15 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 23 31 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 34 (.lit 0x3f10000000000000 (1) 16384) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 30 38 (.lit 0x3ee0000000000000 (1) 131072) rfl rfl) (h.get 0 ⟨.ge, 0, 31⟩ rfl) (h.get 6 ⟨.ge, 4, 34⟩ rfl) (h.get 8 ⟨.ge, 5, 36⟩ rfl) (h.get 10 ⟨.ge, 6, 38⟩ rfl) (h.get 12 ⟨.ge, 7, 31⟩ rfl) (by norm_num)

theorem core5 (s0 s1 u0 u1 u3 x8 x9 x10 x11 x19 x20 x21 x22 x23 x24 x31 x34 x36 : ℝ)
    (ex8 : x8 = (u0 * u3))
    (ex9 : x9 = u1⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 + x10))
    (ex19 : x19 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex20 : x20 = (u0 * x19))
    (ex21 : x21 = (u3 * x20))
    (ex22 : x22 = (s0 + x11))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (s1 + x23))
    (ex31 : x31 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((1:ℤ):ℝ)/((16384:ℕ):ℝ))
    (ex36 : x36 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g0 : x31 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x34 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g12 : x31 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    : s1 ≤ x24 := by
  have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex31
  have h4 : (0:ℝ) ≤ -1/16384 + u0 := by linear_combination g6 - ex34
  have h6 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g8 - ex36
  have h8 : (0:ℝ) ≤ u3 := by linear_combination g12 - ex31
  have h10 : x20 = 1/2*u0 := by linear_combination ex20 + (u0)*ex19
  have h11 : x21 = 1/2*u0*u3 := by linear_combination ex21 + (u3)*h10
  have h12 : x10 = u0*u3*x9 := by linear_combination ex10 + (x9)*ex8
  have h13 : x11 = s0 + u0*u3*x9 := by linear_combination ex11 + h12
  have h14 : x22 = 2*s0 + u0*u3*x9 := by linear_combination ex22 + h13
  have h15 : x23 = s0*u0*u3 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ex23 + (x22)*h11 + (1/2*u0*u3)*h14
  have h16 : x24 = s0*u0*u3 + s1 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination ex24 + h15
  have h17 : (0:ℝ) < u0 := by linear_combination h4
  have h18 : (0:ℝ) < u1 := by linear_combination h6
  have h19 : (0:ℝ) < x9 := rcp_pos ex9 h18
  have h20 : (0:ℝ) ≤ s0*u0*u3 + 1/2*u0^(2:ℕ)*u3^(2:ℕ)*x9 := by linear_combination (mul_nonneg (mul_nonneg h0 h17.le) h8) + 1/2*(mul_nonneg (mul_nonneg (pow_pos h17 2).le (sq_nonneg (u3^(1:ℕ)))) h19.le)
  have h21 : s1 ≤ x24 := by linear_combination h20 - h16
  exact h21

/-- shaft work is nondecreasing -/
def Fact5 (s u n : Nat → ℝ) : Prop := (s 1) ≤ (n 1)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 1 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 31) (g.valR s u 34) (g.valR s u 36) (Graph.row wf s u 0 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 1 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 0 10) rfl rfl) (Graph.row wf s u 11 19 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 4 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 7 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 16 24 (.bin .add 1 23) rfl rfl) (Graph.row wf s u 23 31 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 34 (.lit 0x3f10000000000000 (1) 16384) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 0 ⟨.ge, 0, 31⟩ rfl) (h.get 6 ⟨.ge, 4, 34⟩ rfl) (h.get 8 ⟨.ge, 5, 36⟩ rfl) (h.get 12 ⟨.ge, 7, 31⟩ rfl)

theorem core6 (s0 s2 u0 u1 u2 u3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x26 x27 x28 x29 x30 x31 x34 x36 x38 : ℝ)
    (ex8 : x8 = (u0 * u3))
    (ex9 : x9 = u1⁻¹)
    (ex10 : x10 = (x8 * x9))
    (ex11 : x11 = (s0 + x10))
    (ex12 : x12 = (u0 * u2))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = x16⁻¹)
    (ex18 : x18 = (x11 * x17))
    (ex19 : x19 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex25 : x25 = (u1 * x19))
    (ex26 : x26 = (x11 - x18))
    (ex27 : x27 = (x25 * x26))
    (ex28 : x28 = (x11 + x18))
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (s2 + x29))
    (ex31 : x31 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((1:ℤ):ℝ)/((16384:ℕ):ℝ))
    (ex36 : x36 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((131072:ℕ):ℝ))
    (g0 : x31 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x34 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x38 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g12 : x31 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    : s2 ≤ x30 := by
  have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex31
  have h4 : (0:ℝ) ≤ -1/16384 + u0 := by linear_combination g6 - ex34
  have h6 : (0:ℝ) ≤ -1/1024 + u1 := by linear_combination g8 - ex36
  have h8 : (0:ℝ) ≤ -1/131072 + u2 := by linear_combination g10 - ex38
  have h10 : (0:ℝ) ≤ u3 := by linear_combination g12 - ex31
  have h12 : x25 = 1/2*u1 := by linear_combination ex25 + (u1)*ex19
  have h13 : x10 = u0*u3*x9 := by linear_combination ex10 + (x9)*ex8
  have h14 : x11 = s0 + u0*u3*x9 := by linear_combination ex11 + h13
  have h15 : x13 = s0*u0*u2 + u0^(2:ℕ)*u2*u3*x9 := by linear_combination ex13 + (x12)*h14 + (s0 + u0*u3*x9)*ex12
  have h16 : x14 = s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination ex14 + (x9)*h15
  have h17 : x16 = 1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination ex16 + h16 + ex15
  have h18 : x18 = s0*x17 + u0*u3*x17*x9 := by linear_combination ex18 + (x17)*h14
  have h19 : x26 = s0 - s0*x17 - u0*u3*x17*x9 + u0*u3*x9 := by linear_combination ex26 + h14 - h18
  have h20 : x27 = 1/2*s0*u1 - 1/2*s0*u1*x17 - 1/2*u0*u1*u3*x17*x9 + 1/2*u0*u1*u3*x9 := by linear_combination ex27 + (x26)*h12 + (1/2*u1)*h19
  have h21 : x28 = s0 + s0*x17 + u0*u3*x17*x9 + u0*u3*x9 := by linear_combination ex28 + h14 + h18
  have h22 : x29 = -s0*u0*u1*u3*x17^(2:ℕ)*x9 + s0*u0*u1*u3*x9 + 1/2*s0^(2:ℕ)*u1 - 1/2*s0^(2:ℕ)*u1*x17^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) + 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) := by linear_combination ex29 + (x28)*h20 + (1/2*s0*u1 - 1/2*s0*u1*x17 - 1/2*u0*u1*u3*x17*x9 + 1/2*u0*u1*u3*x9)*h21
  have h23 : x30 = -s0*u0*u1*u3*x17^(2:ℕ)*x9 + s0*u0*u1*u3*x9 + 1/2*s0^(2:ℕ)*u1 - 1/2*s0^(2:ℕ)*u1*x17^(2:ℕ) + s2 - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) + 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) := by linear_combination ex30 + h22
  have h24 : (0:ℝ) < u1 := by linear_combination h6
  have h25 : (0:ℝ) < u0 := by linear_combination h4
  have h26 : (0:ℝ) < x9 := rcp_pos ex9 h24
  have h27 : (0:ℝ) ≤ x8 := by linear_combination (mul_nonneg h25.le h10) - ex8
  have h29 : (0:ℝ) ≤ x10 := by linear_combination (mul_nonneg h27 h26.le) - ex10
  have h31 : (0:ℝ) ≤ x11 := by linear_combination h0 + h29 - ex11
  have h33 : (0:ℝ) < u2 := by linear_combination h8
  have h34 : (0:ℝ) < x12 := by linear_combination (mul_pos h25 h33) - ex12
  have h35 : (0:ℝ) ≤ x13 := by linear_combination (mul_nonneg h31 h34.le) - ex13
  have h37 : (0:ℝ) ≤ x14 := by linear_combination (mul_nonneg h26.le h35) - ex14
  have h39 : (0:ℝ) < x15 := by linear_combination -ex15
  have h40 : (0:ℝ) < x16 := by linear_combination h37 + h39 - ex16
  have h42 : (0:ℝ) < 1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ) := by linear_combination h40 + h17
  have h43 : (1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))*x17 = 1 := by linear_combination (rcp_rel ex17 h40.ne') + (-x17)*h17
  have h44 : (0:ℝ) ≤ 3*s0*u0^(3:ℕ)*u1*u2*u3^(2:ℕ)*x9^(3:ℕ) + 2*s0*u0^(5:ℕ)*u1*u2^(2:ℕ)*u3^(3:ℕ)*x9^(5:ℕ) + 3*s0^(2:ℕ)*u0^(2:ℕ)*u1*u2*u3*x9^(2:ℕ) + 3*s0^(2:ℕ)*u0^(4:ℕ)*u1*u2^(2:ℕ)*u3^(2:ℕ)*x9^(4:ℕ) + s0^(3:ℕ)*u0*u1*u2*x9 + 2*s0^(3:ℕ)*u0^(3:ℕ)*u1*u2^(2:ℕ)*u3*x9^(3:ℕ) + 1/2*s0^(4:ℕ)*u0^(2:ℕ)*u1*u2^(2:ℕ)*x9^(2:ℕ) + u0^(4:ℕ)*u1*u2*u3^(3:ℕ)*x9^(4:ℕ) + 1/2*u0^(6:ℕ)*u1*u2^(2:ℕ)*u3^(4:ℕ)*x9^(6:ℕ) := by linear_combination 1/2*(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (s0^(2:ℕ))) (pow_pos h25 2).le) h24.le) (pow_pos h33 2).le) (pow_pos h26 2).le) + 2*(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_pos h25 3).le) h24.le) (pow_pos h33 2).le) h10) (pow_pos h26 3).le) + (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 3) h25.le) h24.le) h33.le) h26.le) + 3*(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h25 4).le) h24.le) (pow_pos h33 2).le) (sq_nonneg (u3^(1:ℕ)))) (pow_pos h26 4).le) + 3*(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h25 2).le) h24.le) h33.le) h10) (pow_pos h26 2).le) + 2*(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 (pow_pos h25 5).le) h24.le) (pow_pos h33 2).le) (pow_nonneg h10 3)) (pow_pos h26 5).le) + 3*(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 (pow_pos h25 3).le) h24.le) h33.le) (sq_nonneg (u3^(1:ℕ)))) (pow_pos h26 3).le) + 1/2*(mul_nonneg (mul_nonneg (mul_pos (mul_pos (pow_pos h25 6) h24) (pow_pos h33 2)).le (sq_nonneg (u3^(2:ℕ)))) (pow_pos h26 6).le) + (mul_nonneg (mul_nonneg (mul_pos (mul_pos (pow_pos h25 4) h24) h33).le (pow_nonneg h10 3)) (pow_pos h26 4).le)
  have h45 : (0:ℝ) ≤ -s0*u0*u1*u3*x17^(2:ℕ)*x9 + s0*u0*u1*u3*x9 + 1/2*s0^(2:ℕ)*u1 - 1/2*s0^(2:ℕ)*u1*x17^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x17^(2:ℕ)*x9^(2:ℕ) + 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ) := nonneg_of_mul (pow_pos h42 2) (by linear_combination h44 + (-((-s0*u0*u1*u3*x9 - 1/2*s0^(2:ℕ)*u1 - 1/2*u0^(2:ℕ)*u1*u3^(2:ℕ)*x9^(2:ℕ))*(1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))^(0:ℕ)*(((1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))*x17)^(0:ℕ) + ((1 + s0*u0*u2*x9 + u0^(2:ℕ)*u2*u3*x9^(2:ℕ))*x17)^(1:ℕ))))*h43)
  have h46 : s2 ≤ x30 := by linear_combination h45 - h23
  exact h46

/-- drag loss is nondecreasing -/
def Fact6 (s u n : Nat → ℝ) : Prop := (s 2) ≤ (n 2)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 2 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 34) (g.valR s u 36) (g.valR s u 38) (Graph.row wf s u 0 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 1 9 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .add 0 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 7 15 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 9 17 (.una .rcp 16) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 11 19 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 17 25 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 18 26 (.bin .sub 11 18) rfl rfl) (Graph.row wf s u 19 27 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .add 11 18) rfl rfl) (Graph.row wf s u 21 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 30 (.bin .add 2 29) rfl rfl) (Graph.row wf s u 23 31 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 34 (.lit 0x3f10000000000000 (1) 16384) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 30 38 (.lit 0x3ee0000000000000 (1) 131072) rfl rfl) (h.get 0 ⟨.ge, 0, 31⟩ rfl) (h.get 6 ⟨.ge, 4, 34⟩ rfl) (h.get 8 ⟨.ge, 5, 36⟩ rfl) (h.get 10 ⟨.ge, 6, 38⟩ rfl) (h.get 12 ⟨.ge, 7, 31⟩ rfl)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 32])
def gStep : StepCert := ⟨100, gPlan, [(0, 614401, 60), (1, 672769, 62), (2, 1032193, 59), (3, 655361, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(614401, 60), (672769, 62), (1032193, 59), (655361, 69)], [], 1, [(614401, 60), (672769, 62), (1032193, 59), (655361, 69)], []⟩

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
def stepSource : Source := ⟨4, 3, 1, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .inp 2,
    .act 0,
    .bin .mul 3 6,
    .una .rcp 4,
    .bin .mul 7 8,
    .bin .add 0 9,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 3 11,
    .bin .mul 6 12,
    .bin .add 0 10,
    .bin .mul 13 14,
    .bin .add 1 15,
    .bin .mul 3 5,
    .bin .mul 10 17,
    .bin .mul 8 18,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 19 20,
    .una .rcp 21,
    .bin .mul 10 22,
    .bin .mul 4 11,
    .bin .sub 10 23,
    .bin .mul 24 25,
    .bin .add 10 23,
    .bin .mul 26 27,
    .bin .add 2 28,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4060000000000000 (128) 1,
    .lit 0x3f10000000000000 (1) 16384,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f70000000000000 (1) 256,
    .lit 0x3ee0000000000000 (1) 131072,
    .lit 0x3f00000000000000 (1) 32768],
  [23, 16, 29, 19], [⟨.ge, 0, 30⟩, ⟨.le, 0, 31⟩, ⟨.ge, 1, 30⟩, ⟨.le, 1, 32⟩, ⟨.ge, 2, 30⟩, ⟨.le, 2, 32⟩, ⟨.ge, 3, 33⟩, ⟨.le, 3, 34⟩, ⟨.ge, 4, 35⟩, ⟨.le, 4, 36⟩, ⟨.ge, 5, 37⟩, ⟨.le, 5, 38⟩, ⟨.ge, 6, 30⟩, ⟨.le, 6, 11⟩]⟩
def stepIds : List Nat := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23, 24, 12, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
