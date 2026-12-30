import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 5, [
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 7 9,
    .bin .mul 3 10,
    .bin .mul 4 10,
    .bin .mul 5 10,
    .bin .add 0 11,
    .bin .add 1 12,
    .bin .add 2 13,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 17 6,
    .bin .mul 10 18,
    .bin .mul 16 19,
    .bin .mul 20 20,
    .bin .add 17 21,
    .bin .sub 17 21,
    .una .rcp 22,
    .bin .mul 23 24,
    .bin .mul 8 20,
    .bin .mul 24 26,
    .bin .mul 14 25,
    .bin .mul 15 27,
    .bin .add 28 29,
    .bin .add 11 30,
    .bin .mul 15 25,
    .bin .mul 14 27,
    .bin .sub 32 33,
    .bin .add 12 34,
    .bin .add 13 16,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3fc0000000000000 (1) 8],
  [31, 35, 36], [⟨.ge, 0, 37⟩, ⟨.le, 0, 38⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 37⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 39⟩, ⟨.le, 3, 40⟩, ⟨.ge, 4, 39⟩, ⟨.le, 4, 40⟩, ⟨.ge, 5, 39⟩, ⟨.le, 5, 40⟩, ⟨.ge, 6, 41⟩, ⟨.le, 6, 8⟩, ⟨.ge, 7, 42⟩, ⟨.le, 7, 43⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 91, 143, 33, [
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
    .ldF 140 7 0,
    .ldF 141 7 8,
    .ldF 142 7 16,
    .cvta 12 2,
    .madw 14 1 40 12,
    .ldF 20 14 0,
    .ldF 21 14 8,
    .ldF 22 14 16,
    .ldF 23 14 24,
    .ldF 24 14 32,
    .immF 27 4602678819172646912,
    .bin .mul 25 24 27,
    .bin .mul 28 20 25,
    .bin .mul 31 21 25,
    .bin .mul 34 22 25,
    .immF 38 4607182418800017408,
    .bin .sub 37 38 23,
    .bin .mul 40 25 37,
    .immF 52 13848568854164275200,
    .bit .ge 15 20 52,
    .imm32 90 1,
    .and32 16 90 15,
    .immF 54 4625196817309499392,
    .bit .le 19 20 54,
    .and32 20 16 19,
    .bit .ge 23 21 52,
    .and32 24 20 23,
    .bit .le 27 21 54,
    .and32 28 24 27,
    .bit .ge 31 22 52,
    .and32 32 28 31,
    .bit .le 35 22 54,
    .and32 36 32 35,
    .immF 56 4580160821035794432,
    .bit .ge 39 23 56,
    .and32 40 36 39,
    .immF 58 4611686018427387904,
    .bit .le 43 23 58,
    .and32 44 40 43,
    .immF 60 4553139223271571456,
    .bit .ge 47 24 60,
    .and32 48 44 47,
    .immF 62 4593671619917905920,
    .bit .le 51 24 62,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 90 1,
    .imm32 88 0,
    .movF 137 142,
    .movF 138 141,
    .movF 139 140], .next⟩,
  ⟨some 3, true, [
    .and32 58 90 52,
    .bin .add 63 139 28,
    .bin .add 66 138 31,
    .bin .add 69 137 34,
    .bin .mul 72 69 40,
    .bin .mul 75 72 72,
    .immF 82 4607182418800017408,
    .bin .add 78 82 75,
    .bin .sub 81 82 75,
    .una .rcp 84 78,
    .bin .mul 86 81 84,
    .immF 90 4611686018427387904,
    .bin .mul 89 90 72,
    .bin .mul 92 84 89,
    .bin .mul 95 63 86,
    .bin .mul 98 66 92,
    .bin .add 101 95 98,
    .bin .add 140 28 101,
    .bin .mul 107 66 86,
    .bin .mul 110 63 92,
    .bin .sub 113 107 110,
    .bin .add 141 31 113,
    .bin .add 142 34 69,
    .immF 131 13839561654909534208,
    .bit .ge 61 139 131,
    .and32 62 58 61,
    .immF 133 4616189618054758400,
    .bit .le 65 139 133,
    .and32 66 62 65,
    .bit .ge 69 138 131,
    .and32 70 66 69,
    .bit .le 73 138 133,
    .and32 74 70 73,
    .bit .ge 77 137 131,
    .and32 78 74 77,
    .bit .le 81 137 133,
    .and32 90 78 81,
    .add32 88 88 1,
    .setpR .lt 3 88 8,
    .movF 137 142,
    .movF 138 141,
    .movF 139 140], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 21 3,
    .madw 23 1 24 21,
    .cvta 25 4,
    .madw 27 1 4 25,
    .stF 23 0 140,
    .stF 23 8 141,
    .stF 23 16 142,
    .st32 27 0 90], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 37, 38, 39, 40, 41, 42, 43],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 0, 10, 11, 12, 13, 0, 18, 19, 0, 6, 0, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 12, 0, 0, 13, 0, 0, 14, 0, 0, 15, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 14, 15, 16, 20, 21, 0, 22, 23, 24, 25, 0, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(139, (.val 0)), (28, (.val 11)), (138, (.val 1)), (31, (.val 12)), (137, (.val 2)), (34, (.val 13)), (40, (.val 19))], [(90, (.flg true 0)), (52, (.flg false 65472)), (88, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(140, (.val 0)), (141, (.val 1)), (142, (.val 2))], [(1, .env), (90, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s2 u2 u4 x9 x10 x13 x16 x36 y0 y1 : ℝ)
    (ex9 : x9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex10 : x10 = (u4 * x9))
    (ex13 : x13 = (u2 * x10))
    (ex16 : x16 = (s2 + x13))
    (ex36 : x36 = (x13 + x16))
    (ey0 : y0 = (x36 - s2))
    (ey1 : y1 = (u2 * u4))
    : y0 = y1 := by
  have h6 : x10 = 1/2*u4 := by linear_combination ex10 + (u4)*ex9
  have h7 : x13 = 1/2*u2*u4 := by linear_combination ex13 + (u2)*h6
  have h8 : x16 = s2 + 1/2*u2*u4 := by linear_combination ex16 + h7
  have h9 : x36 = s2 + u2*u4 := by linear_combination ex36 + h7 + h8
  have h10 : y0 = u2*u4 := by linear_combination ey0 + h9
  have h11 : y0 = y1 := by linear_combination h10 - ey1
  exact h11

/-- axial rate increment -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 2) - (s 2)) = ((u 2) * (u 4))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl)]
  exact core0 (g.valR s u 2) (g.valR s u 5) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 13) (g.valR s u 16) (g.valR s u 36) _ _ (Graph.row wf s u 1 9 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 7 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 2 13) rfl rfl) (Graph.row wf s u 28 36 (.bin .add 13 16) rfl rfl) rfl rfl

theorem core1 (s0 s1 s2 u0 u2 u3 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex10 : x10 = (u4 * x9))
    (ex11 : x11 = (u0 * x10))
    (ex13 : x13 = (u2 * x10))
    (ex14 : x14 = (s0 + x11))
    (ex15 : x15 = (s1 + x12))
    (ex16 : x16 = (s2 + x13))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - u3))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (x16 * x19))
    (ex21 : x21 = (x20 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (x17 - x21))
    (ex24 : x24 = x22⁻¹)
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (x8 * x20))
    (ex27 : x27 = (x24 * x26))
    (ex28 : x28 = (x14 * x25))
    (ex29 : x29 = (x15 * x27))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (x11 + x30))
    (ex32 : x32 = (x15 * x25))
    (ex33 : x33 = (x14 * x27))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x12 + x34))
    (ex36 : x36 = (x13 + x16))
    (ey0 : y0 = (x31 - s0))
    (ey1 : y1 = (u0 * u4))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y3 - u3))
    (ey5 : y5 = (u4 * y4))
    (ey6 : y6 = (s2 + x36))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey9 : y9 = (y7 * y8))
    (ey10 : y10 = (s1 + x35))
    (ey11 : y11 = (y9 * y10))
    : y2 = y11 := by
  have h16 : x10 = 1/2*u4 := by linear_combination ex10 + (u4)*ex9
  have h17 : x11 = 1/2*u0*u4 := by linear_combination ex11 + (u0)*h16
  have h18 : x14 = s0 + 1/2*u0*u4 := by linear_combination ex14 + h17
  have h21 : x13 = 1/2*u2*u4 := by linear_combination ex13 + (u2)*h16
  have h22 : x16 = s2 + 1/2*u2*u4 := by linear_combination ex16 + h21
  have h23 : x18 = 1 - u3 := by linear_combination ex18 + ex17
  have h24 : x19 = -1/2*u3*u4 + 1/2*u4 := by linear_combination ex19 + (x18)*h16 + (1/2*u4)*h23
  have h25 : x20 = -1/2*s2*u3*u4 + 1/2*s2*u4 - 1/4*u2*u3*u4^(2:ℕ) + 1/4*u2*u4^(2:ℕ) := by linear_combination ex20 + (x19)*h22 + (s2 + 1/2*u2*u4)*h24
  have h42 : x36 = s2 + u2*u4 := by linear_combination ex36 + h21 + h22
  have h44 : y4 = 1 - u3 := by linear_combination ey4 + ey3
  have h45 : y5 = -u3*u4 + u4 := by linear_combination ey5 + (u4)*h44
  have h46 : y6 = 2*s2 + u2*u4 := by linear_combination ey6 + h42
  have h47 : y7 = -2*s2*u3*u4 + 2*s2*u4 - u2*u3*u4^(2:ℕ) + u2*u4^(2:ℕ) := by linear_combination ey7 + (y6)*h45 + (-u3*u4 + u4)*h46
  have h48 : y9 = -1/2*s2*u3*u4 + 1/2*s2*u4 - 1/4*u2*u3*u4^(2:ℕ) + 1/4*u2*u4^(2:ℕ) := by linear_combination ey9 + (y8)*h47 + (-2*s2*u3*u4 + 2*s2*u4 - u2*u3*u4^(2:ℕ) + u2*u4^(2:ℕ))*ey8
  have h50 : x23 = 1 - x20^(2:ℕ) := by linear_combination ex23 + ex17 - ex21
  have h51 : x22 = 1 + x20^(2:ℕ) := by linear_combination ex22 + ex17 + ex21
  have h52 : x25 = -x20^(2:ℕ)*x24 + x24 := by linear_combination ex25 + (x24)*h50
  have h53 : x28 = -s0*x20^(2:ℕ)*x24 + s0*x24 - 1/2*u0*u4*x20^(2:ℕ)*x24 + 1/2*u0*u4*x24 := by linear_combination ex28 + (x25)*h18 + (s0 + 1/2*u0*u4)*h52
  have h54 : x26 = 2*x20 := by linear_combination ex26 + (x20)*ex8
  have h55 : x27 = 2*x20*x24 := by linear_combination ex27 + (x24)*h54
  have h56 : x29 = 2*s1*x20*x24 + 2*x12*x20*x24 := by linear_combination ex29 + (x27)*ex15 + (s1 + x12)*h55
  have h57 : x30 = -s0*x20^(2:ℕ)*x24 + s0*x24 + 2*s1*x20*x24 - 1/2*u0*u4*x20^(2:ℕ)*x24 + 1/2*u0*u4*x24 + 2*x12*x20*x24 := by linear_combination ex30 + h53 + h56
  have h58 : x31 = -s0*x20^(2:ℕ)*x24 + s0*x24 + 2*s1*x20*x24 + 1/2*u0*u4 - 1/2*u0*u4*x20^(2:ℕ)*x24 + 1/2*u0*u4*x24 + 2*x12*x20*x24 := by linear_combination ex31 + h17 + h57
  have h59 : y0 = -s0 - s0*x20^(2:ℕ)*x24 + s0*x24 + 2*s1*x20*x24 + 1/2*u0*u4 - 1/2*u0*u4*x20^(2:ℕ)*x24 + 1/2*u0*u4*x24 + 2*x12*x20*x24 := by linear_combination ey0 + h58
  have h60 : y2 = -s0 - s0*x20^(2:ℕ)*x24 + s0*x24 + 2*s1*x20*x24 - 1/2*u0*u4 - 1/2*u0*u4*x20^(2:ℕ)*x24 + 1/2*u0*u4*x24 + 2*x12*x20*x24 := by linear_combination ey2 + h59 - ey1
  have h61 : y9 = x20 := by linear_combination h48 - h25
  have h62 : x32 = -s1*x20^(2:ℕ)*x24 + s1*x24 - x12*x20^(2:ℕ)*x24 + x12*x24 := by linear_combination ex32 + (x25)*ex15 + (s1 + x12)*h52
  have h63 : x33 = 2*s0*x20*x24 + u0*u4*x20*x24 := by linear_combination ex33 + (x27)*h18 + (s0 + 1/2*u0*u4)*h55
  have h64 : x34 = -2*s0*x20*x24 - s1*x20^(2:ℕ)*x24 + s1*x24 - u0*u4*x20*x24 - x12*x20^(2:ℕ)*x24 + x12*x24 := by linear_combination ex34 + h62 - h63
  have h65 : x35 = -2*s0*x20*x24 - s1*x20^(2:ℕ)*x24 + s1*x24 - u0*u4*x20*x24 + x12 - x12*x20^(2:ℕ)*x24 + x12*x24 := by linear_combination ex35 + h64
  have h66 : y10 = -2*s0*x20*x24 + s1 - s1*x20^(2:ℕ)*x24 + s1*x24 - u0*u4*x20*x24 + x12 - x12*x20^(2:ℕ)*x24 + x12*x24 := by linear_combination ey10 + h65
  have h67 : y11 = -2*s0*x20^(2:ℕ)*x24 + s1*x20 + s1*x20*x24 - s1*x20^(3:ℕ)*x24 - u0*u4*x20^(2:ℕ)*x24 + x12*x20 + x12*x20*x24 - x12*x20^(3:ℕ)*x24 := by linear_combination ey11 + (y10)*h61 + (x20)*h66
  have h68 : (0:ℝ) < x17 := by linear_combination -ex17
  have h69 : (0:ℝ) ≤ x21 := by linear_combination (mul_self_nonneg x20) - ex21
  have h76 : (0:ℝ) < x22 := by linear_combination h68 + h69 - ex22
  have h77 : (0:ℝ) < 1 + x20^(2:ℕ) := by linear_combination h76 + h51
  have h78 : (1 + x20^(2:ℕ))*x24 = 1 := by linear_combination (rcp_rel ex24 h76.ne') + (-x24)*h51
  have h79 : 1 - x20^(2:ℕ)*x24 - x24 = 0 := zero_of_mul (pow_pos h77 1).ne' (by linear_combination ((-1 - x20^(2:ℕ))*(1 + x20^(2:ℕ))^(0:ℕ)*(((1 + x20^(2:ℕ))*x24)^(0:ℕ)))*h78)
  have h80 : x20 - x20*x24 - x20^(3:ℕ)*x24 = 0 := zero_of_mul (pow_pos h77 1).ne' (by linear_combination ((-x20 - x20^(3:ℕ))*(1 + x20^(2:ℕ))^(0:ℕ)*(((1 + x20^(2:ℕ))*x24)^(0:ℕ)))*h78)
  have h81 : -s0 + s0*x20^(2:ℕ)*x24 + s0*x24 - s1*x20 + s1*x20*x24 + s1*x20^(3:ℕ)*x24 - 1/2*u0*u4 + 1/2*u0*u4*x20^(2:ℕ)*x24 + 1/2*u0*u4*x24 - x12*x20 + x12*x20*x24 + x12*x20^(3:ℕ)*x24 = 0 := by linear_combination (-s0 - 1/2*u0*u4)*h79 + (-s1 - x12)*h80
  have h82 : y2 = y11 := by linear_combination h60 - h67 + h81
  exact h82

/-- x midpoint balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) - ((u 0) * (u 4))) = (((((u 4) * ((1:ℝ) - (u 3))) * ((s 2) + (n 2))) * (1/4:ℝ)) * ((s 1) + (n 1)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ (1:ℝ) _ _ _ _ (1/4:ℝ) _ _ _ (Graph.row wf s u 0 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 7 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 6 14 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 1 12) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 2 13) rfl rfl) (Graph.row wf s u 9 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 18 (.bin .sub 17 6) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 16 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 17 21) rfl rfl) (Graph.row wf s u 16 24 (.una .rcp 22) rfl rfl) (Graph.row wf s u 17 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 19 27 (.bin .mul 24 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 14 25) rfl rfl) (Graph.row wf s u 21 29 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 22 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 23 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 15 25) rfl rfl) (Graph.row wf s u 25 33 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 26 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 27 35 (.bin .add 12 34) rfl rfl) (Graph.row wf s u 28 36 (.bin .add 13 16) rfl rfl) rfl rfl rfl (by norm_num) rfl rfl rfl rfl (by norm_num) rfl rfl rfl

theorem core2 (s0 s1 s2 u1 u2 u3 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex10 : x10 = (u4 * x9))
    (ex12 : x12 = (u1 * x10))
    (ex13 : x13 = (u2 * x10))
    (ex14 : x14 = (s0 + x11))
    (ex15 : x15 = (s1 + x12))
    (ex16 : x16 = (s2 + x13))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - u3))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (x16 * x19))
    (ex21 : x21 = (x20 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (x17 - x21))
    (ex24 : x24 = x22⁻¹)
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (x8 * x20))
    (ex27 : x27 = (x24 * x26))
    (ex28 : x28 = (x14 * x25))
    (ex29 : x29 = (x15 * x27))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (x11 + x30))
    (ex32 : x32 = (x15 * x25))
    (ex33 : x33 = (x14 * x27))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x12 + x34))
    (ex36 : x36 = (x13 + x16))
    (ey0 : y0 = (x35 - s1))
    (ey1 : y1 = (u1 * u4))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y3 - u3))
    (ey5 : y5 = (u4 * y4))
    (ey6 : y6 = (s2 + x36))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey9 : y9 = (y7 * y8))
    (ey10 : y10 = (-y9))
    (ey11 : y11 = (s0 + x31))
    (ey12 : y12 = (y10 * y11))
    : y2 = y12 := by
  have h16 : x10 = 1/2*u4 := by linear_combination ex10 + (u4)*ex9
  have h17 : x12 = 1/2*u1*u4 := by linear_combination ex12 + (u1)*h16
  have h20 : x15 = s1 + 1/2*u1*u4 := by linear_combination ex15 + h17
  have h21 : x13 = 1/2*u2*u4 := by linear_combination ex13 + (u2)*h16
  have h22 : x16 = s2 + 1/2*u2*u4 := by linear_combination ex16 + h21
  have h23 : x18 = 1 - u3 := by linear_combination ex18 + ex17
  have h24 : x19 = -1/2*u3*u4 + 1/2*u4 := by linear_combination ex19 + (x18)*h16 + (1/2*u4)*h23
  have h25 : x20 = -1/2*s2*u3*u4 + 1/2*s2*u4 - 1/4*u2*u3*u4^(2:ℕ) + 1/4*u2*u4^(2:ℕ) := by linear_combination ex20 + (x19)*h22 + (s2 + 1/2*u2*u4)*h24
  have h41 : y4 = 1 - u3 := by linear_combination ey4 + ey3
  have h42 : y5 = -u3*u4 + u4 := by linear_combination ey5 + (u4)*h41
  have h43 : x36 = s2 + u2*u4 := by linear_combination ex36 + h21 + h22
  have h44 : y6 = 2*s2 + u2*u4 := by linear_combination ey6 + h43
  have h45 : y7 = -2*s2*u3*u4 + 2*s2*u4 - u2*u3*u4^(2:ℕ) + u2*u4^(2:ℕ) := by linear_combination ey7 + (y6)*h42 + (-u3*u4 + u4)*h44
  have h46 : y9 = -1/2*s2*u3*u4 + 1/2*s2*u4 - 1/4*u2*u3*u4^(2:ℕ) + 1/4*u2*u4^(2:ℕ) := by linear_combination ey9 + (y8)*h45 + (-2*s2*u3*u4 + 2*s2*u4 - u2*u3*u4^(2:ℕ) + u2*u4^(2:ℕ))*ey8
  have h51 : x23 = 1 - x20^(2:ℕ) := by linear_combination ex23 + ex17 - ex21
  have h52 : x22 = 1 + x20^(2:ℕ) := by linear_combination ex22 + ex17 + ex21
  have h53 : x25 = -x20^(2:ℕ)*x24 + x24 := by linear_combination ex25 + (x24)*h51
  have h54 : x32 = -s1*x20^(2:ℕ)*x24 + s1*x24 - 1/2*u1*u4*x20^(2:ℕ)*x24 + 1/2*u1*u4*x24 := by linear_combination ex32 + (x25)*h20 + (s1 + 1/2*u1*u4)*h53
  have h55 : x26 = 2*x20 := by linear_combination ex26 + (x20)*ex8
  have h56 : x27 = 2*x20*x24 := by linear_combination ex27 + (x24)*h55
  have h57 : x33 = 2*s0*x20*x24 + 2*x11*x20*x24 := by linear_combination ex33 + (x27)*ex14 + (s0 + x11)*h56
  have h58 : x34 = -2*s0*x20*x24 - s1*x20^(2:ℕ)*x24 + s1*x24 - 1/2*u1*u4*x20^(2:ℕ)*x24 + 1/2*u1*u4*x24 - 2*x11*x20*x24 := by linear_combination ex34 + h54 - h57
  have h59 : x35 = -2*s0*x20*x24 - s1*x20^(2:ℕ)*x24 + s1*x24 + 1/2*u1*u4 - 1/2*u1*u4*x20^(2:ℕ)*x24 + 1/2*u1*u4*x24 - 2*x11*x20*x24 := by linear_combination ex35 + h17 + h58
  have h60 : y0 = -2*s0*x20*x24 - s1 - s1*x20^(2:ℕ)*x24 + s1*x24 + 1/2*u1*u4 - 1/2*u1*u4*x20^(2:ℕ)*x24 + 1/2*u1*u4*x24 - 2*x11*x20*x24 := by linear_combination ey0 + h59
  have h61 : y2 = -2*s0*x20*x24 - s1 - s1*x20^(2:ℕ)*x24 + s1*x24 - 1/2*u1*u4 - 1/2*u1*u4*x20^(2:ℕ)*x24 + 1/2*u1*u4*x24 - 2*x11*x20*x24 := by linear_combination ey2 + h60 - ey1
  have h62 : y9 = x20 := by linear_combination h46 - h25
  have h63 : y10 = -x20 := by linear_combination ey10 - h62
  have h64 : x28 = -s0*x20^(2:ℕ)*x24 + s0*x24 - x11*x20^(2:ℕ)*x24 + x11*x24 := by linear_combination ex28 + (x25)*ex14 + (s0 + x11)*h53
  have h65 : x29 = 2*s1*x20*x24 + u1*u4*x20*x24 := by linear_combination ex29 + (x27)*h20 + (s1 + 1/2*u1*u4)*h56
  have h66 : x30 = -s0*x20^(2:ℕ)*x24 + s0*x24 + 2*s1*x20*x24 + u1*u4*x20*x24 - x11*x20^(2:ℕ)*x24 + x11*x24 := by linear_combination ex30 + h64 + h65
  have h67 : x31 = -s0*x20^(2:ℕ)*x24 + s0*x24 + 2*s1*x20*x24 + u1*u4*x20*x24 + x11 - x11*x20^(2:ℕ)*x24 + x11*x24 := by linear_combination ex31 + h66
  have h68 : y11 = s0 - s0*x20^(2:ℕ)*x24 + s0*x24 + 2*s1*x20*x24 + u1*u4*x20*x24 + x11 - x11*x20^(2:ℕ)*x24 + x11*x24 := by linear_combination ey11 + h67
  have h69 : y12 = -s0*x20 - s0*x20*x24 + s0*x20^(3:ℕ)*x24 - 2*s1*x20^(2:ℕ)*x24 - u1*u4*x20^(2:ℕ)*x24 - x11*x20 - x11*x20*x24 + x11*x20^(3:ℕ)*x24 := by linear_combination ey12 + (y11)*h63 + (-x20)*h68
  have h70 : (0:ℝ) < x17 := by linear_combination -ex17
  have h71 : (0:ℝ) ≤ x21 := by linear_combination (mul_self_nonneg x20) - ex21
  have h78 : (0:ℝ) < x22 := by linear_combination h70 + h71 - ex22
  have h79 : (0:ℝ) < 1 + x20^(2:ℕ) := by linear_combination h78 + h52
  have h80 : (1 + x20^(2:ℕ))*x24 = 1 := by linear_combination (rcp_rel ex24 h78.ne') + (-x24)*h52
  have h81 : 1 - x20^(2:ℕ)*x24 - x24 = 0 := zero_of_mul (pow_pos h79 1).ne' (by linear_combination ((-1 - x20^(2:ℕ))*(1 + x20^(2:ℕ))^(0:ℕ)*(((1 + x20^(2:ℕ))*x24)^(0:ℕ)))*h80)
  have h82 : x20 - x20*x24 - x20^(3:ℕ)*x24 = 0 := zero_of_mul (pow_pos h79 1).ne' (by linear_combination ((-x20 - x20^(3:ℕ))*(1 + x20^(2:ℕ))^(0:ℕ)*(((1 + x20^(2:ℕ))*x24)^(0:ℕ)))*h80)
  have h83 : s0*x20 - s0*x20*x24 - s0*x20^(3:ℕ)*x24 - s1 + s1*x20^(2:ℕ)*x24 + s1*x24 - 1/2*u1*u4 + 1/2*u1*u4*x20^(2:ℕ)*x24 + 1/2*u1*u4*x24 + x11*x20 - x11*x20*x24 - x11*x20^(3:ℕ)*x24 = 0 := by linear_combination (-s1 - 1/2*u1*u4)*h81 + (s0 + x11)*h82
  have h84 : y2 = y12 := by linear_combination h61 - h69 + h83
  exact h84

/-- y midpoint balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 1) - (s 1)) - ((u 1) * (u 4))) = ((-((((u 4) * ((1:ℝ) - (u 3))) * ((s 2) + (n 2))) * (1/4:ℝ))) * ((s 0) + (n 0)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ (1:ℝ) _ _ _ _ (1/4:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 7 9) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 5 13 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 6 14 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 1 12) rfl rfl) (Graph.row wf s u 8 16 (.bin .add 2 13) rfl rfl) (Graph.row wf s u 9 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 18 (.bin .sub 17 6) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 16 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 17 21) rfl rfl) (Graph.row wf s u 16 24 (.una .rcp 22) rfl rfl) (Graph.row wf s u 17 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 19 27 (.bin .mul 24 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 14 25) rfl rfl) (Graph.row wf s u 21 29 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 22 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 23 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 15 25) rfl rfl) (Graph.row wf s u 25 33 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 26 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 27 35 (.bin .add 12 34) rfl rfl) (Graph.row wf s u 28 36 (.bin .add 13 16) rfl rfl) rfl rfl rfl (by norm_num) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core3 (s0 s1 u0 u1 u4 x8 x9 x10 x11 x12 x14 x15 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex10 : x10 = (u4 * x9))
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (u1 * x10))
    (ex14 : x14 = (s0 + x11))
    (ex15 : x15 = (s1 + x12))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = (x20 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (x17 - x21))
    (ex24 : x24 = x22⁻¹)
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (x8 * x20))
    (ex27 : x27 = (x24 * x26))
    (ex28 : x28 = (x14 * x25))
    (ex29 : x29 = (x15 * x27))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (x11 + x30))
    (ex32 : x32 = (x15 * x25))
    (ex33 : x33 = (x14 * x27))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x12 + x34))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (u4 * y0))
    (ey2 : y2 = (u0 * y1))
    (ey3 : y3 = (u1 * y1))
    (ey4 : y4 = (x31 - y2))
    (ey5 : y5 = (y4 * y4))
    (ey6 : y6 = (x35 - y3))
    (ey7 : y7 = (y6 * y6))
    (ey8 : y8 = (y5 + y7))
    (ey9 : y9 = (s0 + y2))
    (ey10 : y10 = (s1 + y3))
    (ey11 : y11 = (y9 * y9))
    (ey12 : y12 = (y10 * y10))
    (ey13 : y13 = (y11 + y12))
    : y8 = y13 := by
  have h16 : x10 = 1/2*u4 := by linear_combination ex10 + (u4)*ex9
  have h28 : x11 = 1/2*u0*u4 := by linear_combination ex11 + (u0)*h16
  have h29 : x14 = s0 + 1/2*u0*u4 := by linear_combination ex14 + h28
  have h31 : x12 = 1/2*u1*u4 := by linear_combination ex12 + (u1)*h16
  have h32 : x15 = s1 + 1/2*u1*u4 := by linear_combination ex15 + h31
  have h40 : y1 = 1/2*u4 := by linear_combination ey1 + (u4)*ey0
  have h41 : y2 = 1/2*u0*u4 := by linear_combination ey2 + (u0)*h40
  have h44 : y3 = 1/2*u1*u4 := by linear_combination ey3 + (u1)*h40
  have h47 : y9 = s0 + 1/2*u0*u4 := by linear_combination ey9 + h41
  have h49 : y10 = s1 + 1/2*u1*u4 := by linear_combination ey10 + h44
  have h53 : x23 = 1 - x20^(2:ℕ) := by linear_combination ex23 + ex17 - ex21
  have h54 : x22 = 1 + x20^(2:ℕ) := by linear_combination ex22 + ex17 + ex21
  have h55 : x25 = -x20^(2:ℕ)*x24 + x24 := by linear_combination ex25 + (x24)*h53
  have h56 : x28 = -x14*x20^(2:ℕ)*x24 + x14*x24 := by linear_combination ex28 + (x14)*h55
  have h57 : x26 = 2*x20 := by linear_combination ex26 + (x20)*ex8
  have h58 : x27 = 2*x20*x24 := by linear_combination ex27 + (x24)*h57
  have h59 : x29 = 2*x15*x20*x24 := by linear_combination ex29 + (x15)*h58
  have h60 : x30 = -x14*x20^(2:ℕ)*x24 + x14*x24 + 2*x15*x20*x24 := by linear_combination ex30 + h56 + h59
  have h61 : x31 = x11 - x14*x20^(2:ℕ)*x24 + x14*x24 + 2*x15*x20*x24 := by linear_combination ex31 + h60
  have h62 : y2 = x11 := by linear_combination h41 - h28
  have h63 : y4 = -x14*x20^(2:ℕ)*x24 + x14*x24 + 2*x15*x20*x24 := by linear_combination ey4 + h61 - h62
  have h64 : y5 = 4*x14*x15*x20*x24^(2:ℕ) - 4*x14*x15*x20^(3:ℕ)*x24^(2:ℕ) - 2*x14^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) + x14^(2:ℕ)*x20^(4:ℕ)*x24^(2:ℕ) + x14^(2:ℕ)*x24^(2:ℕ) + 4*x15^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) := by linear_combination ey5 + (y4)*h63 + (-x14*x20^(2:ℕ)*x24 + x14*x24 + 2*x15*x20*x24)*h63
  have h65 : x32 = -x15*x20^(2:ℕ)*x24 + x15*x24 := by linear_combination ex32 + (x15)*h55
  have h66 : x33 = 2*x14*x20*x24 := by linear_combination ex33 + (x14)*h58
  have h67 : x34 = -2*x14*x20*x24 - x15*x20^(2:ℕ)*x24 + x15*x24 := by linear_combination ex34 + h65 - h66
  have h68 : x35 = x12 - 2*x14*x20*x24 - x15*x20^(2:ℕ)*x24 + x15*x24 := by linear_combination ex35 + h67
  have h69 : y3 = x12 := by linear_combination h44 - h31
  have h70 : y6 = -2*x14*x20*x24 - x15*x20^(2:ℕ)*x24 + x15*x24 := by linear_combination ey6 + h68 - h69
  have h71 : y7 = -4*x14*x15*x20*x24^(2:ℕ) + 4*x14*x15*x20^(3:ℕ)*x24^(2:ℕ) + 4*x14^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) - 2*x15^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) + x15^(2:ℕ)*x20^(4:ℕ)*x24^(2:ℕ) + x15^(2:ℕ)*x24^(2:ℕ) := by linear_combination ey7 + (y6)*h70 + (-2*x14*x20*x24 - x15*x20^(2:ℕ)*x24 + x15*x24)*h70
  have h72 : y8 = 2*x14^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) + x14^(2:ℕ)*x20^(4:ℕ)*x24^(2:ℕ) + x14^(2:ℕ)*x24^(2:ℕ) + 2*x15^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) + x15^(2:ℕ)*x20^(4:ℕ)*x24^(2:ℕ) + x15^(2:ℕ)*x24^(2:ℕ) := by linear_combination ey8 + h64 + h71
  have h73 : y9 = x14 := by linear_combination h47 - h29
  have h74 : y11 = x14^(2:ℕ) := by linear_combination ey11 + (y9)*h73 + (x14)*h73
  have h75 : y10 = x15 := by linear_combination h49 - h32
  have h76 : y12 = x15^(2:ℕ) := by linear_combination ey12 + (y10)*h75 + (x15)*h75
  have h77 : y13 = x14^(2:ℕ) + x15^(2:ℕ) := by linear_combination ey13 + h74 + h76
  have h78 : (0:ℝ) < x17 := by linear_combination -ex17
  have h79 : (0:ℝ) ≤ x21 := by linear_combination (mul_self_nonneg x20) - ex21
  have h86 : (0:ℝ) < x22 := by linear_combination h78 + h79 - ex22
  have h87 : (0:ℝ) < 1 + x20^(2:ℕ) := by linear_combination h86 + h54
  have h88 : (1 + x20^(2:ℕ))*x24 = 1 := by linear_combination (rcp_rel ex24 h86.ne') + (-x24)*h54
  have h89 : 1 - 2*x20^(2:ℕ)*x24^(2:ℕ) - x20^(4:ℕ)*x24^(2:ℕ) - x24^(2:ℕ) = 0 := zero_of_mul (pow_pos h87 2).ne' (by linear_combination ((-1 - 2*x20^(2:ℕ) - x20^(4:ℕ))*(1 + x20^(2:ℕ))^(0:ℕ)*(((1 + x20^(2:ℕ))*x24)^(0:ℕ) + ((1 + x20^(2:ℕ))*x24)^(1:ℕ)))*h88)
  have h90 : -x14^(2:ℕ) + 2*x14^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) + x14^(2:ℕ)*x20^(4:ℕ)*x24^(2:ℕ) + x14^(2:ℕ)*x24^(2:ℕ) - x15^(2:ℕ) + 2*x15^(2:ℕ)*x20^(2:ℕ)*x24^(2:ℕ) + x15^(2:ℕ)*x20^(4:ℕ)*x24^(2:ℕ) + x15^(2:ℕ)*x24^(2:ℕ) = 0 := by linear_combination (-x14^(2:ℕ) - x15^(2:ℕ))*h89
  have h91 : y8 = y13 := by linear_combination h72 - h77 + h90
  exact h91

/-- free turn preserves squared transverse rate -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((n 0) - ((u 0) * ((u 4) * (1/2:ℝ)))) * ((n 0) - ((u 0) * ((u 4) * (1/2:ℝ))))) + (((n 1) - ((u 1) * ((u 4) * (1/2:ℝ)))) * ((n 1) - ((u 1) * ((u 4) * (1/2:ℝ)))))) = ((((s 0) + ((u 0) * ((u 4) * (1/2:ℝ)))) * ((s 0) + ((u 0) * ((u 4) * (1/2:ℝ))))) + (((s 1) + ((u 1) * ((u 4) * (1/2:ℝ)))) * ((s 1) + ((u 1) * ((u 4) * (1/2:ℝ))))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (1/2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 7 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 6 14 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 1 12) rfl rfl) (Graph.row wf s u 9 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 17 21) rfl rfl) (Graph.row wf s u 16 24 (.una .rcp 22) rfl rfl) (Graph.row wf s u 17 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 19 27 (.bin .mul 24 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 14 25) rfl rfl) (Graph.row wf s u 21 29 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 22 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 23 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 15 25) rfl rfl) (Graph.row wf s u 25 33 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 26 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 27 35 (.bin .add 12 34) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 36])
def gStep : StepCert := ⟨100, gPlan, [(0, 753241, 65), (1, 753241, 65), (2, 983041, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(753241, 65), (753241, 65), (983041, 69)], [], 1, [(753241, 65), (753241, 65), (983041, 69)], []⟩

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
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 7 9,
    .bin .mul 3 10,
    .bin .mul 4 10,
    .bin .mul 5 10,
    .bin .add 0 11,
    .bin .add 1 12,
    .bin .add 2 13,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 17 6,
    .bin .mul 10 18,
    .bin .mul 16 19,
    .bin .mul 20 20,
    .bin .add 17 21,
    .bin .sub 17 21,
    .una .rcp 22,
    .bin .mul 23 24,
    .bin .mul 8 20,
    .bin .mul 24 26,
    .bin .mul 14 25,
    .bin .mul 15 27,
    .bin .add 28 29,
    .bin .add 11 30,
    .bin .mul 15 25,
    .bin .mul 14 27,
    .bin .sub 32 33,
    .bin .add 12 34,
    .bin .add 13 16,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3fc0000000000000 (1) 8],
  [31, 35, 36], [⟨.ge, 0, 37⟩, ⟨.le, 0, 38⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 37⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 39⟩, ⟨.le, 3, 40⟩, ⟨.ge, 4, 39⟩, ⟨.le, 4, 40⟩, ⟨.ge, 5, 39⟩, ⟨.le, 5, 40⟩, ⟨.ge, 6, 41⟩, ⟨.le, 6, 8⟩, ⟨.ge, 7, 42⟩, ⟨.le, 7, 43⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
