import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 9, [
    .una .neg 3,
    .bin .mul 5 9,
    .bin .add 10 11,
    .bin .add 4 12,
    .bin .mul 0 2,
    .bin .mul 1 13,
    .bin .add 14 15,
    .bin .mul 1 6,
    .bin .mul 8 17,
    .bin .add 16 18,
    .bin .mul 1 1,
    .bin .mul 5 20,
    .bin .add 17 21,
    .bin .add 2 22,
    .bin .mul 1 7,
    .bin .add 23 24,
    .una .sqrt 25,
    .una .rcp 26,
    .bin .mul 19 27,
    .bin .mul 27 28,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1],
  [29], [⟨.ge, 0, 30⟩, ⟨.le, 0, 31⟩, ⟨.ge, 1, 32⟩, ⟨.le, 1, 33⟩, ⟨.ge, 2, 33⟩, ⟨.le, 2, 31⟩, ⟨.ge, 3, 30⟩, ⟨.le, 3, 31⟩, ⟨.ge, 4, 30⟩, ⟨.le, 4, 31⟩, ⟨.ge, 5, 32⟩, ⟨.le, 5, 31⟩, ⟨.ge, 6, 32⟩, ⟨.le, 6, 31⟩, ⟨.ge, 7, 34⟩, ⟨.le, 7, 31⟩, ⟨.ge, 8, 30⟩, ⟨.le, 8, 31⟩, ⟨.ge, 9, 30⟩, ⟨.le, 9, 31⟩, ⟨.ge, 26, 33⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 111, 121, 33, [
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
    .ldF 120 7 0,
    .cvta 10 2,
    .madw 12 1 72 10,
    .ldF 10 12 0,
    .ldF 11 12 8,
    .ldF 12 12 16,
    .ldF 13 12 24,
    .ldF 14 12 32,
    .ldF 15 12 40,
    .ldF 16 12 48,
    .ldF 17 12 56,
    .ldF 18 12 64,
    .una .neg 19 12,
    .bin .mul 21 14 18,
    .bin .add 24 19 21,
    .bin .add 27 13 24,
    .bin .mul 30 10 27,
    .bin .mul 33 10 15,
    .bin .mul 36 17 33,
    .bin .mul 39 10 10,
    .bin .mul 42 14 39,
    .bin .add 45 33 42,
    .bin .add 48 11 45,
    .bin .mul 51 10 16,
    .bin .add 54 48 51,
    .una .sqrt 57 54,
    .una .rcp 59 57,
    .immF 82 4589168020290535424,
    .bit .ge 15 10 82,
    .imm32 110 1,
    .and32 16 110 15,
    .immF 98 4607182418800017408,
    .bit .le 19 10 98,
    .and32 20 16 19,
    .bit .ge 23 11 98,
    .and32 24 20 23,
    .immF 96 4625196817309499392,
    .bit .le 27 11 96,
    .and32 28 24 27,
    .immF 94 13848568854164275200,
    .bit .ge 31 12 94,
    .and32 32 28 31,
    .bit .le 35 12 96,
    .and32 36 32 35,
    .bit .ge 39 13 94,
    .and32 40 36 39,
    .bit .le 43 13 96,
    .and32 44 40 43,
    .bit .ge 47 14 82,
    .and32 48 44 47,
    .bit .le 51 14 96,
    .and32 52 48 51,
    .bit .ge 55 15 82,
    .and32 56 52 55,
    .bit .le 59 15 96,
    .and32 60 56 59,
    .immF 86 0,
    .bit .ge 63 16 86,
    .and32 64 60 63,
    .bit .le 67 16 96,
    .and32 68 64 67,
    .bit .ge 71 17 94,
    .and32 72 68 71,
    .bit .le 75 17 96,
    .and32 76 72 75,
    .bit .ge 79 18 94,
    .and32 80 76 79,
    .bit .le 83 18 96,
    .and32 84 80 83,
    .bit .ge 87 57 98,
    .and32 88 84 87,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 110 1,
    .imm32 108 0,
    .movF 119 120], .next⟩,
  ⟨some 3, true, [
    .and32 94 110 88,
    .bin .mul 99 119 11,
    .bin .add 102 99 30,
    .bin .add 105 102 36,
    .bin .mul 108 105 59,
    .bin .mul 120 59 108,
    .immF 115 13848568854164275200,
    .bit .ge 97 119 115,
    .and32 98 94 97,
    .immF 117 4625196817309499392,
    .bit .le 101 119 117,
    .and32 110 98 101,
    .add32 108 108 1,
    .setpR .lt 3 108 8,
    .movF 119 120], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 23 3,
    .madw 25 1 8 23,
    .cvta 27 4,
    .madw 29 1 4 27,
    .stF 25 0 120,
    .st32 29 0 110], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 0, 2, 0, 0, 0, 3, 0, 4, 0, 0, 5, 0, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 0],
  [0, 0, 0],
  [0, 14, 16, 19, 28, 29, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(119, (.val 0)), (11, (.val 2)), (30, (.val 15)), (36, (.val 18)), (59, (.val 27))], [(110, (.flg true 0)), (88, (.flg false 2097148)), (108, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(120, (.val 0))], [(1, .env), (110, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (917505, 68)]

theorem core0 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x32 x33 x34 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex10 : x10 = (-u2))
    (ex11 : x11 = (u4 * u8))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = (u3 + x12))
    (ex14 : x14 = (s0 * u1))
    (ex15 : x15 = (u0 * x13))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = (u0 * u5))
    (ex18 : x18 = (u7 * x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u0 * u0))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (u1 + x22))
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x19 * x27))
    (ex29 : x29 = (x27 * x28))
    (ex32 : x32 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex33 : x33 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x32 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x32 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g12 : x32 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g14 : x34 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u5))
    (ey1 : y1 = (u0 * u0))
    (ey2 : y2 = (u4 * y1))
    (ey3 : y3 = (y0 + y2))
    (ey4 : y4 = (u1 + y3))
    (ey5 : y5 = (u0 * u6))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (x29 * y6))
    (ey8 : y8 = (-u2))
    (ey9 : y9 = (u4 * u8))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u3 + y10))
    (ey12 : y12 = (s0 * u1))
    (ey13 : y13 = (u0 * y11))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u7 * y0))
    (ey16 : y16 = (y14 + y15))
    : y7 = y16 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex32
  have h4 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex33
  have h10 : (0:ℝ) ≤ -1/16 + u4 := by linear_combination g10 - ex32
  have h12 : (0:ℝ) ≤ -1/16 + u5 := by linear_combination g12 - ex32
  have h14 : (0:ℝ) ≤ u6 := by linear_combination g14 - ex34
  have h20 : x21 = u0^(2:ℕ)*u4 := by linear_combination ex21 + (u4)*ex20
  have h21 : x22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination ex22 + ex17 + h20
  have h22 : x23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex23 + h21
  have h23 : x25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex25 + h22 + ex24
  have h25 : x12 = -u2 + u4*u8 := by linear_combination ex12 + ex10 + ex11
  have h26 : x13 = -u2 + u3 + u4*u8 := by linear_combination ex13 + h25
  have h27 : x15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex15 + (u0)*h26
  have h28 : x16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex16 + ex14 + h27
  have h29 : x18 = u0*u5*u7 := by linear_combination ex18 + (u7)*ex17
  have h30 : x19 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination ex19 + h28 + h29
  have h31 : x28 = s0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u4*u8*x27 + u0*u5*u7*x27 := by linear_combination ex28 + (x27)*h30
  have h32 : x29 = s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination ex29 + (x27)*h31
  have h33 : y2 = u0^(2:ℕ)*u4 := by linear_combination ey2 + (u4)*ey1
  have h34 : y3 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination ey3 + ey0 + h33
  have h35 : y4 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination ey4 + h34
  have h36 : y6 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination ey6 + h35 + ey5
  have h37 : y7 = s0*u0*u1*u5*x27^(2:ℕ) + s0*u0*u1*u6*x27^(2:ℕ) + s0*u0^(2:ℕ)*u1*u4*x27^(2:ℕ) + s0*u1^(2:ℕ)*x27^(2:ℕ) - u0*u1*u2*x27^(2:ℕ) + u0*u1*u3*x27^(2:ℕ) + u0*u1*u4*u8*x27^(2:ℕ) + u0*u1*u5*u7*x27^(2:ℕ) - u0^(2:ℕ)*u2*u5*x27^(2:ℕ) - u0^(2:ℕ)*u2*u6*x27^(2:ℕ) + u0^(2:ℕ)*u3*u5*x27^(2:ℕ) + u0^(2:ℕ)*u3*u6*x27^(2:ℕ) + u0^(2:ℕ)*u4*u5*u8*x27^(2:ℕ) + u0^(2:ℕ)*u4*u6*u8*x27^(2:ℕ) + u0^(2:ℕ)*u5*u6*u7*x27^(2:ℕ) + u0^(2:ℕ)*u5^(2:ℕ)*u7*x27^(2:ℕ) - u0^(3:ℕ)*u2*u4*x27^(2:ℕ) + u0^(3:ℕ)*u3*u4*x27^(2:ℕ) + u0^(3:ℕ)*u4*u5*u7*x27^(2:ℕ) + u0^(3:ℕ)*u4^(2:ℕ)*u8*x27^(2:ℕ) := by linear_combination ey7 + (y6)*h32 + (s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ))*h36
  have h38 : y10 = -u2 + u4*u8 := by linear_combination ey10 + ey8 + ey9
  have h39 : y11 = -u2 + u3 + u4*u8 := by linear_combination ey11 + h38
  have h40 : y13 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ey13 + (u0)*h39
  have h41 : y14 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ey14 + ey12 + h40
  have h42 : y15 = u0*u5*u7 := by linear_combination ey15 + (u7)*ey0
  have h43 : y16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination ey16 + h41 + h42
  have h44 : (0:ℝ) < u1 := by linear_combination h4
  have h45 : (0:ℝ) < u0 := by linear_combination h2
  have h46 : (0:ℝ) < u5 := by linear_combination h12
  have h47 : (0:ℝ) < x17 := by linear_combination (mul_pos h45 h46) - ex17
  have h48 : (0:ℝ) < u4 := by linear_combination h10
  have h49 : (0:ℝ) < x20 := by linear_combination (mul_pos h45 h45) - ex20
  have h50 : (0:ℝ) < x21 := by linear_combination (mul_pos h48 h49) - ex21
  have h51 : (0:ℝ) < x22 := by linear_combination h47 + h50 - ex22
  have h52 : (0:ℝ) < x23 := by linear_combination h44 + h51 - ex23
  have h53 : (0:ℝ) ≤ x24 := by linear_combination (mul_nonneg h45.le h14) - ex24
  have h55 : (0:ℝ) < x25 := by linear_combination h52 + h53 - ex25
  have h56 : (0:ℝ) < x26 := sqrt_pos' ex26 h55
  have h57 : (x26)*x27 = 1 := by linear_combination (rcp_rel ex27 h56.ne')
  have h59 : x26^(2:ℕ) = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination (sqrt_rel ex26 h55.le) + h23
  have h60 : u0*u1*u5 + u0*u1*u6 + u0^(2:ℕ)*u1*u4 - u1*x26^(2:ℕ) + u1^(2:ℕ) = 0 := by linear_combination ((-u1)*(x26^(0:ℕ)*(u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1)^(0:ℕ)))*h59
  have h61 : u0*u1*u5*x27^(2:ℕ) + u0*u1*u6*x27^(2:ℕ) + u0^(2:ℕ)*u1*u4*x27^(2:ℕ) - u1 + u1^(2:ℕ)*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination h60 + ((u0*u1*u5 + u0*u1*u6 + u0^(2:ℕ)*u1*u4 + u1^(2:ℕ))*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ)))*h57)
  have h62 : -u0*u1 + u0*x26^(2:ℕ) - u0^(2:ℕ)*u5 - u0^(2:ℕ)*u6 - u0^(3:ℕ)*u4 = 0 := by linear_combination ((u0)*(x26^(0:ℕ)*(u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1)^(0:ℕ)))*h59
  have h63 : u0 - u0*u1*x27^(2:ℕ) - u0^(2:ℕ)*u5*x27^(2:ℕ) - u0^(2:ℕ)*u6*x27^(2:ℕ) - u0^(3:ℕ)*u4*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination h62 + ((-u0*u1 - u0^(2:ℕ)*u5 - u0^(2:ℕ)*u6 - u0^(3:ℕ)*u4)*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ)))*h57)
  have h64 : u0*u1*u4 - u0*u4*x26^(2:ℕ) + u0^(2:ℕ)*u4*u5 + u0^(2:ℕ)*u4*u6 + u0^(3:ℕ)*u4^(2:ℕ) = 0 := by linear_combination ((-u0*u4)*(x26^(0:ℕ)*(u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1)^(0:ℕ)))*h59
  have h65 : u0*u1*u4*x27^(2:ℕ) - u0*u4 + u0^(2:ℕ)*u4*u5*x27^(2:ℕ) + u0^(2:ℕ)*u4*u6*x27^(2:ℕ) + u0^(3:ℕ)*u4^(2:ℕ)*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination h64 + ((u0*u1*u4 + u0^(2:ℕ)*u4*u5 + u0^(2:ℕ)*u4*u6 + u0^(3:ℕ)*u4^(2:ℕ))*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ)))*h57)
  have h66 : u0*u1*u5 - u0*u5*x26^(2:ℕ) + u0^(2:ℕ)*u5*u6 + u0^(2:ℕ)*u5^(2:ℕ) + u0^(3:ℕ)*u4*u5 = 0 := by linear_combination ((-u0*u5)*(x26^(0:ℕ)*(u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1)^(0:ℕ)))*h59
  have h67 : u0*u1*u5*x27^(2:ℕ) - u0*u5 + u0^(2:ℕ)*u5*u6*x27^(2:ℕ) + u0^(2:ℕ)*u5^(2:ℕ)*x27^(2:ℕ) + u0^(3:ℕ)*u4*u5*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination h66 + ((u0*u1*u5 + u0^(2:ℕ)*u5*u6 + u0^(2:ℕ)*u5^(2:ℕ) + u0^(3:ℕ)*u4*u5)*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ)))*h57)
  have h68 : s0*u0*u1*u5*x27^(2:ℕ) + s0*u0*u1*u6*x27^(2:ℕ) + s0*u0^(2:ℕ)*u1*u4*x27^(2:ℕ) - s0*u1 + s0*u1^(2:ℕ)*x27^(2:ℕ) - u0*u1*u2*x27^(2:ℕ) + u0*u1*u3*x27^(2:ℕ) + u0*u1*u4*u8*x27^(2:ℕ) + u0*u1*u5*u7*x27^(2:ℕ) + u0*u2 - u0*u3 - u0*u4*u8 - u0*u5*u7 - u0^(2:ℕ)*u2*u5*x27^(2:ℕ) - u0^(2:ℕ)*u2*u6*x27^(2:ℕ) + u0^(2:ℕ)*u3*u5*x27^(2:ℕ) + u0^(2:ℕ)*u3*u6*x27^(2:ℕ) + u0^(2:ℕ)*u4*u5*u8*x27^(2:ℕ) + u0^(2:ℕ)*u4*u6*u8*x27^(2:ℕ) + u0^(2:ℕ)*u5*u6*u7*x27^(2:ℕ) + u0^(2:ℕ)*u5^(2:ℕ)*u7*x27^(2:ℕ) - u0^(3:ℕ)*u2*u4*x27^(2:ℕ) + u0^(3:ℕ)*u3*u4*x27^(2:ℕ) + u0^(3:ℕ)*u4*u5*u7*x27^(2:ℕ) + u0^(3:ℕ)*u4^(2:ℕ)*u8*x27^(2:ℕ) = 0 := by linear_combination (s0)*h61 + (u2 - u3)*h63 + (u8)*h65 + (u7)*h67
  have h69 : y7 = y16 := by linear_combination h37 - h43 + h68
  exact h69

/-- first pass balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) * (((u 1) + (((u 0) * (u 5)) + ((u 4) * ((u 0) * (u 0))))) + ((u 0) * (u 6)))) = ((((s 0) * (u 1)) + ((u 0) * ((u 3) + ((-(u 2)) + ((u 4) * (u 8)))))) + ((u 7) * ((u 0) * (u 5))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 5 6 rfl rfl), ← (Graph.input wf s u 4 5 rfl rfl), ← (Graph.input wf s u 6 7 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 8 9 rfl rfl), ← (Graph.input wf s u 7 8 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s u 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s u 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s u 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s u 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 32 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 23 33 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 32⟩ rfl) (h.get 4 ⟨.ge, 2, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 32⟩ rfl) (h.get 12 ⟨.ge, 6, 32⟩ rfl) (h.get 14 ⟨.ge, 7, 34⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x32 x33 x34 S0 U0 U1 U2 U3 U4 U5 U6 U7 U8 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 : ℝ)
    (ex10 : x10 = (-u2))
    (ex11 : x11 = (u4 * u8))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = (u3 + x12))
    (ex14 : x14 = (s0 * u1))
    (ex15 : x15 = (u0 * x13))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = (u0 * u5))
    (ex18 : x18 = (u7 * x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u0 * u0))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (u1 + x22))
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x19 * x27))
    (ex29 : x29 = (x27 * x28))
    (ex32 : x32 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex33 : x33 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x32 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x32 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g12 : x32 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g14 : x34 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eU6 : U6 = u6)
    (eU7 : U7 = u7)
    (eU8 : U8 = u8)
    (eX10 : X10 = (-U2))
    (eX11 : X11 = (U4 * U8))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = (U3 + X12))
    (eX14 : X14 = (S0 * U1))
    (eX15 : X15 = (U0 * X13))
    (eX16 : X16 = (X14 + X15))
    (eX17 : X17 = (U0 * U5))
    (eX18 : X18 = (U7 * X17))
    (eX19 : X19 = (X16 + X18))
    (eX20 : X20 = (U0 * U0))
    (eX21 : X21 = (U4 * X20))
    (eX22 : X22 = (X17 + X21))
    (eX23 : X23 = (U1 + X22))
    (eX24 : X24 = (U0 * U6))
    (eX25 : X25 = (X23 + X24))
    (eX26 : X26 = √X25)
    (eX27 : X27 = X26⁻¹)
    (eX28 : X28 = (X19 * X27))
    (eX29 : X29 = (X27 * X28))
    (hl : s0 ≤ S0)
    : x29 ≤ X29 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex32
  have h4 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex33
  have h10 : (0:ℝ) ≤ -1/16 + u4 := by linear_combination g10 - ex32
  have h12 : (0:ℝ) ≤ -1/16 + u5 := by linear_combination g12 - ex32
  have h14 : (0:ℝ) ≤ u6 := by linear_combination g14 - ex34
  have h20 : x21 = u0^(2:ℕ)*u4 := by linear_combination ex21 + (u4)*ex20
  have h21 : x22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination ex22 + ex17 + h20
  have h22 : x23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex23 + h21
  have h23 : x25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex25 + h22 + ex24
  have h27 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h28 : X17 = u0*u5 := by linear_combination eX17 + (U5)*eU0 + (u0)*eU5
  have h29 : X20 = u0^(2:ℕ) := by linear_combination eX20 + (U0)*eU0 + (u0)*eU0
  have h30 : X21 = u0^(2:ℕ)*u4 := by linear_combination eX21 + (X20)*eU4 + (u4)*h29
  have h31 : X22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination eX22 + h28 + h30
  have h32 : X23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX23 + eU1 + h31
  have h33 : X24 = u0*u6 := by linear_combination eX24 + (U6)*eU0 + (u0)*eU6
  have h34 : X25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX25 + h32 + h33
  have h35 : X25 = x25 := by linear_combination h34 - h23
  have h36 : X26 = x26 := eX26.trans ((congrArg Real.sqrt h35).trans ex26.symm)
  have h37 : x12 = -u2 + u4*u8 := by linear_combination ex12 + ex10 + ex11
  have h38 : x13 = -u2 + u3 + u4*u8 := by linear_combination ex13 + h37
  have h39 : x15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex15 + (u0)*h38
  have h40 : x16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex16 + ex14 + h39
  have h41 : x18 = u0*u5*u7 := by linear_combination ex18 + (u7)*ex17
  have h42 : x19 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination ex19 + h40 + h41
  have h43 : x28 = s0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u4*u8*x27 + u0*u5*u7*x27 := by linear_combination ex28 + (x27)*h42
  have h44 : x29 = s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination ex29 + (x27)*h43
  have h45 : X27 = x27 := eX27.trans ((congrArg Inv.inv h36).trans ex27.symm)
  have h46 : X14 = S0*u1 := by linear_combination eX14 + (S0)*eU1
  have h47 : X10 = -u2 := by linear_combination eX10 - eU2
  have h48 : X11 = u4*u8 := by linear_combination eX11 + (U8)*eU4 + (u4)*eU8
  have h49 : X12 = -u2 + u4*u8 := by linear_combination eX12 + h47 + h48
  have h50 : X13 = -u2 + u3 + u4*u8 := by linear_combination eX13 + eU3 + h49
  have h51 : X15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination eX15 + (X13)*eU0 + (u0)*h50
  have h52 : X16 = S0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination eX16 + h46 + h51
  have h53 : X18 = u0*u5*u7 := by linear_combination eX18 + (X17)*eU7 + (u7)*h28
  have h54 : X19 = S0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination eX19 + h52 + h53
  have h55 : X28 = S0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u4*u8*x27 + u0*u5*u7*x27 := by linear_combination eX28 + (X27)*h54 + (S0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7)*h45
  have h56 : X29 = S0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination eX29 + (X28)*h45 + (x27)*h55
  have h57 : (0:ℝ) < u1 := by linear_combination h4
  have h58 : (0:ℝ) < u0 := by linear_combination h2
  have h59 : (0:ℝ) < u5 := by linear_combination h12
  have h60 : (0:ℝ) < x17 := by linear_combination (mul_pos h58 h59) - ex17
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < x20 := by linear_combination (mul_pos h58 h58) - ex20
  have h63 : (0:ℝ) < x21 := by linear_combination (mul_pos h61 h62) - ex21
  have h64 : (0:ℝ) < x22 := by linear_combination h60 + h63 - ex22
  have h65 : (0:ℝ) < x23 := by linear_combination h57 + h64 - ex23
  have h66 : (0:ℝ) ≤ x24 := by linear_combination (mul_nonneg h58.le h14) - ex24
  have h68 : (0:ℝ) < x25 := by linear_combination h65 + h66 - ex25
  have h69 : (0:ℝ) < x26 := sqrt_pos' ex26 h68
  have h70 : (x26)*x27 = 1 := by linear_combination (rcp_rel ex27 h69.ne')
  have h71 : (0:ℝ) ≤ S0*u1 - s0*u1 := by linear_combination (mul_nonneg h57.le h27)
  have h72 : (0:ℝ) ≤ S0*u1*x27^(2:ℕ) - s0*u1*x27^(2:ℕ) := nonneg_of_mul (pow_pos h69 2) (by linear_combination h71 + (-((S0*u1 - s0*u1)*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ))))*h70)
  have h73 : x29 ≤ X29 := by linear_combination h72 + h44 - h56
  exact h73

/-- response to prior velocity -/
def Fact1 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact1 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact1
  intro hs hu le
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (Graph.row wf s u 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s u 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s u 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s u 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s u 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 32 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 23 33 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 32⟩ rfl) (h.get 4 ⟨.ge, 2, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 32⟩ rfl) (h.get 12 ⟨.ge, 6, 32⟩ rfl) (h.get 14 ⟨.ge, 7, 34⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4).trans (Graph.input wf s u 4 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 6 rfl rfl).trans ((hu 5).trans (Graph.input wf s u 5 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 7 rfl rfl).trans ((hu 6).trans (Graph.input wf s u 6 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 8 rfl rfl).trans ((hu 7).trans (Graph.input wf s u 7 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 9 rfl rfl).trans ((hu 8).trans (Graph.input wf s u 8 9 rfl rfl).symm)) (Graph.row wf s' u' 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s' u' 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s' u' 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s' u' 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s' u' 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s' u' 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s' u' 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s' u' 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s' u' 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s' u' 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s' u' 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s' u' 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s' u' 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s' u' 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s' u' 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s' u' 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s' u' 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s' u' 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s' u' 19 29 (.bin .mul 27 28) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core2 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x32 x33 x34 S0 U0 U1 U2 U3 U4 U5 U6 U7 U8 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 : ℝ)
    (ex10 : x10 = (-u2))
    (ex11 : x11 = (u4 * u8))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = (u3 + x12))
    (ex14 : x14 = (s0 * u1))
    (ex15 : x15 = (u0 * x13))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = (u0 * u5))
    (ex18 : x18 = (u7 * x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u0 * u0))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (u1 + x22))
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x19 * x27))
    (ex29 : x29 = (x27 * x28))
    (ex32 : x32 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex33 : x33 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x32 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x32 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g12 : x32 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g14 : x34 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eU6 : U6 = u6)
    (eU7 : U7 = u7)
    (eX10 : X10 = (-U2))
    (eX11 : X11 = (U4 * U8))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = (U3 + X12))
    (eX14 : X14 = (S0 * U1))
    (eX15 : X15 = (U0 * X13))
    (eX16 : X16 = (X14 + X15))
    (eX17 : X17 = (U0 * U5))
    (eX18 : X18 = (U7 * X17))
    (eX19 : X19 = (X16 + X18))
    (eX20 : X20 = (U0 * U0))
    (eX21 : X21 = (U4 * X20))
    (eX22 : X22 = (X17 + X21))
    (eX23 : X23 = (U1 + X22))
    (eX24 : X24 = (U0 * U6))
    (eX25 : X25 = (X23 + X24))
    (eX26 : X26 = √X25)
    (eX27 : X27 = X26⁻¹)
    (eX28 : X28 = (X19 * X27))
    (eX29 : X29 = (X27 * X28))
    (hl : u8 ≤ U8)
    : x29 ≤ X29 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex32
  have h4 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex33
  have h10 : (0:ℝ) ≤ -1/16 + u4 := by linear_combination g10 - ex32
  have h12 : (0:ℝ) ≤ -1/16 + u5 := by linear_combination g12 - ex32
  have h14 : (0:ℝ) ≤ u6 := by linear_combination g14 - ex34
  have h20 : x21 = u0^(2:ℕ)*u4 := by linear_combination ex21 + (u4)*ex20
  have h21 : x22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination ex22 + ex17 + h20
  have h22 : x23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex23 + h21
  have h23 : x25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex25 + h22 + ex24
  have h27 : (0:ℝ) ≤ U8 - u8 := by linear_combination hl
  have h28 : X17 = u0*u5 := by linear_combination eX17 + (U5)*eU0 + (u0)*eU5
  have h29 : X20 = u0^(2:ℕ) := by linear_combination eX20 + (U0)*eU0 + (u0)*eU0
  have h30 : X21 = u0^(2:ℕ)*u4 := by linear_combination eX21 + (X20)*eU4 + (u4)*h29
  have h31 : X22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination eX22 + h28 + h30
  have h32 : X23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX23 + eU1 + h31
  have h33 : X24 = u0*u6 := by linear_combination eX24 + (U6)*eU0 + (u0)*eU6
  have h34 : X25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX25 + h32 + h33
  have h35 : X25 = x25 := by linear_combination h34 - h23
  have h36 : X26 = x26 := eX26.trans ((congrArg Real.sqrt h35).trans ex26.symm)
  have h37 : x12 = -u2 + u4*u8 := by linear_combination ex12 + ex10 + ex11
  have h38 : x13 = -u2 + u3 + u4*u8 := by linear_combination ex13 + h37
  have h39 : x15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex15 + (u0)*h38
  have h40 : x16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex16 + ex14 + h39
  have h41 : x18 = u0*u5*u7 := by linear_combination ex18 + (u7)*ex17
  have h42 : x19 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination ex19 + h40 + h41
  have h43 : x28 = s0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u4*u8*x27 + u0*u5*u7*x27 := by linear_combination ex28 + (x27)*h42
  have h44 : x29 = s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination ex29 + (x27)*h43
  have h45 : X27 = x27 := eX27.trans ((congrArg Inv.inv h36).trans ex27.symm)
  have h46 : X14 = s0*u1 := by linear_combination eX14 + (U1)*eS0 + (s0)*eU1
  have h47 : X10 = -u2 := by linear_combination eX10 - eU2
  have h48 : X11 = U8*u4 := by linear_combination eX11 + (U8)*eU4
  have h49 : X12 = U8*u4 - u2 := by linear_combination eX12 + h47 + h48
  have h50 : X13 = U8*u4 - u2 + u3 := by linear_combination eX13 + eU3 + h49
  have h51 : X15 = U8*u0*u4 - u0*u2 + u0*u3 := by linear_combination eX15 + (X13)*eU0 + (u0)*h50
  have h52 : X16 = U8*u0*u4 + s0*u1 - u0*u2 + u0*u3 := by linear_combination eX16 + h46 + h51
  have h53 : X18 = u0*u5*u7 := by linear_combination eX18 + (X17)*eU7 + (u7)*h28
  have h54 : X19 = U8*u0*u4 + s0*u1 - u0*u2 + u0*u3 + u0*u5*u7 := by linear_combination eX19 + h52 + h53
  have h55 : X28 = U8*u0*u4*x27 + s0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u5*u7*x27 := by linear_combination eX28 + (X27)*h54 + (U8*u0*u4 + s0*u1 - u0*u2 + u0*u3 + u0*u5*u7)*h45
  have h56 : X29 = U8*u0*u4*x27^(2:ℕ) + s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination eX29 + (X28)*h45 + (x27)*h55
  have h57 : (0:ℝ) < u1 := by linear_combination h4
  have h58 : (0:ℝ) < u0 := by linear_combination h2
  have h59 : (0:ℝ) < u5 := by linear_combination h12
  have h60 : (0:ℝ) < x17 := by linear_combination (mul_pos h58 h59) - ex17
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < x20 := by linear_combination (mul_pos h58 h58) - ex20
  have h63 : (0:ℝ) < x21 := by linear_combination (mul_pos h61 h62) - ex21
  have h64 : (0:ℝ) < x22 := by linear_combination h60 + h63 - ex22
  have h65 : (0:ℝ) < x23 := by linear_combination h57 + h64 - ex23
  have h66 : (0:ℝ) ≤ x24 := by linear_combination (mul_nonneg h58.le h14) - ex24
  have h68 : (0:ℝ) < x25 := by linear_combination h65 + h66 - ex25
  have h69 : (0:ℝ) < x26 := sqrt_pos' ex26 h68
  have h70 : (x26)*x27 = 1 := by linear_combination (rcp_rel ex27 h69.ne')
  have h71 : (0:ℝ) ≤ U8*u0*u4 - u0*u4*u8 := by linear_combination (mul_nonneg (mul_pos h58 h61).le h27)
  have h72 : (0:ℝ) ≤ U8*u0*u4*x27^(2:ℕ) - u0*u4*u8*x27^(2:ℕ) := nonneg_of_mul (pow_pos h69 2) (by linear_combination h71 + (-((U8*u0*u4 - u0*u4*u8)*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ))))*h70)
  have h73 : x29 ≤ X29 := by linear_combination h72 + h44 - h56
  exact h73

/-- response to position error -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 8 → u' i = u i) → u 8 ≤ u' 8 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (Graph.row wf s u 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s u 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s u 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s u 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s u 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 32 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 23 33 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 32⟩ rfl) (h.get 4 ⟨.ge, 2, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 32⟩ rfl) (h.get 12 ⟨.ge, 6, 32⟩ rfl) (h.get 14 ⟨.ge, 7, 34⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 6 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 7 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 8 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 8 rfl rfl).symm)) (Graph.row wf s' u' 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s' u' 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s' u' 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s' u' 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s' u' 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s' u' 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s' u' 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s' u' 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s' u' 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s' u' 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s' u' 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s' u' 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s' u' 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s' u' 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s' u' 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s' u' 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s' u' 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s' u' 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s' u' 19 29 (.bin .mul 27 28) rfl rfl) ((Graph.input wf s u 8 9 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 8 9 rfl rfl).symm))

theorem core3 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x32 x33 x34 S0 U0 U1 U2 U3 U4 U5 U6 U7 U8 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 : ℝ)
    (ex10 : x10 = (-u2))
    (ex11 : x11 = (u4 * u8))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = (u3 + x12))
    (ex14 : x14 = (s0 * u1))
    (ex15 : x15 = (u0 * x13))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = (u0 * u5))
    (ex18 : x18 = (u7 * x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u0 * u0))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (u1 + x22))
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x19 * x27))
    (ex29 : x29 = (x27 * x28))
    (ex32 : x32 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex33 : x33 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x32 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x32 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g12 : x32 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g14 : x34 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eU6 : U6 = u6)
    (eU8 : U8 = u8)
    (eX10 : X10 = (-U2))
    (eX11 : X11 = (U4 * U8))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = (U3 + X12))
    (eX14 : X14 = (S0 * U1))
    (eX15 : X15 = (U0 * X13))
    (eX16 : X16 = (X14 + X15))
    (eX17 : X17 = (U0 * U5))
    (eX18 : X18 = (U7 * X17))
    (eX19 : X19 = (X16 + X18))
    (eX20 : X20 = (U0 * U0))
    (eX21 : X21 = (U4 * X20))
    (eX22 : X22 = (X17 + X21))
    (eX23 : X23 = (U1 + X22))
    (eX24 : X24 = (U0 * U6))
    (eX25 : X25 = (X23 + X24))
    (eX26 : X26 = √X25)
    (eX27 : X27 = X26⁻¹)
    (eX28 : X28 = (X19 * X27))
    (eX29 : X29 = (X27 * X28))
    (hl : u7 ≤ U7)
    : x29 ≤ X29 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex32
  have h4 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex33
  have h10 : (0:ℝ) ≤ -1/16 + u4 := by linear_combination g10 - ex32
  have h12 : (0:ℝ) ≤ -1/16 + u5 := by linear_combination g12 - ex32
  have h14 : (0:ℝ) ≤ u6 := by linear_combination g14 - ex34
  have h20 : x21 = u0^(2:ℕ)*u4 := by linear_combination ex21 + (u4)*ex20
  have h21 : x22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination ex22 + ex17 + h20
  have h22 : x23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex23 + h21
  have h23 : x25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex25 + h22 + ex24
  have h27 : (0:ℝ) ≤ U7 - u7 := by linear_combination hl
  have h28 : X17 = u0*u5 := by linear_combination eX17 + (U5)*eU0 + (u0)*eU5
  have h29 : X20 = u0^(2:ℕ) := by linear_combination eX20 + (U0)*eU0 + (u0)*eU0
  have h30 : X21 = u0^(2:ℕ)*u4 := by linear_combination eX21 + (X20)*eU4 + (u4)*h29
  have h31 : X22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination eX22 + h28 + h30
  have h32 : X23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX23 + eU1 + h31
  have h33 : X24 = u0*u6 := by linear_combination eX24 + (U6)*eU0 + (u0)*eU6
  have h34 : X25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX25 + h32 + h33
  have h35 : X25 = x25 := by linear_combination h34 - h23
  have h36 : X26 = x26 := eX26.trans ((congrArg Real.sqrt h35).trans ex26.symm)
  have h37 : x12 = -u2 + u4*u8 := by linear_combination ex12 + ex10 + ex11
  have h38 : x13 = -u2 + u3 + u4*u8 := by linear_combination ex13 + h37
  have h39 : x15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex15 + (u0)*h38
  have h40 : x16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex16 + ex14 + h39
  have h41 : x18 = u0*u5*u7 := by linear_combination ex18 + (u7)*ex17
  have h42 : x19 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination ex19 + h40 + h41
  have h43 : x28 = s0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u4*u8*x27 + u0*u5*u7*x27 := by linear_combination ex28 + (x27)*h42
  have h44 : x29 = s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination ex29 + (x27)*h43
  have h45 : X27 = x27 := eX27.trans ((congrArg Inv.inv h36).trans ex27.symm)
  have h46 : X14 = s0*u1 := by linear_combination eX14 + (U1)*eS0 + (s0)*eU1
  have h47 : X10 = -u2 := by linear_combination eX10 - eU2
  have h48 : X11 = u4*u8 := by linear_combination eX11 + (U8)*eU4 + (u4)*eU8
  have h49 : X12 = -u2 + u4*u8 := by linear_combination eX12 + h47 + h48
  have h50 : X13 = -u2 + u3 + u4*u8 := by linear_combination eX13 + eU3 + h49
  have h51 : X15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination eX15 + (X13)*eU0 + (u0)*h50
  have h52 : X16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination eX16 + h46 + h51
  have h53 : X18 = U7*u0*u5 := by linear_combination eX18 + (U7)*h28
  have h54 : X19 = U7*u0*u5 + s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination eX19 + h52 + h53
  have h55 : X28 = U7*u0*u5*x27 + s0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u4*u8*x27 := by linear_combination eX28 + (X27)*h54 + (U7*u0*u5 + s0*u1 - u0*u2 + u0*u3 + u0*u4*u8)*h45
  have h56 : X29 = U7*u0*u5*x27^(2:ℕ) + s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) := by linear_combination eX29 + (X28)*h45 + (x27)*h55
  have h57 : (0:ℝ) < u1 := by linear_combination h4
  have h58 : (0:ℝ) < u0 := by linear_combination h2
  have h59 : (0:ℝ) < u5 := by linear_combination h12
  have h60 : (0:ℝ) < x17 := by linear_combination (mul_pos h58 h59) - ex17
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < x20 := by linear_combination (mul_pos h58 h58) - ex20
  have h63 : (0:ℝ) < x21 := by linear_combination (mul_pos h61 h62) - ex21
  have h64 : (0:ℝ) < x22 := by linear_combination h60 + h63 - ex22
  have h65 : (0:ℝ) < x23 := by linear_combination h57 + h64 - ex23
  have h66 : (0:ℝ) ≤ x24 := by linear_combination (mul_nonneg h58.le h14) - ex24
  have h68 : (0:ℝ) < x25 := by linear_combination h65 + h66 - ex25
  have h69 : (0:ℝ) < x26 := sqrt_pos' ex26 h68
  have h70 : (x26)*x27 = 1 := by linear_combination (rcp_rel ex27 h69.ne')
  have h71 : (0:ℝ) ≤ U7*u0*u5 - u0*u5*u7 := by linear_combination (mul_nonneg (mul_pos h58 h59).le h27)
  have h72 : (0:ℝ) ≤ U7*u0*u5*x27^(2:ℕ) - u0*u5*u7*x27^(2:ℕ) := nonneg_of_mul (pow_pos h69 2) (by linear_combination h71 + (-((U7*u0*u5 - u0*u5*u7)*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ))))*h70)
  have h73 : x29 ≤ X29 := by linear_combination h72 + h44 - h56
  exact h73

/-- response to target velocity -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 7 → u' i = u i) → u 7 ≤ u' 7 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (Graph.row wf s u 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s u 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s u 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s u 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s u 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 32 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 23 33 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 32⟩ rfl) (h.get 4 ⟨.ge, 2, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 32⟩ rfl) (h.get 12 ⟨.ge, 6, 32⟩ rfl) (h.get 14 ⟨.ge, 7, 34⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 6 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 7 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 7 rfl rfl).symm)) ((Graph.input wf s' u' 8 9 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 9 rfl rfl).symm)) (Graph.row wf s' u' 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s' u' 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s' u' 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s' u' 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s' u' 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s' u' 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s' u' 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s' u' 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s' u' 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s' u' 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s' u' 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s' u' 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s' u' 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s' u' 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s' u' 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s' u' 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s' u' 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s' u' 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s' u' 19 29 (.bin .mul 27 28) rfl rfl) ((Graph.input wf s u 7 8 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 7 8 rfl rfl).symm))

theorem core4 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x32 x33 x34 S0 U0 U1 U2 U3 U4 U5 U6 U7 U8 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 : ℝ)
    (ex10 : x10 = (-u2))
    (ex11 : x11 = (u4 * u8))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = (u3 + x12))
    (ex14 : x14 = (s0 * u1))
    (ex15 : x15 = (u0 * x13))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = (u0 * u5))
    (ex18 : x18 = (u7 * x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u0 * u0))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (u1 + x22))
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x19 * x27))
    (ex29 : x29 = (x27 * x28))
    (ex32 : x32 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex33 : x33 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x32 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x32 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g12 : x32 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g14 : x34 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eU6 : U6 = u6)
    (eU7 : U7 = u7)
    (eU8 : U8 = u8)
    (eX10 : X10 = (-U2))
    (eX11 : X11 = (U4 * U8))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = (U3 + X12))
    (eX14 : X14 = (S0 * U1))
    (eX15 : X15 = (U0 * X13))
    (eX16 : X16 = (X14 + X15))
    (eX17 : X17 = (U0 * U5))
    (eX18 : X18 = (U7 * X17))
    (eX19 : X19 = (X16 + X18))
    (eX20 : X20 = (U0 * U0))
    (eX21 : X21 = (U4 * X20))
    (eX22 : X22 = (X17 + X21))
    (eX23 : X23 = (U1 + X22))
    (eX24 : X24 = (U0 * U6))
    (eX25 : X25 = (X23 + X24))
    (eX26 : X26 = √X25)
    (eX27 : X27 = X26⁻¹)
    (eX28 : X28 = (X19 * X27))
    (eX29 : X29 = (X27 * X28))
    (hl : u3 ≤ U3)
    : x29 ≤ X29 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex32
  have h4 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex33
  have h10 : (0:ℝ) ≤ -1/16 + u4 := by linear_combination g10 - ex32
  have h12 : (0:ℝ) ≤ -1/16 + u5 := by linear_combination g12 - ex32
  have h14 : (0:ℝ) ≤ u6 := by linear_combination g14 - ex34
  have h20 : x21 = u0^(2:ℕ)*u4 := by linear_combination ex21 + (u4)*ex20
  have h21 : x22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination ex22 + ex17 + h20
  have h22 : x23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex23 + h21
  have h23 : x25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex25 + h22 + ex24
  have h27 : (0:ℝ) ≤ U3 - u3 := by linear_combination hl
  have h28 : X17 = u0*u5 := by linear_combination eX17 + (U5)*eU0 + (u0)*eU5
  have h29 : X20 = u0^(2:ℕ) := by linear_combination eX20 + (U0)*eU0 + (u0)*eU0
  have h30 : X21 = u0^(2:ℕ)*u4 := by linear_combination eX21 + (X20)*eU4 + (u4)*h29
  have h31 : X22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination eX22 + h28 + h30
  have h32 : X23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX23 + eU1 + h31
  have h33 : X24 = u0*u6 := by linear_combination eX24 + (U6)*eU0 + (u0)*eU6
  have h34 : X25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX25 + h32 + h33
  have h35 : X25 = x25 := by linear_combination h34 - h23
  have h36 : X26 = x26 := eX26.trans ((congrArg Real.sqrt h35).trans ex26.symm)
  have h37 : x12 = -u2 + u4*u8 := by linear_combination ex12 + ex10 + ex11
  have h38 : x13 = -u2 + u3 + u4*u8 := by linear_combination ex13 + h37
  have h39 : x15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex15 + (u0)*h38
  have h40 : x16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex16 + ex14 + h39
  have h41 : x18 = u0*u5*u7 := by linear_combination ex18 + (u7)*ex17
  have h42 : x19 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination ex19 + h40 + h41
  have h43 : x28 = s0*u1*x27 - u0*u2*x27 + u0*u3*x27 + u0*u4*u8*x27 + u0*u5*u7*x27 := by linear_combination ex28 + (x27)*h42
  have h44 : x29 = s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u3*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination ex29 + (x27)*h43
  have h45 : X27 = x27 := eX27.trans ((congrArg Inv.inv h36).trans ex27.symm)
  have h46 : X14 = s0*u1 := by linear_combination eX14 + (U1)*eS0 + (s0)*eU1
  have h47 : X10 = -u2 := by linear_combination eX10 - eU2
  have h48 : X11 = u4*u8 := by linear_combination eX11 + (U8)*eU4 + (u4)*eU8
  have h49 : X12 = -u2 + u4*u8 := by linear_combination eX12 + h47 + h48
  have h50 : X13 = U3 - u2 + u4*u8 := by linear_combination eX13 + h49
  have h51 : X15 = U3*u0 - u0*u2 + u0*u4*u8 := by linear_combination eX15 + (X13)*eU0 + (u0)*h50
  have h52 : X16 = U3*u0 + s0*u1 - u0*u2 + u0*u4*u8 := by linear_combination eX16 + h46 + h51
  have h53 : X18 = u0*u5*u7 := by linear_combination eX18 + (X17)*eU7 + (u7)*h28
  have h54 : X19 = U3*u0 + s0*u1 - u0*u2 + u0*u4*u8 + u0*u5*u7 := by linear_combination eX19 + h52 + h53
  have h55 : X28 = U3*u0*x27 + s0*u1*x27 - u0*u2*x27 + u0*u4*u8*x27 + u0*u5*u7*x27 := by linear_combination eX28 + (X27)*h54 + (U3*u0 + s0*u1 - u0*u2 + u0*u4*u8 + u0*u5*u7)*h45
  have h56 : X29 = U3*u0*x27^(2:ℕ) + s0*u1*x27^(2:ℕ) - u0*u2*x27^(2:ℕ) + u0*u4*u8*x27^(2:ℕ) + u0*u5*u7*x27^(2:ℕ) := by linear_combination eX29 + (X28)*h45 + (x27)*h55
  have h57 : (0:ℝ) < u1 := by linear_combination h4
  have h58 : (0:ℝ) < u0 := by linear_combination h2
  have h59 : (0:ℝ) < u5 := by linear_combination h12
  have h60 : (0:ℝ) < x17 := by linear_combination (mul_pos h58 h59) - ex17
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < x20 := by linear_combination (mul_pos h58 h58) - ex20
  have h63 : (0:ℝ) < x21 := by linear_combination (mul_pos h61 h62) - ex21
  have h64 : (0:ℝ) < x22 := by linear_combination h60 + h63 - ex22
  have h65 : (0:ℝ) < x23 := by linear_combination h57 + h64 - ex23
  have h66 : (0:ℝ) ≤ x24 := by linear_combination (mul_nonneg h58.le h14) - ex24
  have h68 : (0:ℝ) < x25 := by linear_combination h65 + h66 - ex25
  have h69 : (0:ℝ) < x26 := sqrt_pos' ex26 h68
  have h70 : (x26)*x27 = 1 := by linear_combination (rcp_rel ex27 h69.ne')
  have h71 : (0:ℝ) ≤ U3*u0 - u0*u3 := by linear_combination (mul_nonneg h58.le h27)
  have h72 : (0:ℝ) ≤ U3*u0*x27^(2:ℕ) - u0*u3*x27^(2:ℕ) := nonneg_of_mul (pow_pos h69 2) (by linear_combination h71 + (-((U3*u0 - u0*u3)*(x26)^(0:ℕ)*(((x26)*x27)^(0:ℕ) + ((x26)*x27)^(1:ℕ))))*h70)
  have h73 : x29 ≤ X29 := by linear_combination h72 + h44 - h56
  exact h73

/-- response to gravity term -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 3 → u' i = u i) → u 3 ≤ u' 3 → (n 0) ≤ (n' 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (Graph.row wf s u 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s u 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s u 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s u 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s u 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 32 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 23 33 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 32⟩ rfl) (h.get 4 ⟨.ge, 2, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 32⟩ rfl) (h.get 12 ⟨.ge, 6, 32⟩ rfl) (h.get 14 ⟨.ge, 7, 34⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 6 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 7 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 8 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 9 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 9 rfl rfl).symm)) (Graph.row wf s' u' 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s' u' 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s' u' 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s' u' 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s' u' 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s' u' 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s' u' 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s' u' 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s' u' 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s' u' 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s' u' 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s' u' 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s' u' 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s' u' 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s' u' 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s' u' 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s' u' 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s' u' 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s' u' 19 29 (.bin .mul 27 28) rfl rfl) ((Graph.input wf s u 3 4 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 3 4 rfl rfl).symm))

theorem core5 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x32 x33 x34 S0 U0 U1 U2 U3 U4 U5 U6 U7 U8 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 : ℝ)
    (ex10 : x10 = (-u2))
    (ex11 : x11 = (u4 * u8))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = (u3 + x12))
    (ex14 : x14 = (s0 * u1))
    (ex15 : x15 = (u0 * x13))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = (u0 * u5))
    (ex18 : x18 = (u7 * x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u0 * u0))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (x17 + x21))
    (ex23 : x23 = (u1 + x22))
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x19 * x27))
    (ex29 : x29 = (x27 * x28))
    (ex32 : x32 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex33 : x33 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x32 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x32 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g12 : x32 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g14 : x34 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eU6 : U6 = u6)
    (eU7 : U7 = u7)
    (eU8 : U8 = u8)
    (eX10 : X10 = (-U2))
    (eX11 : X11 = (U4 * U8))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = (U3 + X12))
    (eX14 : X14 = (S0 * U1))
    (eX15 : X15 = (U0 * X13))
    (eX16 : X16 = (X14 + X15))
    (eX17 : X17 = (U0 * U5))
    (eX18 : X18 = (U7 * X17))
    (eX19 : X19 = (X16 + X18))
    (eX20 : X20 = (U0 * U0))
    (eX21 : X21 = (U4 * X20))
    (eX22 : X22 = (X17 + X21))
    (eX23 : X23 = (U1 + X22))
    (eX24 : X24 = (U0 * U6))
    (eX25 : X25 = (X23 + X24))
    (eX26 : X26 = √X25)
    (eX27 : X27 = X26⁻¹)
    (eX28 : X28 = (X19 * X27))
    (eX29 : X29 = (X27 * X28))
    (hl : u2 ≤ U2)
    : X29 ≤ x29 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex32
  have h4 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex33
  have h10 : (0:ℝ) ≤ -1/16 + u4 := by linear_combination g10 - ex32
  have h12 : (0:ℝ) ≤ -1/16 + u5 := by linear_combination g12 - ex32
  have h14 : (0:ℝ) ≤ u6 := by linear_combination g14 - ex34
  have h20 : x21 = u0^(2:ℕ)*u4 := by linear_combination ex21 + (u4)*ex20
  have h21 : x22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination ex22 + ex17 + h20
  have h22 : x23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex23 + h21
  have h23 : x25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination ex25 + h22 + ex24
  have h27 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
  have h28 : X17 = u0*u5 := by linear_combination eX17 + (U5)*eU0 + (u0)*eU5
  have h29 : X20 = u0^(2:ℕ) := by linear_combination eX20 + (U0)*eU0 + (u0)*eU0
  have h30 : X21 = u0^(2:ℕ)*u4 := by linear_combination eX21 + (X20)*eU4 + (u4)*h29
  have h31 : X22 = u0*u5 + u0^(2:ℕ)*u4 := by linear_combination eX22 + h28 + h30
  have h32 : X23 = u0*u5 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX23 + eU1 + h31
  have h33 : X24 = u0*u6 := by linear_combination eX24 + (U6)*eU0 + (u0)*eU6
  have h34 : X25 = u0*u5 + u0*u6 + u0^(2:ℕ)*u4 + u1 := by linear_combination eX25 + h32 + h33
  have h35 : X25 = x25 := by linear_combination h34 - h23
  have h36 : X26 = x26 := eX26.trans ((congrArg Real.sqrt h35).trans ex26.symm)
  have h37 : X14 = s0*u1 := by linear_combination eX14 + (U1)*eS0 + (s0)*eU1
  have h38 : X11 = u4*u8 := by linear_combination eX11 + (U8)*eU4 + (u4)*eU8
  have h39 : X12 = -U2 + u4*u8 := by linear_combination eX12 + eX10 + h38
  have h40 : X13 = -U2 + u3 + u4*u8 := by linear_combination eX13 + eU3 + h39
  have h41 : X15 = -U2*u0 + u0*u3 + u0*u4*u8 := by linear_combination eX15 + (X13)*eU0 + (u0)*h40
  have h42 : X16 = -U2*u0 + s0*u1 + u0*u3 + u0*u4*u8 := by linear_combination eX16 + h37 + h41
  have h43 : X18 = u0*u5*u7 := by linear_combination eX18 + (X17)*eU7 + (u7)*h28
  have h44 : X19 = -U2*u0 + s0*u1 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination eX19 + h42 + h43
  have h45 : X28 = -U2*X27*u0 + X27*s0*u1 + X27*u0*u3 + X27*u0*u4*u8 + X27*u0*u5*u7 := by linear_combination eX28 + (X27)*h44
  have h46 : X29 = -U2*X27^(2:ℕ)*u0 + X27^(2:ℕ)*s0*u1 + X27^(2:ℕ)*u0*u3 + X27^(2:ℕ)*u0*u4*u8 + X27^(2:ℕ)*u0*u5*u7 := by linear_combination eX29 + (X27)*h45
  have h47 : x26 = X26 := by linear_combination -h36
  have h48 : x27 = X27 := ex27.trans ((congrArg Inv.inv h47).trans eX27.symm)
  have h49 : x12 = -u2 + u4*u8 := by linear_combination ex12 + ex10 + ex11
  have h50 : x13 = -u2 + u3 + u4*u8 := by linear_combination ex13 + h49
  have h51 : x15 = -u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex15 + (u0)*h50
  have h52 : x16 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 := by linear_combination ex16 + ex14 + h51
  have h53 : x18 = u0*u5*u7 := by linear_combination ex18 + (u7)*ex17
  have h54 : x19 = s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7 := by linear_combination ex19 + h52 + h53
  have h55 : x28 = X27*s0*u1 - X27*u0*u2 + X27*u0*u3 + X27*u0*u4*u8 + X27*u0*u5*u7 := by linear_combination ex28 + (x27)*h54 + (s0*u1 - u0*u2 + u0*u3 + u0*u4*u8 + u0*u5*u7)*h48
  have h56 : x29 = X27^(2:ℕ)*s0*u1 - X27^(2:ℕ)*u0*u2 + X27^(2:ℕ)*u0*u3 + X27^(2:ℕ)*u0*u4*u8 + X27^(2:ℕ)*u0*u5*u7 := by linear_combination ex29 + (x28)*h48 + (X27)*h55
  have h57 : (0:ℝ) < u1 := by linear_combination h4
  have h58 : (0:ℝ) < U1 := by linear_combination h57 - eU1
  have h59 : (0:ℝ) < u0 := by linear_combination h2
  have h60 : (0:ℝ) < U0 := by linear_combination h59 - eU0
  have h61 : (0:ℝ) < u5 := by linear_combination h12
  have h62 : (0:ℝ) < U5 := by linear_combination h61 - eU5
  have h63 : (0:ℝ) < X17 := by linear_combination (mul_pos h60 h62) - eX17
  have h64 : (0:ℝ) < u4 := by linear_combination h10
  have h65 : (0:ℝ) < U4 := by linear_combination h64 - eU4
  have h66 : (0:ℝ) < X20 := by linear_combination (mul_pos h60 h60) - eX20
  have h67 : (0:ℝ) < X21 := by linear_combination (mul_pos h65 h66) - eX21
  have h68 : (0:ℝ) < X22 := by linear_combination h63 + h67 - eX22
  have h69 : (0:ℝ) < X23 := by linear_combination h58 + h68 - eX23
  have h70 : (0:ℝ) ≤ U6 := by linear_combination h14 - eU6
  have h71 : (0:ℝ) ≤ X24 := by linear_combination (mul_nonneg h60.le h70) - eX24
  have h73 : (0:ℝ) < X25 := by linear_combination h69 + h71 - eX25
  have h74 : (0:ℝ) < X26 := sqrt_pos' eX26 h73
  have h76 : (0:ℝ) < x26 := by linear_combination h74 + h36
  have h77 : (x26)*X27 = 1 := by linear_combination (rcp_rel eX27 h74.ne') + (-X27)*h36
  have h78 : (0:ℝ) ≤ U2*u0 - u0*u2 := by linear_combination (mul_nonneg h59.le h27)
  have h79 : (0:ℝ) ≤ U2*X27^(2:ℕ)*u0 - X27^(2:ℕ)*u0*u2 := nonneg_of_mul (pow_pos h76 2) (by linear_combination h78 + (-((U2*u0 - u0*u2)*(x26)^(0:ℕ)*(((x26)*X27)^(0:ℕ) + ((x26)*X27)^(1:ℕ))))*h77)
  have h80 : X29 ≤ x29 := by linear_combination h79 + h46 - h56
  exact h80

/-- response to coriolis bias -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 2 → u' i = u i) → u 2 ≤ u' 2 → (n' 0) ≤ (n 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (Graph.row wf s u 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s u 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s u 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s u 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s u 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 22 32 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 23 33 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 32⟩ rfl) (h.get 4 ⟨.ge, 2, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 32⟩ rfl) (h.get 12 ⟨.ge, 6, 32⟩ rfl) (h.get 14 ⟨.ge, 7, 34⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 6 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 7 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 8 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 9 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 9 rfl rfl).symm)) (Graph.row wf s' u' 0 10 (.una .neg 3) rfl rfl) (Graph.row wf s' u' 1 11 (.bin .mul 5 9) rfl rfl) (Graph.row wf s' u' 2 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 3 13 (.bin .add 4 12) rfl rfl) (Graph.row wf s' u' 4 14 (.bin .mul 0 2) rfl rfl) (Graph.row wf s' u' 5 15 (.bin .mul 1 13) rfl rfl) (Graph.row wf s' u' 6 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s' u' 7 17 (.bin .mul 1 6) rfl rfl) (Graph.row wf s' u' 8 18 (.bin .mul 8 17) rfl rfl) (Graph.row wf s' u' 9 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s' u' 10 20 (.bin .mul 1 1) rfl rfl) (Graph.row wf s' u' 11 21 (.bin .mul 5 20) rfl rfl) (Graph.row wf s' u' 12 22 (.bin .add 17 21) rfl rfl) (Graph.row wf s' u' 13 23 (.bin .add 2 22) rfl rfl) (Graph.row wf s' u' 14 24 (.bin .mul 1 7) rfl rfl) (Graph.row wf s' u' 15 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s' u' 16 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s' u' 17 27 (.una .rcp 26) rfl rfl) (Graph.row wf s' u' 18 28 (.bin .mul 19 27) rfl rfl) (Graph.row wf s' u' 19 29 (.bin .mul 27 28) rfl rfl) ((Graph.input wf s u 2 3 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 2 3 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact1 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fun _ _ h' => fact1 h h', fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h', fun _ _ h' => fact4 h h', fun _ _ h' => fact5 h h'⟩

def gPlan : Near.Plan := (.cut [.fwd 10 25] (17) (633825300114114700748351602688) (.cut [.back 17, .fwd 18 2, .fwd 22 2, .fwd 25 5] (2) (2535301200456458802993406410752) (.leaf [.fwd 14 1, .fwd 16 1, .fwd 19 1, .fwd 23 1, .fwd 25 5]) (.leaf [.fwd 23 1, .fwd 25 5])) (.cut [.back 17, .fwd 22 2, .fwd 25 5] (2) (2535301200456458802993406410752) (.cut [.fwd 14 1, .fwd 16 1, .fwd 19 1, .fwd 23 1, .fwd 25 5] (17) (2535301200456458802993406410752) (.leaf [.fwd 18 2, .fwd 22 2, .fwd 25 5]) (.leaf [.back 17, .fwd 20 4, .fwd 25 5])) (.leaf [.fwd 23 1, .fwd 25 5])))
def gStep : StepCert := ⟨100, gPlan, [(0, 689363, 60)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 917505, 68)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (917505, 68)], [(689363, 60)], [], 1, [(689363, 60)], []⟩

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
def stepSource : Source := ⟨1, 8, 1, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .act 0,
    .una .neg 3,
    .bin .mul 5 9,
    .bin .add 10 11,
    .bin .add 4 12,
    .bin .mul 0 2,
    .bin .mul 1 13,
    .bin .add 14 15,
    .bin .mul 1 6,
    .bin .mul 8 17,
    .bin .add 16 18,
    .bin .mul 1 1,
    .bin .mul 5 20,
    .bin .add 17 21,
    .bin .add 2 22,
    .bin .mul 1 7,
    .bin .add 23 24,
    .una .sqrt 25,
    .una .rcp 26,
    .bin .mul 19 27,
    .bin .mul 27 28,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1],
  [29], [⟨.ge, 0, 30⟩, ⟨.le, 0, 31⟩, ⟨.ge, 1, 32⟩, ⟨.le, 1, 33⟩, ⟨.ge, 2, 33⟩, ⟨.le, 2, 31⟩, ⟨.ge, 3, 30⟩, ⟨.le, 3, 31⟩, ⟨.ge, 4, 30⟩, ⟨.le, 4, 31⟩, ⟨.ge, 5, 32⟩, ⟨.le, 5, 31⟩, ⟨.ge, 6, 32⟩, ⟨.le, 6, 31⟩, ⟨.ge, 7, 34⟩, ⟨.le, 7, 31⟩, ⟨.ge, 8, 30⟩, ⟨.le, 8, 31⟩, ⟨.ge, 9, 30⟩, ⟨.le, 9, 31⟩, ⟨.ge, 26, 33⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
