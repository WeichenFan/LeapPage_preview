import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 11, [
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fee666666666666 (19) 20,
    .bin .sub 13 0,
    .lit 0x3ff2d2d2d2d2d2d3 (20) 17,
    .bin .mul 14 15,
    .bin .mul 3 16,
    .bin .sub 12 17,
    .bin .mul 2 18,
    .bin .sub 19 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 20 21,
    .bin .mul 22 22,
    .bin .mul 4 11,
    .bin .sub 23 24,
    .una .sqrt 25,
    .bin .add 22 26,
    .una .rcp 27,
    .bin .mul 11 28,
    .bin .mul 10 29,
    .lit 0x40ac200000000000 (3600) 1,
    .bin .mul 9 31,
    .una .rcp 32,
    .bin .mul 30 33,
    .bin .sub 0 34,
    .lit 0x3fee000000000000 (15) 16,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x400c000000000000 (7) 2,
    .lit 0x4012000000000000 (9) 2,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4014000000000000 (5) 1,
    .lit 0x4018000000000000 (6) 1,
    .lit 0x4034000000000000 (20) 1,
    .lit 0x403e000000000000 (30) 1,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 4 5,
    .bin .sub 20 51,
    .bin .sub 52 6,
    .bin .sub 7 20,
    .bin .mul 44 51,
    .bin .sub 20 55,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 57,
    .lit 0x4046800000000000 (45) 1,
    .bin .sub 59 8,
    .lit 0x402c000000000000 (14) 1],
  [35], [⟨.ge, 0, 21⟩, ⟨.le, 0, 36⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 39⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 41⟩, ⟨.le, 3, 42⟩, ⟨.ge, 4, 43⟩, ⟨.le, 4, 41⟩, ⟨.ge, 5, 44⟩, ⟨.le, 5, 45⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 44⟩, ⟨.ge, 7, 46⟩, ⟨.le, 7, 47⟩, ⟨.ge, 8, 48⟩, ⟨.le, 8, 49⟩, ⟨.ge, 9, 12⟩, ⟨.le, 9, 50⟩, ⟨.ge, 10, 41⟩, ⟨.le, 10, 42⟩, ⟨.ge, 11, 37⟩, ⟨.le, 11, 44⟩, ⟨.ge, 53, 42⟩, ⟨.ge, 54, 42⟩, ⟨.ge, 56, 12⟩, ⟨.ge, 58, 45⟩, ⟨.ge, 60, 61⟩, ⟨.ge, 25, 12⟩, ⟨.ge, 27, 44⟩, ⟨.ge, 29, 37⟩, ⟨.le, 29, 12⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 159, 175, 35, [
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
    .ldF 174 7 0,
    .cvta 10 2,
    .madw 12 1 88 10,
    .ldF 17 12 0,
    .ldF 18 12 8,
    .ldF 19 12 16,
    .ldF 20 12 24,
    .ldF 21 12 32,
    .ldF 22 12 40,
    .ldF 23 12 48,
    .ldF 24 12 56,
    .ldF 25 12 64,
    .ldF 26 12 72,
    .ldF 27 12 80,
    .bin .mul 28 20 27,
    .immF 33 4660134898793709568,
    .bin .mul 31 25 33,
    .una .rcp 34 31,
    .bin .mul 36 20 21,
    .immF 91 4611686018427387904,
    .bin .mul 39 91 36,
    .immF 44 4621819117588971520,
    .bin .sub 42 24 44,
    .immF 46 4631530004285489152,
    .bin .sub 45 46 24,
    .immF 89 0,
    .bit .ge 15 17 89,
    .imm32 158 1,
    .and32 16 158 15,
    .immF 51 4593671619917905920,
    .bit .le 19 17 51,
    .and32 20 16 19,
    .immF 53 4615063718147915776,
    .bit .ge 23 18 53,
    .and32 24 20 23,
    .immF 55 4616752568008179712,
    .bit .le 27 18 55,
    .and32 28 24 27,
    .immF 85 4589168020290535424,
    .bit .ge 31 19 85,
    .and32 32 28 31,
    .immF 87 4598175219545276416,
    .bit .le 35 19 87,
    .and32 36 32 35,
    .immF 61 4575657221408423936,
    .bit .ge 39 20 61,
    .and32 40 36 39,
    .bit .le 43 20 85,
    .and32 44 40 43,
    .bit .ge 47 21 91,
    .and32 48 44 47,
    .immF 93 4620693217682128896,
    .bit .le 51 21 93,
    .and32 52 48 51,
    .immF 81 4607182418800017408,
    .bit .ge 55 22 81,
    .and32 56 52 55,
    .bit .le 59 22 91,
    .and32 60 56 59,
    .immF 73 4617315517961601024,
    .bit .ge 63 23 73,
    .and32 64 60 63,
    .immF 75 4618441417868443648,
    .bit .le 67 23 75,
    .and32 68 64 67,
    .immF 77 4626322717216342016,
    .bit .ge 71 24 77,
    .and32 72 68 71,
    .immF 79 4629137466983448576,
    .bit .le 75 24 79,
    .and32 76 72 75,
    .bit .ge 79 25 81,
    .and32 80 76 79,
    .immF 83 4616189618054758400,
    .bit .le 83 25 83,
    .and32 84 80 83,
    .bit .ge 87 26 85,
    .and32 88 84 87,
    .bit .le 91 26 87,
    .and32 92 88 91,
    .bit .ge 95 27 89,
    .and32 96 92 95,
    .bit .le 99 27 91,
    .and32 100 96 99,
    .bit .ge 103 42 93,
    .and32 104 100 103,
    .immF 95 4624070917402656768,
    .bit .ge 107 45 95,
    .and32 108 104 107,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 158 1,
    .imm32 156 0,
    .movF 173 174], .next⟩,
  ⟨some 3, true, [
    .and32 114 158 108,
    .immF 97 4606732058837280358,
    .bin .sub 96 97 173,
    .immF 101 4607977171675435731,
    .bin .mul 99 96 101,
    .bin .mul 102 19 99,
    .immF 171 4607182418800017408,
    .bin .sub 105 171 102,
    .bin .mul 108 18 105,
    .bin .sub 111 108 17,
    .immF 155 4602678819172646912,
    .bin .mul 114 111 155,
    .bin .mul 117 114 114,
    .bin .sub 120 117 28,
    .una .sqrt 123 120,
    .bin .add 125 114 123,
    .una .rcp 128 125,
    .bin .mul 130 27 128,
    .bin .mul 133 26 130,
    .bin .mul 136 133 34,
    .bin .sub 174 173 136,
    .bin .sub 142 111 36,
    .bin .sub 145 142 22,
    .bin .sub 148 23 111,
    .bin .sub 151 111 39,
    .bit .ge 117 173 155,
    .and32 118 114 117,
    .immF 157 4606619468846596096,
    .bit .le 121 173 157,
    .and32 122 118 121,
    .immF 161 4598175219545276416,
    .bit .ge 125 145 161,
    .and32 126 122 125,
    .bit .ge 129 148 161,
    .and32 130 126 129,
    .bit .ge 133 151 171,
    .and32 134 130 133,
    .bit .ge 137 120 171,
    .and32 138 134 137,
    .immF 167 4611686018427387904,
    .bit .ge 141 125 167,
    .and32 142 138 141,
    .immF 169 0,
    .bit .ge 145 130 169,
    .and32 146 142 145,
    .bit .le 149 130 171,
    .and32 158 146 149,
    .add32 156 156 1,
    .setpR .lt 3 156 8,
    .movF 173 174], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 25 3,
    .madw 27 1 8 25,
    .cvta 29 4,
    .madw 31 1 4 29,
    .stF 27 0 174,
    .st32 31 0 158], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 21, 24, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 57, 58, 59, 60, 61],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 0, 32, 33, 51, 0, 55, 0, 58, 0, 60, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 0, 8, 0, 9, 0, 10, 0, 0, 11, 0, 0, 12, 0, 13, 0, 0, 14, 0, 0, 15, 0, 0, 16, 0, 0, 17, 0, 18, 0, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 27, 0, 0, 28, 0, 0],
  [0, 0, 0],
  [0, 0, 14, 0, 16, 17, 0, 18, 19, 20, 0, 22, 23, 25, 26, 27, 28, 29, 30, 34, 35, 52, 53, 54, 56, 0, 0, 0, 1, 0, 0, 24, 0, 25, 0, 26, 0, 29, 0, 0, 30, 0, 0, 31, 0, 32, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(173, (.val 0)), (19, (.val 3)), (18, (.val 2)), (17, (.val 1)), (28, (.val 24)), (27, (.val 11)), (26, (.val 10)), (34, (.val 33)), (36, (.val 51)), (22, (.val 6)), (23, (.val 7)), (39, (.val 55))], [(158, (.flg true 0)), (108, (.flg false 419430396)), (156, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(174, (.val 0))], [(1, .env), (158, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (801005, 68), (78121, 65), (735605, 68), (655361, 68), (819201, 68), (921917, 67), (38249, 62), (883879, 69), (883879, 69)]

theorem core0 (s0 u0 u1 u2 u3 u10 x21 x36 x37 x38 x39 x41 x42 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 : ℝ)
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex36 : x36 = ((15:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex39 : x39 = ((7:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex42 : x42 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x36 + ((0:ℕ):ℝ)/2^0)
    (g2 : x37 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g4 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (g9 : u3 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g23 : u10 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey2 : y2 = (y1 - s0))
    (ey3 : y3 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (u2 * y4))
    (ey6 : y6 = (y0 - y5))
    (ey7 : y7 = (u1 * y6))
    (ey8 : y8 = (y7 - u0))
    (ey9 : y9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey10 : y10 = (y8 * y9))
    (ey11 : y11 = (y10 * y10))
    (ey12 : y12 = (u3 * u10))
    (ey13 : y13 = (y11 - y12))
    (ey14 : y14 = √y13)
    (ey15 : y15 = (y10 + y14))
    (ey16 : y16 = (y15 * y15))
    (ey17 : y17 = (y12 + y16))
    (ey18 : y18 = (y8 * y15))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y19 = y20 := by
  have h0 : (0:ℝ) ≤ -1/2 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 15/16 - s0 := by linear_combination g1 + ex36
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex37
  have h3 : (0:ℝ) ≤ 1/8 - u0 := by linear_combination g3 + ex38
  have h4 : (0:ℝ) ≤ -7/2 + u1 := by linear_combination g4 - ex39
  have h6 : (0:ℝ) ≤ -1/16 + u2 := by linear_combination g6 - ex41
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g7 + ex42
  have h9 : (0:ℝ) ≤ 1/16 - u3 := by linear_combination g9 + ex41
  have h10 : (0:ℝ) ≤ u10 := by linear_combination g22 - ex37
  have h11 : (0:ℝ) ≤ 2 - u10 := by linear_combination g23 + ex44
  have h12 : y2 = 19/20 - s0 := by linear_combination ey2 + ey1
  have h13 : y4 = 19/17 - 20/17*s0 := by linear_combination ey4 + (y3)*h12 + (19/20 - s0)*ey3
  have h14 : y5 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ey5 + (u2)*h13
  have h15 : y6 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ey6 + ey0 - h14
  have h16 : y7 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ey7 + (u1)*h15
  have h17 : y8 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ey8 + h16
  have h18 : y10 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ey10 + (y9)*h17 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ey9
  have h19 : y11 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey11 + (y10)*h18 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h18
  have h20 : y13 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ey13 + h19 - ey12
  have h21 : y15 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14 := by linear_combination ey15 + h18
  have h22 : y16 = -10/17*s0*u0*u1*u2 + 20/17*s0*u1*u2*y14 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 - u0*y14 + 1/4*u0^(2:ℕ) - 19/17*u1*u2*y14 + u1*y14 + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) + y14^(2:ℕ) := by linear_combination ey16 + (y15)*h21 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)*h21
  have h23 : y17 = -10/17*s0*u0*u1*u2 + 20/17*s0*u1*u2*y14 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 - u0*y14 + 1/4*u0^(2:ℕ) - 19/17*u1*u2*y14 + u1*y14 + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) + u10*u3 + y14^(2:ℕ) := by linear_combination ey17 + ey12 + h22
  have h24 : y18 = -20/17*s0*u0*u1*u2 + 20/17*s0*u1*u2*y14 + 20/17*s0*u1^(2:ℕ)*u2 - 380/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 200/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - u0*u1 + 19/17*u0*u1*u2 - u0*y14 + 1/2*u0^(2:ℕ) - 19/17*u1*u2*y14 + u1*y14 + 1/2*u1^(2:ℕ) - 19/17*u1^(2:ℕ)*u2 + 361/578*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey18 + (y15)*h17 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*h21
  have h25 : y19 = 10/17*s0*u0*u1*u2 - 10/17*s0*u1^(2:ℕ)*u2 + 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) - 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) + 1/2*u0*u1 - 19/34*u0*u1*u2 - 1/4*u0^(2:ℕ) - 1/4*u1^(2:ℕ) + 19/34*u1^(2:ℕ)*u2 - 361/1156*u1^(2:ℕ)*u2^(2:ℕ) + u10*u3 + y14^(2:ℕ) := by linear_combination ey19 + h23 - h24
  have h26 : (0:ℝ) < u1 := by linear_combination h4
  have h28 : (0:ℝ) < u2 := by linear_combination h6
  have h29 : (0:ℝ) < s0 := by linear_combination h0
  have h39 : (0:ℝ) < -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination 1/28*h4 + 1/16*h11 + 16427641/108756480*(pow_pos h26 2) + 1/4*(sq_nonneg (u0^(1:ℕ))) + 1087/7616*(mul_nonneg (pow_pos h26 2).le h3) + 1/98*(mul_nonneg h26.le h4) + 2459/8670*(mul_nonneg (pow_pos h26 2).le h7) + 2386/4335*(mul_nonneg (mul_pos (pow_pos h26 2) h28).le h0) + 656/4335*(mul_nonneg (mul_pos (mul_pos h29 (pow_pos h26 2)) h28).le h7) + 1087/7616*(mul_nonneg (mul_nonneg h2 h26.le) h4) + 1/136*(mul_nonneg (mul_nonneg h2 h26.le) h6) + 1444/4335*(mul_nonneg (mul_pos (pow_pos h26 2) (pow_pos h28 2)).le h1) + 100/289*(mul_nonneg (mul_pos (mul_pos h29 (pow_pos h26 2)) (pow_pos h28 2)).le h0) + 10/17*(mul_nonneg (mul_nonneg (mul_nonneg h2 h26.le) h28.le) h1) + (mul_nonneg h10 h9)
  have h40 : (0:ℝ) < y13 := by linear_combination h39 - h20
  have h41 : y14^(2:ℕ) = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination (sqrt_rel ey14 h40.le) + h20
  have h42 : 10/17*s0*u0*u1*u2 - 10/17*s0*u1^(2:ℕ)*u2 + 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) - 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) + 1/2*u0*u1 - 19/34*u0*u1*u2 - 1/4*u0^(2:ℕ) - 1/4*u1^(2:ℕ) + 19/34*u1^(2:ℕ)*u2 - 361/1156*u1^(2:ℕ)*u2^(2:ℕ) + u10*u3 + y14^(2:ℕ) = 0 := by linear_combination ((1)*(y14^(0:ℕ)*(-10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3)^(0:ℕ)))*h41
  have h43 : y19 = y20 := by linear_combination h25 - ey20 + h42
  exact h43

/-- terminal quadratic residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((((u 3) * (u 10)) + ((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10)))) * (((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10)))))) - ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10)))))) = (0:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 10 11 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 11) (g.valR s u 21) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 41) (g.valR s u 42) (g.valR s u 44) (1:ℝ) (19/20:ℝ) _ (20/17:ℝ) _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 9 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 24 36 (.lit 0x3fee000000000000 (15) 16) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 38 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 27 39 (.lit 0x400c000000000000 (7) 2) rfl rfl) (Graph.row wf s u 29 41 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 30 42 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 32 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 36⟩ rfl) (h.get 2 ⟨.ge, 1, 37⟩ rfl) (h.get 3 ⟨.le, 1, 38⟩ rfl) (h.get 4 ⟨.ge, 2, 39⟩ rfl) (h.get 6 ⟨.ge, 3, 41⟩ rfl) (h.get 7 ⟨.le, 3, 42⟩ rfl) (h.get 9 ⟨.le, 4, 41⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) (h.get 23 ⟨.le, 11, 44⟩ rfl) (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core1 (s0 u0 u1 u2 u3 u10 x21 x36 x37 x38 x39 x41 x42 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 : ℝ)
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex36 : x36 = ((15:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex39 : x39 = ((7:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex42 : x42 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x36 + ((0:ℕ):ℝ)/2^0)
    (g2 : x37 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g4 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (g9 : u3 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g23 : u10 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey2 : y2 = (y1 - s0))
    (ey3 : y3 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (u2 * y4))
    (ey6 : y6 = (y0 - y5))
    (ey7 : y7 = (u1 * y6))
    (ey8 : y8 = (y7 - u0))
    (ey9 : y9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey10 : y10 = (y8 * y9))
    (ey11 : y11 = (y10 * y10))
    (ey12 : y12 = (u3 * u10))
    (ey13 : y13 = (y11 - y12))
    (ey14 : y14 = √y13)
    (ey15 : y15 = (y10 + y14))
    (ey16 : y16 = y15⁻¹)
    (ey17 : y17 = (u10 * y16))
    (ey18 : y18 = (y15 * y17))
    : y18 = u10 := by
  have h0 : (0:ℝ) ≤ -1/2 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 15/16 - s0 := by linear_combination g1 + ex36
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex37
  have h3 : (0:ℝ) ≤ 1/8 - u0 := by linear_combination g3 + ex38
  have h4 : (0:ℝ) ≤ -7/2 + u1 := by linear_combination g4 - ex39
  have h6 : (0:ℝ) ≤ -1/16 + u2 := by linear_combination g6 - ex41
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g7 + ex42
  have h9 : (0:ℝ) ≤ 1/16 - u3 := by linear_combination g9 + ex41
  have h10 : (0:ℝ) ≤ u10 := by linear_combination g22 - ex37
  have h11 : (0:ℝ) ≤ 2 - u10 := by linear_combination g23 + ex44
  have h12 : y2 = 19/20 - s0 := by linear_combination ey2 + ey1
  have h13 : y4 = 19/17 - 20/17*s0 := by linear_combination ey4 + (y3)*h12 + (19/20 - s0)*ey3
  have h14 : y5 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ey5 + (u2)*h13
  have h15 : y6 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ey6 + ey0 - h14
  have h16 : y7 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ey7 + (u1)*h15
  have h17 : y8 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ey8 + h16
  have h18 : y10 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ey10 + (y9)*h17 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ey9
  have h19 : y11 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey11 + (y10)*h18 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h18
  have h20 : y13 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ey13 + h19 - ey12
  have h21 : y15 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14 := by linear_combination ey15 + h18
  have h22 : y18 = 10/17*s0*u1*u10*u2*y16 - 1/2*u0*u10*y16 - 19/34*u1*u10*u2*y16 + 1/2*u1*u10*y16 + u10*y14*y16 := by linear_combination ey18 + (y17)*h21 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)*ey17
  have h23 : (0:ℝ) < u1 := by linear_combination h4
  have h25 : (0:ℝ) < u2 := by linear_combination h6
  have h26 : (0:ℝ) < s0 := by linear_combination h0
  have h30 : (0:ℝ) < 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination 99/119*h23 + 2/7*(mul_nonneg h23.le h3) + 9/17*(mul_nonneg h23.le h7) + 20/17*(mul_nonneg (mul_pos h23 h25).le h0) + 2/7*(mul_nonneg h2 h4)
  have h31 : (0:ℝ) < y8 := by linear_combination h30 - h17
  have h32 : (0:ℝ) < y9 := by linear_combination -ey9
  have h33 : (0:ℝ) < y10 := by linear_combination (mul_pos h31 h32) - ey10
  have h36 : (0:ℝ) < -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination 1/28*h4 + 1/16*h11 + 16427641/108756480*(pow_pos h23 2) + 1/4*(sq_nonneg (u0^(1:ℕ))) + 1087/7616*(mul_nonneg (pow_pos h23 2).le h3) + 1/98*(mul_nonneg h23.le h4) + 2459/8670*(mul_nonneg (pow_pos h23 2).le h7) + 2386/4335*(mul_nonneg (mul_pos (pow_pos h23 2) h25).le h0) + 656/4335*(mul_nonneg (mul_pos (mul_pos h26 (pow_pos h23 2)) h25).le h7) + 1087/7616*(mul_nonneg (mul_nonneg h2 h23.le) h4) + 1/136*(mul_nonneg (mul_nonneg h2 h23.le) h6) + 1444/4335*(mul_nonneg (mul_pos (pow_pos h23 2) (pow_pos h25 2)).le h1) + 100/289*(mul_nonneg (mul_pos (mul_pos h26 (pow_pos h23 2)) (pow_pos h25 2)).le h0) + 10/17*(mul_nonneg (mul_nonneg (mul_nonneg h2 h23.le) h25.le) h1) + (mul_nonneg h10 h9)
  have h37 : (0:ℝ) < y13 := by linear_combination h36 - h20
  have h39 : (0:ℝ) < y14 := sqrt_pos' ey14 h37
  have h40 : (0:ℝ) < y15 := by linear_combination h33 + h39 - ey15
  have h41 : (0:ℝ) < 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14 := by linear_combination h40 + h21
  have h42 : (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)*y16 = 1 := by linear_combination (rcp_rel ey16 h40.ne') + (-y16)*h21
  have h43 : 10/17*s0*u1*u10*u2*y16 - 1/2*u0*u10*y16 - 19/34*u1*u10*u2*y16 + 1/2*u1*u10*y16 - u10 + u10*y14*y16 = 0 := zero_of_mul (pow_pos h41 1).ne' (by linear_combination ((10/17*s0*u1*u10*u2 - 1/2*u0*u10 + 1/2*u1*u10 - 19/34*u1*u10*u2 + u10*y14)*(10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)^(0:ℕ)*(((10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)*y16)^(0:ℕ)))*h42)
  have h44 : y18 = u10 := by linear_combination h22 + h43
  exact h44

/-- terminal power balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10)))) * ((u 10) * (((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10))))⁻¹)) = (u 10)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 10 11 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 11) (g.valR s u 21) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 41) (g.valR s u 42) (g.valR s u 44) (1:ℝ) (19/20:ℝ) _ (20/17:ℝ) _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 9 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 24 36 (.lit 0x3fee000000000000 (15) 16) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 38 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 27 39 (.lit 0x400c000000000000 (7) 2) rfl rfl) (Graph.row wf s u 29 41 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 30 42 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 32 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 36⟩ rfl) (h.get 2 ⟨.ge, 1, 37⟩ rfl) (h.get 3 ⟨.le, 1, 38⟩ rfl) (h.get 4 ⟨.ge, 2, 39⟩ rfl) (h.get 6 ⟨.ge, 3, 41⟩ rfl) (h.get 7 ⟨.le, 3, 42⟩ rfl) (h.get 9 ⟨.le, 4, 41⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) (h.get 23 ⟨.le, 11, 44⟩ rfl) (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 u0 u1 u2 u3 u8 u9 u10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex14 : x14 = (x13 - s0))
    (ex15 : x15 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (u2 * x16))
    (ex18 : x18 = (x12 - x17))
    (ex19 : x19 = (u1 * x18))
    (ex20 : x20 = (x19 - u0))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = (x22 * x22))
    (ex24 : x24 = (u3 * u10))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = (x22 + x26))
    (ex28 : x28 = x27⁻¹)
    (ex29 : x29 = (u10 * x28))
    (ex30 : x30 = (u9 * x29))
    (ex31 : x31 = ((3600:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = (u8 * x31))
    (ex33 : x33 = x32⁻¹)
    (ex34 : x34 = (x30 * x33))
    (ex35 : x35 = (s0 - x34))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey2 : y2 = (y1 - s0))
    (ey3 : y3 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (u2 * y4))
    (ey6 : y6 = (y0 - y5))
    (ey7 : y7 = (u1 * y6))
    (ey8 : y8 = (y7 - u0))
    (ey9 : y9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey10 : y10 = (y8 * y9))
    (ey11 : y11 = (y10 * y10))
    (ey12 : y12 = (u3 * u10))
    (ey13 : y13 = (y11 - y12))
    (ey14 : y14 = √y13)
    (ey15 : y15 = (y10 + y14))
    (ey16 : y16 = y15⁻¹)
    (ey17 : y17 = (u10 * y16))
    (ey18 : y18 = (u9 * y17))
    (ey19 : y19 = ((3600:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey20 : y20 = (u8 * y19))
    (ey21 : y21 = y20⁻¹)
    (ey22 : y22 = (y18 * y21))
    (ey23 : y23 = (x35 + y22))
    : y23 = s0 := by
  have h16 : x14 = 19/20 - s0 := by linear_combination ex14 + ex13
  have h17 : x16 = 19/17 - 20/17*s0 := by linear_combination ex16 + (x15)*h16 + (19/20 - s0)*ex15
  have h18 : x17 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ex17 + (u2)*h17
  have h19 : x18 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ex18 + ex12 - h18
  have h20 : x19 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ex19 + (u1)*h19
  have h21 : x20 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ex20 + h20
  have h22 : x22 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ex22 + (x21)*h21 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ex21
  have h23 : x23 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex23 + (x22)*h22 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h22
  have h24 : x25 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ex25 + h23 - ex24
  have h26 : x27 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + x26 := by linear_combination ex27 + h22
  have h30 : x30 = u10*u9*x28 := by linear_combination ex30 + (u9)*ex29
  have h31 : x32 = 3600*u8 := by linear_combination ex32 + (u8)*ex31
  have h32 : x34 = u10*u9*x28*x33 := by linear_combination ex34 + (x33)*h30
  have h33 : x35 = s0 - u10*u9*x28*x33 := by linear_combination ex35 - h32
  have h34 : y2 = 19/20 - s0 := by linear_combination ey2 + ey1
  have h35 : y4 = 19/17 - 20/17*s0 := by linear_combination ey4 + (y3)*h34 + (19/20 - s0)*ey3
  have h36 : y5 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ey5 + (u2)*h35
  have h37 : y6 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ey6 + ey0 - h36
  have h38 : y7 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ey7 + (u1)*h37
  have h39 : y8 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ey8 + h38
  have h40 : y10 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ey10 + (y9)*h39 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ey9
  have h41 : y11 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey11 + (y10)*h40 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h40
  have h42 : y13 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ey13 + h41 - ey12
  have h43 : y13 = x25 := by linear_combination h42 - h24
  have h44 : y14 = x26 := ey14.trans ((congrArg Real.sqrt h43).trans ex26.symm)
  have h45 : y15 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + x26 := by linear_combination ey15 + h40 + h44
  have h46 : y15 = x27 := by linear_combination h45 - h26
  have h47 : y16 = x28 := ey16.trans ((congrArg Inv.inv h46).trans ex28.symm)
  have h48 : y17 = u10*x28 := by linear_combination ey17 + (u10)*h47
  have h49 : y18 = u10*u9*x28 := by linear_combination ey18 + (u9)*h48
  have h50 : y20 = 3600*u8 := by linear_combination ey20 + (u8)*ey19
  have h51 : y20 = x32 := by linear_combination h50 - h31
  have h52 : y21 = x33 := ey21.trans ((congrArg Inv.inv h51).trans ex33.symm)
  have h53 : y22 = u10*u9*x28*x33 := by linear_combination ey22 + (y21)*h49 + (u10*u9*x28)*h52
  have h54 : y23 = s0 := by linear_combination ey23 + h33 + h53
  exact h54

/-- coulomb balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 0) + (((u 9) * ((u 10) * (((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10))))⁻¹)) * ((u 8) * (3600:ℝ))⁻¹)) = (s 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 9 10 rfl rfl), ← (Graph.input wf s u 10 11 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 8 9 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (1:ℝ) (19/20:ℝ) _ (20/17:ℝ) _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ (3600:ℝ) _ _ _ _ (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 13 (.lit 0x3fee666666666666 (19) 20) rfl rfl) (Graph.row wf s u 2 14 (.bin .sub 13 0) rfl rfl) (Graph.row wf s u 3 15 (.lit 0x3ff2d2d2d2d2d2d3 (20) 17) rfl rfl) (Graph.row wf s u 4 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 5 17 (.bin .mul 3 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .sub 12 17) rfl rfl) (Graph.row wf s u 7 19 (.bin .mul 2 18) rfl rfl) (Graph.row wf s u 8 20 (.bin .sub 19 1) rfl rfl) (Graph.row wf s u 9 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .mul 22 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .mul 4 11) rfl rfl) (Graph.row wf s u 13 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 14 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 15 27 (.bin .add 22 26) rfl rfl) (Graph.row wf s u 16 28 (.una .rcp 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .mul 11 28) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 10 29) rfl rfl) (Graph.row wf s u 19 31 (.lit 0x40ac200000000000 (3600) 1) rfl rfl) (Graph.row wf s u 20 32 (.bin .mul 9 31) rfl rfl) (Graph.row wf s u 21 33 (.una .rcp 32) rfl rfl) (Graph.row wf s u 22 34 (.bin .mul 30 33) rfl rfl) (Graph.row wf s u 23 35 (.bin .sub 0 34) rfl rfl) (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core3 (s0 u0 u1 u2 u3 u10 x21 x36 x37 x38 x39 x41 x42 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 : ℝ)
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex36 : x36 = ((15:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex39 : x39 = ((7:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex42 : x42 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x36 + ((0:ℕ):ℝ)/2^0)
    (g2 : x37 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g4 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (g9 : u3 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g23 : u10 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey3 : y3 = (y2 - s0))
    (ey4 : y4 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (u2 * y5))
    (ey7 : y7 = (y1 - y6))
    (ey8 : y8 = (u1 * y7))
    (ey9 : y9 = (y8 - u0))
    (ey10 : y10 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey11 : y11 = (y9 * y10))
    (ey12 : y12 = (y11 * y11))
    (ey13 : y13 = (u3 * u10))
    (ey14 : y14 = (y12 - y13))
    (ey15 : y15 = √y14)
    (ey16 : y16 = (y11 + y15))
    (ey17 : y17 = y16⁻¹)
    (ey18 : y18 = (u10 * y17))
    : y0 ≤ y18 := by
  have h0 : (0:ℝ) ≤ -1/2 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 15/16 - s0 := by linear_combination g1 + ex36
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex37
  have h3 : (0:ℝ) ≤ 1/8 - u0 := by linear_combination g3 + ex38
  have h4 : (0:ℝ) ≤ -7/2 + u1 := by linear_combination g4 - ex39
  have h6 : (0:ℝ) ≤ -1/16 + u2 := by linear_combination g6 - ex41
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g7 + ex42
  have h9 : (0:ℝ) ≤ 1/16 - u3 := by linear_combination g9 + ex41
  have h10 : (0:ℝ) ≤ u10 := by linear_combination g22 - ex37
  have h11 : (0:ℝ) ≤ 2 - u10 := by linear_combination g23 + ex44
  have h12 : y3 = 19/20 - s0 := by linear_combination ey3 + ey2
  have h13 : y5 = 19/17 - 20/17*s0 := by linear_combination ey5 + (y4)*h12 + (19/20 - s0)*ey4
  have h14 : y6 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ey6 + (u2)*h13
  have h15 : y7 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ey7 + ey1 - h14
  have h16 : y8 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ey8 + (u1)*h15
  have h17 : y9 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ey9 + h16
  have h18 : y11 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ey11 + (y10)*h17 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ey10
  have h19 : y12 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey12 + (y11)*h18 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h18
  have h20 : y14 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ey14 + h19 - ey13
  have h22 : (0:ℝ) < u1 := by linear_combination h4
  have h24 : (0:ℝ) < u2 := by linear_combination h6
  have h26 : (0:ℝ) < s0 := by linear_combination h0
  have h30 : (0:ℝ) < -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination 1/28*h4 + 1/16*h11 + 16427641/108756480*(pow_pos h22 2) + 1/4*(sq_nonneg (u0^(1:ℕ))) + 1087/7616*(mul_nonneg (pow_pos h22 2).le h3) + 1/98*(mul_nonneg h22.le h4) + 2459/8670*(mul_nonneg (pow_pos h22 2).le h7) + 2386/4335*(mul_nonneg (mul_pos (pow_pos h22 2) h24).le h0) + 656/4335*(mul_nonneg (mul_pos (mul_pos h26 (pow_pos h22 2)) h24).le h7) + 1087/7616*(mul_nonneg (mul_nonneg h2 h22.le) h4) + 1/136*(mul_nonneg (mul_nonneg h2 h22.le) h6) + 1444/4335*(mul_nonneg (mul_pos (pow_pos h22 2) (pow_pos h24 2)).le h1) + 100/289*(mul_nonneg (mul_pos (mul_pos h26 (pow_pos h22 2)) (pow_pos h24 2)).le h0) + 10/17*(mul_nonneg (mul_nonneg (mul_nonneg h2 h22.le) h24.le) h1) + (mul_nonneg h10 h9)
  have h31 : (0:ℝ) < y14 := by linear_combination h30 - h20
  have h36 : (0:ℝ) < 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination 99/119*h22 + 2/7*(mul_nonneg h22.le h3) + 9/17*(mul_nonneg h22.le h7) + 20/17*(mul_nonneg (mul_pos h22 h24).le h0) + 2/7*(mul_nonneg h2 h4)
  have h37 : (0:ℝ) < y9 := by linear_combination h36 - h17
  have h38 : (0:ℝ) < y10 := by linear_combination -ey10
  have h39 : (0:ℝ) < y11 := by linear_combination (mul_pos h37 h38) - ey11
  have h40 : (0:ℝ) < y15 := sqrt_pos' ey15 h31
  have h41 : (0:ℝ) < y16 := by linear_combination h39 + h40 - ey16
  have h42 : (0:ℝ) < y17 := rcp_pos ey17 h41
  have h43 : (0:ℝ) ≤ u10*y17 := by linear_combination (mul_nonneg h10 h42.le)
  have h44 : y0 ≤ y18 := by linear_combination h43 + ey0 - ey18
  exact h44

/-- current is nonnegative -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ ((u 10) * (((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10))))⁻¹)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 10 11 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 11) (g.valR s u 21) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 41) (g.valR s u 42) (g.valR s u 44) (0:ℝ) (1:ℝ) (19/20:ℝ) _ (20/17:ℝ) _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 9 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 24 36 (.lit 0x3fee000000000000 (15) 16) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 38 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 27 39 (.lit 0x400c000000000000 (7) 2) rfl rfl) (Graph.row wf s u 29 41 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 30 42 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 32 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 36⟩ rfl) (h.get 2 ⟨.ge, 1, 37⟩ rfl) (h.get 3 ⟨.le, 1, 38⟩ rfl) (h.get 4 ⟨.ge, 2, 39⟩ rfl) (h.get 6 ⟨.ge, 3, 41⟩ rfl) (h.get 7 ⟨.le, 3, 42⟩ rfl) (h.get 9 ⟨.le, 4, 41⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) (h.get 23 ⟨.le, 11, 44⟩ rfl) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 u0 u1 u2 u3 u4 u10 x21 x36 x37 x38 x39 x41 x42 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 : ℝ)
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex36 : x36 = ((15:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex39 : x39 = ((7:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex42 : x42 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x36 + ((0:ℕ):ℝ)/2^0)
    (g2 : x37 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g4 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (g9 : u3 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g10 : x44 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g23 : u10 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey2 : y2 = (y1 - s0))
    (ey3 : y3 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (u2 * y4))
    (ey6 : y6 = (y0 - y5))
    (ey7 : y7 = (u1 * y6))
    (ey8 : y8 = (y7 - u0))
    (ey9 : y9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey10 : y10 = (y8 * y9))
    (ey11 : y11 = (y10 * y10))
    (ey12 : y12 = (u3 * u10))
    (ey13 : y13 = (y11 - y12))
    (ey14 : y14 = √y13)
    (ey15 : y15 = (y10 + y14))
    (ey16 : y16 = y15⁻¹)
    (ey17 : y17 = (u10 * y16))
    : y17 ≤ u4 := by
  have h0 : (0:ℝ) ≤ -1/2 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 15/16 - s0 := by linear_combination g1 + ex36
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex37
  have h3 : (0:ℝ) ≤ 1/8 - u0 := by linear_combination g3 + ex38
  have h4 : (0:ℝ) ≤ -7/2 + u1 := by linear_combination g4 - ex39
  have h6 : (0:ℝ) ≤ -1/16 + u2 := by linear_combination g6 - ex41
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g7 + ex42
  have h9 : (0:ℝ) ≤ 1/16 - u3 := by linear_combination g9 + ex41
  have h10 : (0:ℝ) ≤ -2 + u4 := by linear_combination g10 - ex44
  have h12 : (0:ℝ) ≤ u10 := by linear_combination g22 - ex37
  have h13 : (0:ℝ) ≤ 2 - u10 := by linear_combination g23 + ex44
  have h14 : y2 = 19/20 - s0 := by linear_combination ey2 + ey1
  have h15 : y4 = 19/17 - 20/17*s0 := by linear_combination ey4 + (y3)*h14 + (19/20 - s0)*ey3
  have h16 : y5 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ey5 + (u2)*h15
  have h17 : y6 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ey6 + ey0 - h16
  have h18 : y7 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ey7 + (u1)*h17
  have h19 : y8 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ey8 + h18
  have h20 : y10 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ey10 + (y9)*h19 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ey9
  have h21 : y11 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey11 + (y10)*h20 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h20
  have h22 : y13 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ey13 + h21 - ey12
  have h23 : y15 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14 := by linear_combination ey15 + h20
  have h24 : (0:ℝ) < u4 := by linear_combination h10
  have h25 : (0:ℝ) < u1 := by linear_combination h4
  have h27 : (0:ℝ) < u2 := by linear_combination h6
  have h29 : (0:ℝ) < s0 := by linear_combination h0
  have h33 : (0:ℝ) < -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination 1/28*h4 + 1/16*h13 + 16427641/108756480*(pow_pos h25 2) + 1/4*(sq_nonneg (u0^(1:ℕ))) + 1087/7616*(mul_nonneg (pow_pos h25 2).le h3) + 1/98*(mul_nonneg h25.le h4) + 2459/8670*(mul_nonneg (pow_pos h25 2).le h7) + 2386/4335*(mul_nonneg (mul_pos (pow_pos h25 2) h27).le h0) + 656/4335*(mul_nonneg (mul_pos (mul_pos h29 (pow_pos h25 2)) h27).le h7) + 1087/7616*(mul_nonneg (mul_nonneg h2 h25.le) h4) + 1/136*(mul_nonneg (mul_nonneg h2 h25.le) h6) + 1444/4335*(mul_nonneg (mul_pos (pow_pos h25 2) (pow_pos h27 2)).le h1) + 100/289*(mul_nonneg (mul_pos (mul_pos h29 (pow_pos h25 2)) (pow_pos h27 2)).le h0) + 10/17*(mul_nonneg (mul_nonneg (mul_nonneg h2 h25.le) h27.le) h1) + (mul_nonneg h12 h9)
  have h34 : (0:ℝ) < y13 := by linear_combination h33 - h22
  have h39 : (0:ℝ) < 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination 99/119*h25 + 2/7*(mul_nonneg h25.le h3) + 9/17*(mul_nonneg h25.le h7) + 20/17*(mul_nonneg (mul_pos h25 h27).le h0) + 2/7*(mul_nonneg h2 h4)
  have h40 : (0:ℝ) < y8 := by linear_combination h39 - h19
  have h41 : (0:ℝ) < y9 := by linear_combination -ey9
  have h42 : (0:ℝ) < y10 := by linear_combination (mul_pos h40 h41) - ey10
  have h43 : (0:ℝ) < y14 := sqrt_pos' ey14 h34
  have h44 : (0:ℝ) < y15 := by linear_combination h42 + h43 - ey15
  have h46 : (0:ℝ) < 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14 := by linear_combination h44 + h23
  have h47 : (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)*y16 = 1 := by linear_combination (rcp_rel ey16 h44.ne') + (-y16)*h23
  have h48 : (0:ℝ) ≤ 10/17*s0*u1*u2*u4 - 1/2*u0*u4 - 19/34*u1*u2*u4 + 1/2*u1*u4 - u10 + u4*y14 := by linear_combination 4/7*h4 + h13 + 68/99*(mul_pos h24 h43) + 68/693*(mul_nonneg (mul_pos h25 h24).le h3) + 2/11*(mul_nonneg (mul_pos h25 h24).le h7) + 2/7*(mul_nonneg h25.le h10) + 31/99*(mul_pos h24 h46) + 40/99*(mul_nonneg (mul_pos (mul_pos h25 h27) h24).le h0) + 68/693*(mul_nonneg (mul_nonneg h2 h24.le) h4)
  have h49 : (0:ℝ) ≤ -u10*y16 + u4 := nonneg_of_mul (pow_pos h46 1) (by linear_combination h48 + (-((-u10)*(10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)^(0:ℕ)*(((10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + y14)*y16)^(0:ℕ))))*h47)
  have h50 : y17 ≤ u4 := by linear_combination h49 + ey17
  exact h50

/-- current is below the bus limit -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((u 10) * (((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) + √((((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ)) * ((((u 1) * ((1:ℝ) - ((u 2) * (((19/20:ℝ) - (s 0)) * (20/17:ℝ))))) - (u 0)) * (1/2:ℝ))) - ((u 3) * (u 10))))⁻¹) ≤ (u 4)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 10 11 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 4 5 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 11) (g.valR s u 21) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 41) (g.valR s u 42) (g.valR s u 44) (1:ℝ) (19/20:ℝ) _ (20/17:ℝ) _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 9 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 24 36 (.lit 0x3fee000000000000 (15) 16) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 38 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 27 39 (.lit 0x400c000000000000 (7) 2) rfl rfl) (Graph.row wf s u 29 41 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 30 42 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 32 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 36⟩ rfl) (h.get 2 ⟨.ge, 1, 37⟩ rfl) (h.get 3 ⟨.le, 1, 38⟩ rfl) (h.get 4 ⟨.ge, 2, 39⟩ rfl) (h.get 6 ⟨.ge, 3, 41⟩ rfl) (h.get 7 ⟨.le, 3, 42⟩ rfl) (h.get 9 ⟨.le, 4, 41⟩ rfl) (h.get 10 ⟨.ge, 5, 44⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) (h.get 23 ⟨.le, 11, 44⟩ rfl) (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s0 u0 u1 u2 u3 u8 u9 u10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x37 x38 x39 x41 x42 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex14 : x14 = (x13 - s0))
    (ex15 : x15 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (u2 * x16))
    (ex18 : x18 = (x12 - x17))
    (ex19 : x19 = (u1 * x18))
    (ex20 : x20 = (x19 - u0))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = (x22 * x22))
    (ex24 : x24 = (u3 * u10))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = (x22 + x26))
    (ex28 : x28 = x27⁻¹)
    (ex29 : x29 = (u10 * x28))
    (ex30 : x30 = (u9 * x29))
    (ex31 : x31 = ((3600:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = (u8 * x31))
    (ex33 : x33 = x32⁻¹)
    (ex34 : x34 = (x30 * x33))
    (ex35 : x35 = (s0 - x34))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex39 : x39 = ((7:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex42 : x42 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x37 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g4 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (g18 : x12 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g20 : x41 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g29 : x12 ≤ x25 + ((921917:ℕ):ℝ)/2^67)
    : x35 ≤ s0 := by
  have h0 : (0:ℝ) ≤ -1/2 + s0 := by linear_combination g0 - ex21
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex37
  have h3 : (0:ℝ) ≤ 1/8 - u0 := by linear_combination g3 + ex38
  have h4 : (0:ℝ) ≤ -7/2 + u1 := by linear_combination g4 - ex39
  have h6 : (0:ℝ) ≤ -1/16 + u2 := by linear_combination g6 - ex41
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g7 + ex42
  have h10 : (0:ℝ) ≤ -1 + u8 := by linear_combination g18 - ex12
  have h12 : (0:ℝ) ≤ -1/16 + u9 := by linear_combination g20 - ex41
  have h14 : (0:ℝ) ≤ u10 := by linear_combination g22 - ex37
  have h16 : x14 = 19/20 - s0 := by linear_combination ex14 + ex13
  have h17 : x16 = 19/17 - 20/17*s0 := by linear_combination ex16 + (x15)*h16 + (19/20 - s0)*ex15
  have h18 : x17 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ex17 + (u2)*h17
  have h19 : x18 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ex18 + ex12 - h18
  have h20 : x19 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ex19 + (u1)*h19
  have h21 : x20 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ex20 + h20
  have h22 : x22 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ex22 + (x21)*h21 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ex21
  have h23 : x23 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex23 + (x22)*h22 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h22
  have h24 : x25 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ex25 + h23 - ex24
  have h25 : (0:ℝ) ≤ -147573952589675491011/147573952589676412928 - 10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination g29 - ex12 + h24
  have h30 : x30 = u10*u9*x28 := by linear_combination ex30 + (u9)*ex29
  have h32 : x34 = u10*u9*x28*x33 := by linear_combination ex34 + (x33)*h30
  have h33 : x35 = s0 - u10*u9*x28*x33 := by linear_combination ex35 - h32
  have h34 : (0:ℝ) < u9 := by linear_combination h12
  have h35 : (0:ℝ) < u1 := by linear_combination h4
  have h37 : (0:ℝ) < u2 := by linear_combination h6
  have h42 : (0:ℝ) < -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination h25
  have h43 : (0:ℝ) < x25 := by linear_combination h42 - h24
  have h48 : (0:ℝ) < 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination 99/119*h35 + 2/7*(mul_nonneg h35.le h3) + 9/17*(mul_nonneg h35.le h7) + 20/17*(mul_nonneg (mul_pos h35 h37).le h0) + 2/7*(mul_nonneg h2 h4)
  have h49 : (0:ℝ) < x20 := by linear_combination h48 - h21
  have h50 : (0:ℝ) < x21 := by linear_combination -ex21
  have h51 : (0:ℝ) < x22 := by linear_combination (mul_pos h49 h50) - ex22
  have h52 : (0:ℝ) < x26 := sqrt_pos' ex26 h43
  have h53 : (0:ℝ) < x27 := by linear_combination h51 + h52 - ex27
  have h54 : (0:ℝ) < x28 := rcp_pos ex28 h53
  have h55 : (0:ℝ) < u8 := by linear_combination h10
  have h56 : (0:ℝ) < x31 := by linear_combination -ex31
  have h57 : (0:ℝ) < x32 := by linear_combination (mul_pos h55 h56) - ex32
  have h58 : (0:ℝ) < x33 := rcp_pos ex33 h57
  have h59 : (0:ℝ) ≤ u10*u9*x28*x33 := by linear_combination (mul_nonneg (mul_nonneg (mul_nonneg h14 h34.le) h54.le) h58.le)
  have h60 : x35 ≤ s0 := by linear_combination h59 + h33
  exact h60

/-- state of charge cannot increase -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (s 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 0 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 41) (g.valR s u 42) (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 13 (.lit 0x3fee666666666666 (19) 20) rfl rfl) (Graph.row wf s u 2 14 (.bin .sub 13 0) rfl rfl) (Graph.row wf s u 3 15 (.lit 0x3ff2d2d2d2d2d2d3 (20) 17) rfl rfl) (Graph.row wf s u 4 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 5 17 (.bin .mul 3 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .sub 12 17) rfl rfl) (Graph.row wf s u 7 19 (.bin .mul 2 18) rfl rfl) (Graph.row wf s u 8 20 (.bin .sub 19 1) rfl rfl) (Graph.row wf s u 9 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .mul 22 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .mul 4 11) rfl rfl) (Graph.row wf s u 13 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 14 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 15 27 (.bin .add 22 26) rfl rfl) (Graph.row wf s u 16 28 (.una .rcp 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .mul 11 28) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 10 29) rfl rfl) (Graph.row wf s u 19 31 (.lit 0x40ac200000000000 (3600) 1) rfl rfl) (Graph.row wf s u 20 32 (.bin .mul 9 31) rfl rfl) (Graph.row wf s u 21 33 (.una .rcp 32) rfl rfl) (Graph.row wf s u 22 34 (.bin .mul 30 33) rfl rfl) (Graph.row wf s u 23 35 (.bin .sub 0 34) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 38 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 27 39 (.lit 0x400c000000000000 (7) 2) rfl rfl) (Graph.row wf s u 29 41 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 30 42 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 2 ⟨.ge, 1, 37⟩ rfl) (h.get 3 ⟨.le, 1, 38⟩ rfl) (h.get 4 ⟨.ge, 2, 39⟩ rfl) (h.get 6 ⟨.ge, 3, 41⟩ rfl) (h.get 7 ⟨.le, 3, 42⟩ rfl) (h.get 18 ⟨.ge, 9, 12⟩ rfl) (h.get 20 ⟨.ge, 10, 41⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) (h.get 29 ⟨.ge, 25, 12⟩ rfl)

theorem core6 (s0 u0 u1 u2 u3 u8 u9 u10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x41 x42 x44 y0 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = ((19:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex14 : x14 = (x13 - s0))
    (ex15 : x15 = ((20:ℤ):ℝ)/((17:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (u2 * x16))
    (ex18 : x18 = (x12 - x17))
    (ex19 : x19 = (u1 * x18))
    (ex20 : x20 = (x19 - u0))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = (x22 * x22))
    (ex24 : x24 = (u3 * u10))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = √x25)
    (ex27 : x27 = (x22 + x26))
    (ex28 : x28 = x27⁻¹)
    (ex29 : x29 = (u10 * x28))
    (ex30 : x30 = (u9 * x29))
    (ex31 : x31 = ((3600:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = (u8 * x31))
    (ex33 : x33 = x32⁻¹)
    (ex34 : x34 = (x30 * x33))
    (ex35 : x35 = (s0 - x34))
    (ex36 : x36 = ((15:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex39 : x39 = ((7:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex42 : x42 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x36 + ((0:ℕ):ℝ)/2^0)
    (g2 : x37 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g4 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (g18 : x12 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g21 : u9 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g23 : u10 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (g29 : x12 ≤ x25 + ((921917:ℕ):ℝ)/2^67)
    (ey0 : y0 = ((3:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ x35 := by
  have h0 : (0:ℝ) ≤ -1/2 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 15/16 - s0 := by linear_combination g1 + ex36
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex37
  have h3 : (0:ℝ) ≤ 1/8 - u0 := by linear_combination g3 + ex38
  have h4 : (0:ℝ) ≤ -7/2 + u1 := by linear_combination g4 - ex39
  have h6 : (0:ℝ) ≤ -1/16 + u2 := by linear_combination g6 - ex41
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g7 + ex42
  have h10 : (0:ℝ) ≤ -1 + u8 := by linear_combination g18 - ex12
  have h13 : (0:ℝ) ≤ 1/4 - u9 := by linear_combination g21 + ex42
  have h14 : (0:ℝ) ≤ u10 := by linear_combination g22 - ex37
  have h15 : (0:ℝ) ≤ 2 - u10 := by linear_combination g23 + ex44
  have h16 : x14 = 19/20 - s0 := by linear_combination ex14 + ex13
  have h17 : x16 = 19/17 - 20/17*s0 := by linear_combination ex16 + (x15)*h16 + (19/20 - s0)*ex15
  have h18 : x17 = -20/17*s0*u2 + 19/17*u2 := by linear_combination ex17 + (u2)*h17
  have h19 : x18 = 1 + 20/17*s0*u2 - 19/17*u2 := by linear_combination ex18 + ex12 - h18
  have h20 : x19 = 20/17*s0*u1*u2 + u1 - 19/17*u1*u2 := by linear_combination ex19 + (u1)*h19
  have h21 : x20 = 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination ex20 + h20
  have h22 : x22 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 := by linear_combination ex22 + (x21)*h21 + (20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2)*ex21
  have h23 : x23 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex23 + (x22)*h22 + (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2)*h22
  have h24 : x25 = -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination ex25 + h23 - ex24
  have h25 : (0:ℝ) ≤ -147573952589675491011/147573952589676412928 - 10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination g29 - ex12 + h24
  have h26 : x27 = 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + x26 := by linear_combination ex27 + h22
  have h30 : x30 = u10*u9*x28 := by linear_combination ex30 + (u9)*ex29
  have h31 : x32 = 3600*u8 := by linear_combination ex32 + (u8)*ex31
  have h32 : x34 = u10*u9*x28*x33 := by linear_combination ex34 + (x33)*h30
  have h33 : x35 = s0 - u10*u9*x28*x33 := by linear_combination ex35 - h32
  have h34 : (0:ℝ) < u8 := by linear_combination h10
  have h35 : (0:ℝ) < x31 := by linear_combination -ex31
  have h36 : (0:ℝ) < x32 := by linear_combination (mul_pos h34 h35) - ex32
  have h37 : (0:ℝ) < 3600*u8 := by linear_combination h36 + h31
  have h38 : (3600*u8)*x33 = 1 := by linear_combination (rcp_rel ex33 h36.ne') + (-x33)*h31
  have h39 : (0:ℝ) < s0 := by linear_combination h0
  have h40 : (0:ℝ) < u1 := by linear_combination h4
  have h42 : (0:ℝ) < u2 := by linear_combination h6
  have h46 : (0:ℝ) < -10/17*s0*u0*u1*u2 + 10/17*s0*u1^(2:ℕ)*u2 - 190/289*s0*u1^(2:ℕ)*u2^(2:ℕ) + 100/289*s0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ) - 1/2*u0*u1 + 19/34*u0*u1*u2 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) - 19/34*u1^(2:ℕ)*u2 + 361/1156*u1^(2:ℕ)*u2^(2:ℕ) - u10*u3 := by linear_combination h25
  have h47 : (0:ℝ) < x25 := by linear_combination h46 - h24
  have h52 : (0:ℝ) < 20/17*s0*u1*u2 - u0 + u1 - 19/17*u1*u2 := by linear_combination 99/119*h40 + 2/7*(mul_nonneg h40.le h3) + 9/17*(mul_nonneg h40.le h7) + 20/17*(mul_nonneg (mul_pos h40 h42).le h0) + 2/7*(mul_nonneg h2 h4)
  have h53 : (0:ℝ) < x20 := by linear_combination h52 - h21
  have h54 : (0:ℝ) < x21 := by linear_combination -ex21
  have h55 : (0:ℝ) < x22 := by linear_combination (mul_pos h53 h54) - ex22
  have h56 : (0:ℝ) < x26 := sqrt_pos' ex26 h47
  have h57 : (0:ℝ) < x27 := by linear_combination h55 + h56 - ex27
  have h58 : (0:ℝ) < 10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + x26 := by linear_combination h57 + h26
  have h59 : (10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + x26)*x28 = 1 := by linear_combination (rcp_rel ex28 h57.ne') + (-x28)*h26
  have h61 : (0:ℝ) ≤ -1800*s0*u0*u8 - 47700/17*s0*u1*u2*u8 + 1800*s0*u1*u8 + 3600*s0*u8*x26 + 36000/17*s0^(2:ℕ)*u1*u2*u8 + 675*u0*u8 + 12825/17*u1*u2*u8 - 675*u1*u8 - u10*u9 - 1350*u8*x26 := by linear_combination 1/7*h4 + 1/4*h15 + 20891/119*(mul_pos (mul_pos h39 h40) h34) + 900*(mul_pos (mul_pos h39 h34) h56) + 9452/7*(mul_nonneg (mul_pos h40 h34).le h0) + 2160/7*(mul_nonneg (mul_pos (mul_pos h39 h40) h34).le h3) + 16020/17*(mul_nonneg (mul_pos (mul_pos h39 h40) h34).le h7) + 36000/17*(mul_nonneg (mul_pos (mul_pos (mul_pos h39 h40) h42) h34).le h0) + 13680/17*(mul_nonneg (mul_pos (mul_pos h40 h42) h34).le h1) + 720*(mul_nonneg (mul_nonneg h2 h34.le) h1) + 2160/7*(mul_nonneg (mul_nonneg (mul_nonneg h39.le h2) h34.le) h4) + 2700*(mul_nonneg (mul_pos h34 h56).le h0) + 1/7*(mul_nonneg h40.le h10) + (mul_nonneg h14 h13)
  have h62 : (0:ℝ) ≤ 3600*s0*u8 - u10*u9*x28 - 1350*u8 := nonneg_of_mul (pow_pos h58 1) (by linear_combination h61 + (-((-u10*u9)*(10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + x26)^(0:ℕ)*(((10/17*s0*u1*u2 - 1/2*u0 + 1/2*u1 - 19/34*u1*u2 + x26)*x28)^(0:ℕ))))*h59)
  have h63 : (0:ℝ) ≤ -3/8 + s0 - u10*u9*x28*x33 := nonneg_of_mul (pow_pos h37 1) (by linear_combination h62 + (-((-u10*u9*x28)*(3600*u8)^(0:ℕ)*(((3600*u8)*x33)^(0:ℕ))))*h38)
  have h64 : y0 ≤ x35 := by linear_combination h63 + ey0 - h33
  exact h64

/-- state of charge stays above the one step floor -/
def Fact6 (s u n : Nat → ℝ) : Prop := (3/8:ℝ) ≤ (n 0)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 41) (g.valR s u 42) (g.valR s u 44) (3/8:ℝ) (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 13 (.lit 0x3fee666666666666 (19) 20) rfl rfl) (Graph.row wf s u 2 14 (.bin .sub 13 0) rfl rfl) (Graph.row wf s u 3 15 (.lit 0x3ff2d2d2d2d2d2d3 (20) 17) rfl rfl) (Graph.row wf s u 4 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 5 17 (.bin .mul 3 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .sub 12 17) rfl rfl) (Graph.row wf s u 7 19 (.bin .mul 2 18) rfl rfl) (Graph.row wf s u 8 20 (.bin .sub 19 1) rfl rfl) (Graph.row wf s u 9 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .mul 22 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .mul 4 11) rfl rfl) (Graph.row wf s u 13 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 14 26 (.una .sqrt 25) rfl rfl) (Graph.row wf s u 15 27 (.bin .add 22 26) rfl rfl) (Graph.row wf s u 16 28 (.una .rcp 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .mul 11 28) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 10 29) rfl rfl) (Graph.row wf s u 19 31 (.lit 0x40ac200000000000 (3600) 1) rfl rfl) (Graph.row wf s u 20 32 (.bin .mul 9 31) rfl rfl) (Graph.row wf s u 21 33 (.una .rcp 32) rfl rfl) (Graph.row wf s u 22 34 (.bin .mul 30 33) rfl rfl) (Graph.row wf s u 23 35 (.bin .sub 0 34) rfl rfl) (Graph.row wf s u 24 36 (.lit 0x3fee000000000000 (15) 16) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 26 38 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 27 39 (.lit 0x400c000000000000 (7) 2) rfl rfl) (Graph.row wf s u 29 41 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 30 42 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 32 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 36⟩ rfl) (h.get 2 ⟨.ge, 1, 37⟩ rfl) (h.get 3 ⟨.le, 1, 38⟩ rfl) (h.get 4 ⟨.ge, 2, 39⟩ rfl) (h.get 6 ⟨.ge, 3, 41⟩ rfl) (h.get 7 ⟨.le, 3, 42⟩ rfl) (h.get 18 ⟨.ge, 9, 12⟩ rfl) (h.get 21 ⟨.le, 10, 42⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) (h.get 23 ⟨.le, 11, 44⟩ rfl) (h.get 29 ⟨.ge, 25, 12⟩ rfl) (by norm_num)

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

def gPlan : Near.Plan := (.leaf [.fwd 12 50])
def gStep : StepCert := ⟨100, gPlan, [(0, 492113, 72)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 801005, 68), (25, 78121, 65), (26, 735605, 68), (27, 655361, 68), (28, 819201, 68), (29, 921917, 67), (30, 38249, 62), (31, 883879, 69), (32, 883879, 69)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (801005, 68), (78121, 65), (735605, 68), (655361, 68), (819201, 68), (921917, 67), (38249, 62), (883879, 69), (883879, 69)], [(492113, 72)], [], 1, [(492113, 72)], []⟩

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
def stepSource : Source := ⟨1, 10, 1, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .inp 8,
    .inp 9,
    .act 0,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fee666666666666 (19) 20,
    .bin .sub 13 0,
    .lit 0x3ff2d2d2d2d2d2d3 (20) 17,
    .bin .mul 14 15,
    .bin .mul 3 16,
    .bin .sub 12 17,
    .bin .mul 2 18,
    .bin .sub 19 1,
    .bin .mul 4 5,
    .bin .sub 20 21,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 20 23,
    .bin .mul 24 24,
    .bin .mul 4 11,
    .bin .sub 25 26,
    .una .sqrt 27,
    .bin .add 24 28,
    .una .rcp 29,
    .bin .mul 11 30,
    .bin .mul 10 31,
    .lit 0x40ac200000000000 (3600) 1,
    .bin .mul 9 33,
    .una .rcp 34,
    .bin .mul 32 35,
    .bin .sub 0 36,
    .bin .sub 22 6,
    .bin .sub 7 20,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 21 40,
    .bin .sub 20 41,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 43,
    .lit 0x4046800000000000 (45) 1,
    .bin .sub 45 8,
    .lit 0x3fee000000000000 (15) 16,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x400c000000000000 (7) 2,
    .lit 0x4012000000000000 (9) 2,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4014000000000000 (5) 1,
    .lit 0x4018000000000000 (6) 1,
    .lit 0x4034000000000000 (20) 1,
    .lit 0x403e000000000000 (30) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x402c000000000000 (14) 1],
  [37], [⟨.ge, 0, 23⟩, ⟨.le, 0, 47⟩, ⟨.ge, 1, 48⟩, ⟨.le, 1, 49⟩, ⟨.ge, 2, 50⟩, ⟨.le, 2, 51⟩, ⟨.ge, 3, 52⟩, ⟨.le, 3, 53⟩, ⟨.ge, 4, 54⟩, ⟨.le, 4, 52⟩, ⟨.ge, 5, 40⟩, ⟨.le, 5, 55⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 40⟩, ⟨.ge, 7, 56⟩, ⟨.le, 7, 57⟩, ⟨.ge, 8, 58⟩, ⟨.le, 8, 59⟩, ⟨.ge, 9, 12⟩, ⟨.le, 9, 60⟩, ⟨.ge, 10, 52⟩, ⟨.le, 10, 53⟩, ⟨.ge, 11, 48⟩, ⟨.le, 11, 40⟩, ⟨.ge, 38, 53⟩, ⟨.ge, 39, 53⟩, ⟨.ge, 42, 12⟩, ⟨.ge, 44, 55⟩, ⟨.ge, 46, 61⟩, ⟨.ge, 27, 12⟩, ⟨.ge, 29, 40⟩, ⟨.ge, 31, 48⟩, ⟨.le, 31, 12⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 51, 52, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 54, 44, 55, 56, 57, 58, 59, 60, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 61]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
